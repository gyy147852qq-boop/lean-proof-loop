<#
.SYNOPSIS
  Build Mathlib on a memory-constrained machine without OOM-killing Lean.

.DESCRIPTION
  Lake's default parallelism is "number of cores" (24 on a 24-thread box). Each
  Lean process mmaps hundreds of MB of .olean, so a 32 GB machine dies with
  `failed to allocate ... .olean.private` / 0xC0000017 STATUS_NO_MEMORY and only
  a few dozen modules get built. This script picks a job count that fits the
  machine, streams progress, samples commit memory, and tells you whether a
  failure was OOM (retry with fewer jobs) or a real error.

  The build is incremental: re-running resumes where it stopped.

.EXAMPLE
  .\build_mathlib.ps1 -MathlibDir D:\lean4\mathlib4
  .\build_mathlib.ps1 -MathlibDir D:\lean4\mathlib4 -Jobs 6 -SkipCache
#>
param(
  [Parameter(Mandatory = $true)][string]$MathlibDir,
  [int]$Jobs = 0,
  [string]$LogDir = "",
  [switch]$SkipCache,
  [int]$CacheTimeoutSec = 1800
)

$ErrorActionPreference = 'Continue'
$MathlibDir = (Resolve-Path -LiteralPath $MathlibDir).Path
if (-not $LogDir) { $LogDir = Join-Path $MathlibDir '.lake\build_logs' }
New-Item -ItemType Directory -Force -Path $LogDir | Out-Null
$log = Join-Path $LogDir ("mathlib_build_{0}.log" -f (Get-Date -Format 'yyyyMMdd_HHmmss'))
$memCsv = Join-Path $LogDir 'mathlib_build_mem.csv'

function Get-Mem {
  if (-not ('MemStat' -as [type])) {
    Add-Type -TypeDefinition @'
using System;
using System.Runtime.InteropServices;
public class MemStat {
  [StructLayout(LayoutKind.Sequential)] public class MSX {
    public uint dwLength, dwMemoryLoad;
    public ulong ullTotalPhys, ullAvailPhys, ullTotalPageFile, ullAvailPageFile,
                 ullTotalVirtual, ullAvailVirtual, ullAvailExtendedVirtual;
    public MSX(){ dwLength = (uint)Marshal.SizeOf(typeof(MSX)); }
  }
  [DllImport("kernel32.dll", SetLastError=true)]
  [return: MarshalAs(UnmanagedType.Bool)]
  public static extern bool GlobalMemoryStatusEx([In,Out] MSX b);
}
'@ -ErrorAction SilentlyContinue | Out-Null
  }
  $m = New-Object MemStat+MSX
  [void][MemStat]::GlobalMemoryStatusEx($m)
  [pscustomobject]@{
    PhysTotalGB = [math]::Round($m.ullTotalPhys / 1GB, 1)
    PhysAvailGB = [math]::Round($m.ullAvailPhys / 1GB, 1)
    CommitAvailGB = [math]::Round($m.ullAvailPageFile / 1GB, 1)
  }
}

function Say($msg) { $msg | Tee-Object -FilePath $log -Append | Out-Host }

$lake = $env:LEAN_LAKE
if (-not $lake) {
  $c = @((Join-Path $HOME '.elan\bin\lake.exe'), 'D:\lean4\elan\bin\lake.exe') |
       Where-Object { Test-Path -LiteralPath $_ } | Select-Object -First 1
  $lake = if ($c) { $c } else { (Get-Command lake -ErrorAction SilentlyContinue).Source }
}
if (-not $lake) { Write-Error 'lake not found; install elan or pass LEAN_LAKE'; exit 2 }

$mem = Get-Mem
if ($Jobs -le 0) {
  $Jobs = if ($mem.PhysTotalGB -ge 96) { 24 } elseif ($mem.PhysTotalGB -ge 64) { 16 }
          elseif ($mem.PhysTotalGB -ge 48) { 12 } else { 8 }
}
Say ("[{0}] mathlib={1}" -f (Get-Date -Format 'HH:mm:ss'), $MathlibDir)
Say ("[{0}] lake={1}" -f (Get-Date -Format 'HH:mm:ss'), $lake)
Say ("[{0}] mem: phys {1} GB total / {2} GB free, commit free {3} GB -> jobs={4}" -f `
      (Get-Date -Format 'HH:mm:ss'), $mem.PhysTotalGB, $mem.PhysAvailGB, $mem.CommitAvailGB, $Jobs)

$env:LEAN_NUM_THREADS = "$Jobs"
$ol = Join-Path $LogDir '_build.out'
$el = Join-Path $LogDir '_build.err'

if (-not $SkipCache) {
  Say ("[{0}] trying prebuilt cache: lake exe cache get" -f (Get-Date -Format 'HH:mm:ss'))
  $cp = Start-Process -FilePath $lake -ArgumentList @('exe', 'cache', 'get') -WorkingDirectory $MathlibDir `
        -RedirectStandardOutput $ol -RedirectStandardError $el -PassThru -NoNewWindow
  if (-not $cp.WaitForExit($CacheTimeoutSec * 1000)) {
    try { $cp.Kill() } catch {}
    Say ("[{0}] cache get timed out - falling back to source build" -f (Get-Date -Format 'HH:mm:ss'))
  } else {
    $cached = @(Get-ChildItem (Join-Path $MathlibDir '.lake\build\lib') -Recurse -Filter *.olean -File -ErrorAction SilentlyContinue)
    Say ("[{0}] cache exit={1}, oleans now {2} - continuing with build anyway" -f `
          (Get-Date -Format 'HH:mm:ss'), $cp.ExitCode, $cached.Count)
  }
}

Say ("[{0}] START lake build Mathlib with LEAN_NUM_THREADS={1}" -f (Get-Date -Format 'HH:mm:ss'), $Jobs)
"t_s,commit_avail_gb,phys_avail_gb" | Set-Content -LiteralPath $memCsv -Encoding utf8
$sw = [System.Diagnostics.Stopwatch]::StartNew()
# Lake 5 has no `-j` flag; LEAN_NUM_THREADS is what caps its parallel Lean processes.
$proc = Start-Process -FilePath $lake -ArgumentList @('build', 'Mathlib') `
        -WorkingDirectory $MathlibDir -RedirectStandardOutput $ol -RedirectStandardError $el `
        -PassThru -NoNewWindow

$lowWater = 1e9
while (-not $proc.HasExited) {
  Start-Sleep -Seconds 20
  if (Test-Path $ol) {
    $tail = Get-Content $ol -Tail 1 -ErrorAction SilentlyContinue
    if ($tail) { Say $tail }
  }
  $m = Get-Mem
  "$([math]::Round($sw.Elapsed.TotalSeconds,0)),$($m.CommitAvailGB),$($m.PhysAvailGB)" |
    Add-Content -LiteralPath $memCsv -Encoding utf8
  if ($m.CommitAvailGB -lt $lowWater) { $lowWater = $m.CommitAvailGB }
  if ($m.CommitAvailGB -lt 2) { Say ("[{0}] WARNING commit headroom {1} GB" -f (Get-Date -Format 'HH:mm:ss'), $m.CommitAvailGB) }
}
$proc.WaitForExit()
$exit = $proc.ExitCode

if (Test-Path $el) {
  $err = Get-Content $el -ErrorAction SilentlyContinue
  if ($err) { Say '---- STDERR ----'; $err | ForEach-Object { Say $_ } }
}
$lib = Join-Path $MathlibDir '.lake\build\lib'
$ol2 = @(Get-ChildItem $lib -Recurse -Filter *.olean -File -ErrorAction SilentlyContinue)
$sizeGb = if ($ol2.Count) { [math]::Round((($ol2 | Measure-Object Length -Sum).Sum / 1GB), 2) } else { 0 }
Say ("[{0}] END exit={1} elapsed={2} min oleans={3} size={4} GB min_commit={5} GB" -f `
      (Get-Date -Format 'HH:mm:ss'), $exit, [math]::Round($sw.Elapsed.TotalMinutes, 1), $ol2.Count, $sizeGb, $lowWater)

if ($exit -eq 0) { Say 'BUILD OK - Mathlib is usable'; exit 0 }

$logText = if (Test-Path $ol) { Get-Content $ol -Raw } else { '' }
if ($logText -match 'failed to allocate|STATUS_NO_MEMORY|0xc0000017' -or $lowWater -lt 2) {
  Say ("OOM: rerun with -Jobs {0} (or lower). Build is incremental, nothing is lost." -f [math]::Max(2, $Jobs / 2))
  exit 3
}
Say 'Build failed for a non-memory reason - read the tail of the log above.'
exit 1
