---
name: lean-proof-loop
description: 用 Lean 4 内核做唯一裁判的自动定理证明闭环：生成证明 → 编译 → 报错回灌 → 重试 → 公理审计 → 计费落账。当用户要 agent 自动证明/反驳 Lean 4 命题、做数学悬赏（conjectures.io、Erdős、OEIS 猜想）、批量验证 Lean 证明、搭建"模型生成+编译器判定"的重试流水线、或在 32GB 机器上编译 Mathlib 时使用。也适用于把已有 Lean 证明做零信任复核、判断证明是否只依赖标准公理。不用于纯自然语言数学讨论或非 Lean 的形式化系统。
---

# Lean Proof Loop

一条铁律：**只有 Lean 内核算“证出来了”**。模型说的话、看起来对的证明、`simp` 没报错的猜测，都不算。
`PASS` 必须同时满足：退出码 0、无 Lean `error:`、目标无 `sorry`/`admit`/`sorryAx`、目标自己的
`#print axioms` ⊆ 允许公理集。题面或模型自带的审计行不能替代脚本最后追加的审计。

## 快速开工

```powershell
$SKILL = "<本 SKILL.md 所在目录>"
$L = "$SKILL\scripts\leanloop.py"

# 离线回归（不需要 Lean）；真实内核对抗测试（需要 Lean）
python "$SKILL\scripts\test_leanloop.py"

# 新建最小 core-Lean 项目，或直接使用已有项目
python $L new <新目录>
python $L doctor --project <Lean项目>
python $L selftest --project <Lean项目>

# 零成本、确定性地验证完整流水线；stub 不是通用定理证明器
python $L run --project <Lean项目> --statement <题目.lean> --backend stub

# 真实 OpenAI 兼容后端
python $L run --project <Lean项目> --statement <题目.lean> --backend openai `
  --base-url https://api.deepseek.com --model deepseek-flash --max-iter 4 --budget 0.50

# 提交前复核：绑定原题，防止证了一个弱化/改写的命题
python $L verify --project <Lean项目> --expect <原题.lean> <证明文件.lean>
```

`doctor` 必须先绿。它检查工具链、manifest、可用物理内存和 commit 余量，再编译一条已知为真的
core Lean 定理。自动发现 Lake 时优先使用真实 elan shim，其次才是 `PATH`，避开 Windows 包装脚本。

## 题目格式与目标识别

一道题 = 一个 Lean 文件，里面有一个洞：

```lean
theorem target (n : Nat) : n + 0 = n := by
  -- ===PROOF===
  sorry
```

- 不写标记也行：保留目标定理下的 `sorry`，`run`/`prepare` 会自动转换。
- 默认自动识别唯一带洞的 `theorem`/`lemma`，不再强制命名为 `target`。
- 多道题各自命名时，可在文件顶部写 `-- @target <名字>`；也可用 `--target <名字>` 显式指定。
- 多个洞且未指定目标会直接报错，不会猜一个定理去审计。
- 命题必须原样保留平台语句。模型只替换洞，不允许新增 import、axiom 或新声明。
- 出题前先用 `lake env lean` 编译一遍带 `sorry` 的题面：题面语法错误会被 `run` 当成候选错误，
  白白消耗 API 调用。

## 判定、重试与退出码

| verdict | 含义 | 后续动作 |
|---|---|---|
| `PASS` | 内核通过 + 目标公理干净 | 原子写入 `proofs/` |
| `LOGIC` | 候选证明错误 | 保留完整错误块和目标上下文，回灌后重试 |
| `REPEAT` | 模型逐字重复已有候选 | 跳过 Lean 编译，要求换策略 |
| `EMPTY` | 后端没有返回 tactic block | 跳过无效编译；连续两次即判 `OPEN` |
| `TIMEOUT` | 编译超时 | 杀死 Lake/Lean 整棵进程树，不回灌为证明错误 |
| `INFRA` | OOM、manifest、工具链、依赖或进程异常 | 不当作证明错误；连续两次环境故障后 abort |
| `BACKEND` | API、鉴权、网络或响应格式错误 | 停止批次，先修后端 |
| `BUDGET` | 剩余预算不足以安全发起下一次调用 | 停止付费调用 |
| `CACHED` | `--resume` 发现已有证明 | 跳过生成；提交前仍必须重新 `verify` |

进程退出码：

| code | 含义 |
|---|---|
| `0` | 全部解出，或全部命中 `--resume` 缓存 |
| `1` | 正常结束但仍有未解出/验收失败 |
| `2` | 后端或调用配置错误 |
| `3` | Lean/Lake 环境故障或编译超时 |
| `4` | 预算停止 |

`verify` 复用同一套语义：`0` 全部通过；`1` 有未通过、`MISMATCH`、`ERROR` 或文件缺失；`3` 工具链缺失、
manifest 缺失、编译超时或 `INFRA`。`2`/`4` 只属于 `run`。

`LOGIC`、`TIMEOUT` 和 `INFRA` 必须分开。不要把 OOM、锁等待、工具链崩溃或超时当成“你的证明错了”
喂给模型。缺依赖（`unknown module prefix`）、manifest 缺失、依赖下载失败同样属于环境问题。
`run`/`doctor`/`verify` 会在编译前拦下已声明依赖却缺 manifest 的项目，避免静默 clone 大型依赖。

## 后端与预算

- `--backend stub`：确定性候选阶梯，只用于零成本验证流水线，不代表能证明任意命题。
- `--backend openai`：任何 OpenAI 兼容 `/chat/completions`。
  - DeepSeek：`--base-url https://api.deepseek.com --model deepseek-flash --api-key-env DEEPSEEK_API_KEY`
  - 本地 vLLM / llama.cpp / Ollama：`--base-url http://127.0.0.1:8000/v1 --model <模型名> --api-key-env "" --price-in 0 --price-out 0`
- 推理模型建议 `--max-tokens 8192 --reasoning-effort low`。端点不支持 `reasoning_effort` 时会在一次
  HTTP 400 后降级重试；空 `content` 不再被替换成无意义的 `skip` tactic。
- 连续两次空响应会提前结束这道题（`OPEN`，退出码仍按未解出算）。实测推理把 `max_tokens` 全烧在思考上时，
  `tok_out` 会精确等于上限；此时把上限翻到 16384 仍然是空内容、成本翻倍，先降 `reasoning-effort`
  或换非推理模型，别盲目加预算。
- 429/500/502/503/504 和临时网络错误默认重试 3 次，遵守 `Retry-After`；可用
  `--api-retries` / `--api-timeout` 调整。
- 价格默认 $0.15 / $0.60 每百万输入/输出 token，换模型用 `--price-in/--price-out` 覆盖。
- `--budget` 使用共享预留账本：并行 worker 不能各自无视总额；OpenAI 调用会按输入字节上界预留
  费用，并在必要时缩减当次 `max_tokens` 以适配剩余预算。价格为 0 的本地后端可在预算 0 下运行。
  账单只统计服务端返回的 usage；已执行但连接中断且未返回 usage 的请求无法被本地精确补记。
- 相同候选按 SHA-256 去重，省下重复编译时间；API 已消耗的 token 仍如实入账。

## 多次运行、并行与恢复

- 同题重复运行不会覆盖历史：每次都有微秒级 `run_id`，尝试、CSV 和 JSON 摘要均独立留档。
- `--jobs N` 并行解不同问题。每个 worker 可能各加载 1–2GB Mathlib；不要超过 `doctor` 按当前
  可用物理内存和 commit 余量给出的建议值。Mathlib 正在构建或 Lake 锁等待时不要盲目加并行。
- `--resume` 跳过 `proofs/<题>.lean` 已存在的问题。缓存只用于调度，不等于重新验收；最终必须执行
  `verify --expect`，尤其是文件可能被其他任务改过的情况下。
- 证明、日志和 JSON 摘要在目标位置就地写入并 `fsync`，不依赖临时文件 `replace`/`unlink`：部分企业
  安全策略或沙箱会把“替换/删除”拦截成 10 秒阻塞，并让进程以 `0xFFFFFFFF` 退出。CSV 每次尝试后
  flush，掉线/中断也尽量保留已完成记录。
- Windows 上只有编译报 `unknown module prefix` 时才惰性探测 Lake 的 `LEAN_PATH` 并重试一次；
  正常路径不额外调用 `lake env`（冷启动可达数十秒，曾把 1 秒超时用例拖到 35 秒）。

## 需要 Mathlib 时

真实悬赏题通常需要 Mathlib，core Lean 只有 `omega/decide/simp` 等基础能力。

- 出题前先用 `lake env lean` 编译一次带 `sorry` 的题面：题面语法错误会被 `run` 当成候选错误，
  白白消耗 API 调用。
- Mathlib 项目的编译需要 `git` 在 PATH（Lake 要读 manifest）；脚本会在 Windows 上自动补
  `C:\Program Files\Git\cmd` 等常见位置。`elan` 若是指向移动硬盘的 junction，盘掉线后 `~/.elan`
  会消失，脚本回退到 `D:\lean4\elan\bin\lake.exe`，先用 `elan toolchain list` 核对。

```powershell
# 项目里 require mathlib 指向本地 clone 后，先刷新 manifest
lake update

# 32GB 机器不要按 24 线程满并发构建
& "$SKILL\scripts\build_mathlib.ps1" -MathlibDir D:\lean4\mathlib4 -Jobs 8
```

实测：24 线程峰值提交 62.5GB，8 分钟只出约 50 个 olean 就 `0xC0000017`；8 线程峰值约 24GB。
Lake 5 没有 `-j` 参数，并行度靠 `LEAN_NUM_THREADS`。构建是增量的，失败后降 jobs 重跑即可续。
外接盘掉线、进程被系统终止（如 `0x40010004`）属于 `INFRA`；先迁移到稳定磁盘/修复环境。

## 产物与提交前复核

`<项目>/.leanloop/` 下：

- `attempts/<run_id>/<题>/iter_NN.lean|log`：每次尝试完整留档；重复/空响应也有记录。
- `proofs/<题>.lean`：最近一次通过内核与公理审计的证明。
- `logs/cost_<run_id>.csv`：逐次 token、美元、耗时、verdict。
- `logs/run_<run_id>.json`：run_id、参数摘要、总成本和各题最终状态。

提交前做干净目录复核：新建空项目，只放同样的 `lakefile.toml`、`lean-toolchain`、
`lake-manifest.json` 和已声明依赖，把证明拷进去，再执行：

```powershell
python $L verify --project <干净项目> --expect <原题.lean> <证明.lean>
```

`--expect` 对声明到 `:=` 前的内容做忽略空白差异的严格比较；任何改写或弱化都会判 `MISMATCH`。
`verify` 总是在独立临时副本末尾追加自己的目标审计，不信任文件里已有的 `#print axioms`。

## 回归与参考

```powershell
python "$SKILL\scripts\test_leanloop.py"     # 56 项：mock 端到端 + 文本/判定/超时/写入/恢复
python $L selftest --project <Lean项目>       # 12 项：真实 Lean 内核对抗验收
```

- `references/lean-pitfalls.md`：manifest、Mathlib OOM、公理、进程树超时、错误回灌等 28 条实测坑。
- `references/bounty-pools.md`：悬赏验收方式、成本、提交清单和选题边界。

## 边界（必须对用户说清楚）

- 这是“买彩票 + 练流水线”，不是印钞机。真实公开猜想命中率低，期望成本可能高于赏金。
- 不要声称未经验证的结果。只有当前文件经真实 Lean 得到 `PASS` 才能说“已验证”；其余一律说
  未解出、预算停止、后端错误或环境故障。
- 不要为了通过而放宽判定。`sorryAx` 即使被加入 `--allow-axioms` 也永远拒绝。
- `native_decide` 默认拒绝；显式传 `--allow-native-decide` 才接受 `*native_decide.ax_*`，并应披露其
  额外信任假设。`--allow-axioms Lean.ofReduceBool` 不能替代 Lean 4.36 的生成公理名。
- `--resume` 的 `CACHED` 不等于 `PASS`；只有重新 `verify --expect` 才能作为提交依据。
