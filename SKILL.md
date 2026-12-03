---
name: lean-proof-loop
description: 用 Lean 4 内核做唯一裁判的自动定理证明闭环：生成证明 → 编译 → 报错回灌 → 重试 → 公理审计 → 计费落账。当用户要 agent 自动证明/反驳 Lean 4 命题、做数学悬赏（conjectures.io、Erdős、OEIS 猜想）、批量验证 Lean 证明、搭建"模型生成+编译器判定"的重试流水线、或在 32GB 机器上编译 Mathlib 时使用。也适用于把已有 Lean 证明做零信任复核、判断证明是否只依赖标准公理。不用于纯自然语言数学讨论或非 Lean 的形式化系统。
---

# Lean Proof Loop

一条铁律：**只有 Lean 内核算"证出来了"**。模型说的话、看起来对的证明、`simp` 没报错的猜测，都不算。
`PASS` 必须同时满足：退出码 0、无 `error:`、无 `sorry`/`admit`、`#print axioms` ⊆ 允许公理集。

## 快速开工

```powershell
$SKILL = "<本 SKILL.md 所在目录>"          # 先定位 skill 目录
$L = "$SKILL\scripts\leanloop.py"

python $L doctor  --project <lean项目>          # 先确认环境能编译，别急着跑模型
python $L run     --project <lean项目> --statement 题目.lean --backend stub   # 零成本验证流水线
python $L run     --project <lean项目> --statement 题目.lean --backend openai --base-url https://api.deepseek.com --model deepseek-flash --max-iter 4 --budget 0.50
python $L verify  --project <lean项目> <证明文件.lean>
```

`doctor` 必须先绿。它同时打印内存余量和建议的 Lean 并行度。

## 题目格式

一道题 = 一个 Lean 文件，里面有一个洞：

```lean
theorem target (n : Nat) : n + 0 = n := by
  -- ===PROOF===      ← 标记行，模型只替换它和后面的 sorry
  sorry
```

- 不写标记也行：文件里留着 `sorry`，`prepare` 会自动转成标记形式（`run` 会自动调用）。
- 命题名默认叫 `target`。不叫这个就传 `--target <名字>`，审计和拼接都用它。
- 命题必须**原样**保留平台的语句。改写过题面证出来也不算数。
- `import` 写在文件里，模型不允许新增 import、`axiom` 或新声明。

## 判定与退出码

| verdict | 含义 | 处理 |
|---|---|---|
| `PASS` | 内核通过 + 公理干净 | 证明存进 `<workdir>/proofs/` |
| `LOGIC` | 证明错了 | 编译错误回灌给模型，重试 |
| `INFRA` | 环境坏了（OOM、manifest、工具链） | **不重试、不回灌**；连续 2 次直接 abort |

退出码：`0` 全解出，`1` 有未解出，`3` 环境故障。看到 3 去修环境，不要加迭代次数。

`LOGIC` 和 `INFRA` 必须分开：把 "failed to allocate" 当成"你的证明错了"喂给模型，既浪费钱又把模型带偏。

## 后端

- `--backend stub`：确定性题库，每次都成功/失败可预期，用来验证流水线本身，零成本。
- `--backend openai`：任何 OpenAI 兼容 `/chat/completions`。
  - DeepSeek：`--base-url https://api.deepseek.com --model deepseek-flash --api-key-env DEEPSEEK_API_KEY`
  - 本地 vLLM / llama.cpp / Ollama：`--base-url http://127.0.0.1:8000/v1 --model <模型名> --api-key-env "" --price-in 0 --price-out 0`
- 推理模型必须给足预算：`--max-tokens 8192 --reasoning-effort low`。预算太小会返回空 `content`。
- 价格默认按 DeepSeek 闲时价（$0.15 / $0.60 每百万 token），换模型用 `--price-in/--price-out` 覆盖；`--budget` 是美元硬上限。

## 需要 Mathlib 时

真实悬赏题基本都要 Mathlib，core Lean 只有 `omega/decide/simp` 这一套。

```powershell
# 1) 项目里 require mathlib 指向本地 clone，然后必须刷新 manifest
lake update

# 2) 编译 Mathlib：32GB 机器上并行走满会 OOM
& "$SKILL\scripts\build_mathlib.ps1" -MathlibDir D:\lean4\mathlib4 -Jobs 8
```

实测：24 线程峰值提交 62.5 GB，8 分钟只出 50 个 olean 就 `0xC0000017`；8 线程峰值约 24 GB，稳定跑完。
Lake 5 **没有** `-j` 参数，并行度靠 `LEAN_NUM_THREADS`。构建是增量的，失败后降 jobs 重跑即可续。

## 产物

`<项目>/.leanloop/` 下：`attempts/<题>/iter_NN.lean|log`（每次尝试全留档）、`proofs/`（通过验收的）、
`logs/cost_*.csv` + `run_*.json`（逐次 token/美元/耗时/verdict）。

提交前做干净目录复核：新建空项目，只放同样的 `lakefile.toml`、`lean-toolchain`、`lake-manifest.json`，
把证明拷进去，再 `verify --project <空项目> <证明>`。防止工作区里某个文件在偷偷兜底。

## 出问题先查这两份

- `references/lean-pitfalls.md`：`missing manifest`、Mathlib OOM、`native_decide` 的公理、PowerShell 里的 lake 包装脚本、拼接缩进、`#print axioms` 的两种输出形态。
- `references/bounty-pools.md`：哪些池子真能机器验收付款、真实成功率与期望成本、提交清单、怎么挑一道 32GB 机器能做完的题。

## 边界（必须对用户说清楚）

- 这是"买彩票 + 练流水线"，不是印钞机。真实公开猜想的单题命中率 1–3%，期望成本高于赏金。
- 不要声称未经验证的结果。`PASS` 之外一律说"未解出/环境故障"。
- 不要为了让它过而放宽判定（去掉公理审计、允许 `sorry`、改写题面）。要放宽就显式传 `--allow-axioms`，并把代价告诉用户。
- 已实测：core-only 4/4 真实模型解出，单次约 $0.0013；伪造（sorry / 自造 axiom / 证错命题）全部被拒；公理无关的定理能被正确接受。
