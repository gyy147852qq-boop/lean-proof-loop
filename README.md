# lean-proof-loop

> 让大模型写 Lean 4 证明，让内核决定对错。

一个零信任的自动定理证明闭环：

```
题目（带一个 sorry 洞）
   ↓  模型生成 tactic
lake env lean 编译
   ↓  报错原文回灌，重试
#print axioms 审计
   ↓
PASS / LOGIC / INFRA   +   每次尝试的 token 与美元
```

只有四项同时成立才算 `PASS`：退出码 0、无 `error:`、无 `sorry`/`admit`、公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
模型说“证出来了”不算，看起来对也不算。

## 为什么不是“直接问大模型”

| | 直接问模型 | 这个 loop |
|---|---|---|
| 判定 | 模型自述 | Lean 内核 |
| 失败处理 | 重新生成（可能重复同一个错） | 把编译器报错原文回灌 |
| 防作弊 | 无 | `sorry`、自造 `axiom`、偷换命题全部拦下 |
| 成本 | 不可见 | 每次尝试的 token / 美元 / 耗时落到 CSV |
| 环境故障 | 当成“证明错了” | 单独判为 `INFRA`，不烧重试 |

## 安装

需要 Python 3.9+ 和一个 Lean 4 工具链（推荐 elan）。脚本只用标准库，无第三方依赖。

```bash
git clone https://github.com/gyy147852qq-boop/lean-proof-loop.git ~/.claude/skills/lean-proof-loop
```

放进任何 skills 目录都能用，`scripts/` 里没有硬编码路径。

## 快速开始

```bash
python scripts/leanloop.py doctor --project <lean项目>
python scripts/leanloop.py run    --project <lean项目> --statement p.lean --backend stub
python scripts/leanloop.py run    --project <lean项目> --statement p.lean \
  --backend openai --base-url https://api.deepseek.com --model deepseek-flash --budget 0.5
python scripts/leanloop.py verify --project <lean项目> proofs/p.lean
```

题目文件只需要一个 `sorry`，不必手写标记：

```lean
theorem target (n m : Nat) (h : n ≤ m) : n + (m - n) = m := by
  sorry
```

命题不叫 `target` 就传 `--target <名字>`。

## 命令

| 命令 | 作用 |
|---|---|
| `doctor` | 预检：lake、toolchain、manifest、内存余量、编译冒烟测试 |
| `prepare` | 把任意定理文件规范成 marker + sorry 的洞 |
| `run` | 主循环：生成 → 编译 → 回灌 → 重试 → 审计 → 记账 |
| `verify` | 只判定已有证明文件 |
| `selftest` | 对抗自检：判定器必须拒掉每一种伪造 |

后端：`stub`（确定性、零成本，用来验证流水线）和 `openai`（任何 OpenAI 兼容 `/chat/completions`，含 vLLM / llama.cpp / Ollama 本地模型）。

## 已验证（Windows + Lean 4.36/4.37 + Lake 5.0，32 GB）

- core Lean（无 Mathlib）：真实 DeepSeek 4/4 解出，7 次尝试共 $0.0091，单次约 $0.0013
- 抗伪造：留 `sorry`、自造 `axiom`、证错命题三种全拒；公理无关的定理能被正确接受
- 干净目录复验：4/4 PASS
- 环境故障：坏工具链 → `INFRA` + 连续 2 次 abort + exit 3，不重试、不回灌模型
- Mathlib：24 线程 8 分钟只出 50 个 olean 就 `0xC0000017`（提交峰值 62.5 GB）；8 线程峰值约 24 GB，稳定推进

## 目录

```
SKILL.md                     给 agent 的使用说明
scripts/leanloop.py          doctor / prepare / run / verify / selftest
scripts/build_mathlib.ps1    Mathlib 编译：jobs 自适应 + 内存采样 + OOM 自动降档
references/lean-pitfalls.md  实际踩过的坑（manifest、OOM、公理、锁等待…）
references/bounty-pools.md   池子、真实成功率、提交清单、怎么挑题
assets/problem_template.lean 题目模板
```

## 它不解决什么

公开猜想单题命中率 1–3%，期望成本高于赏金。这是流水线 + 彩票，不是收入来源。
`references/bounty-pools.md` 里有池子对比、成本模型和提交清单。
