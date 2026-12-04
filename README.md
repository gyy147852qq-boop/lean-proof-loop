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
PASS / LOGIC / TIMEOUT / INFRA   +   每次尝试的 token 与美元
```

只有四项同时成立才算 `PASS`：退出码 0、无 `error:`、无 `sorry`/`admit`/`sorryAx`、公理 ⊆ 允许集合。
模型说“证出来了”不算，看起来对也不算。

## 为什么不是“直接问大模型”

| | 直接问模型 | 这个 loop |
|---|---|---|
| 判定 | 模型自述 | Lean 内核 |
| 失败处理 | 重新生成（可能重复同一个错） | 把编译器报错原文回灌，并按错误类型给提示 |
| 防作弊 | 无 | `sorry`、自造 `axiom`、偷换命题、伪造审计行全部拦下 |
| 成本 | 不可见 | 每次尝试的 token / 美元 / 耗时落到 CSV |
| 环境故障 | 当成“证明错了” | 单独判为 `INFRA`/`TIMEOUT`，不烧重试 |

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
python scripts/leanloop.py verify --project <lean项目> --expect p.lean proofs/p.lean
```

题目文件只需要一个 `sorry`，不必手写标记：

```lean
theorem target (n m : Nat) (h : n ≤ m) : n + (m - n) = m := by
  sorry
```

命题不叫 `target` 就传 `--target <名字>`，或在文件顶部写 `-- @target <名字>`。

## 命令

| 命令 | 作用 |
|---|---|
| `new` | 新建最小 core-Lean 项目（lakefile + toolchain + 示例题） |
| `doctor` | 预检：lake、toolchain、manifest、内存余量、编译冒烟测试 |
| `prepare` | 把任意定理文件规范成 marker + sorry 的洞 |
| `run` | 主循环：生成 → 编译 → 回灌 → 重试 → 审计 → 记账 |
| `verify` | 只判定已有证明文件；`--expect` 绑定原题，防弱化 |
| `selftest` | 真实内核对抗自检：拒 7 种伪造、收 5 种正确 |

后端：`stub`（确定性、零成本，用来验证流水线）和 `openai`（任何 OpenAI 兼容 `/chat/completions`，含 vLLM / llama.cpp / Ollama 本地模型）。

## 判定与退出码

| verdict | 含义 |
|---|---|
| `PASS` | 内核通过 + 目标公理干净 |
| `LOGIC` | 候选证明错误（回灌重试） |
| `REPEAT` | 逐字重复已有候选，跳过编译 |
| `EMPTY` | 后端没返回 tactic block；连续两次即停 |
| `TIMEOUT` | 编译超时，杀整棵进程树，不回灌为证明错误 |
| `INFRA` | OOM、manifest、工具链异常；连续两次 abort |
| `BACKEND` | API/鉴权/网络错误，停止批次 |
| `BUDGET` | 预算不足，停止付费调用 |
| `CACHED` | `--resume` 命中，不等于 PASS |

退出码：`0` 全解/全缓存，`1` 有未解出，`2` 后端错误，`3` 环境故障或超时，`4` 预算停止。`verify` 同样区分 `3`（超时/环境）与 `1`（不通过/MISMATCH）。

## 已验证（Windows + Lean 4.36/4.37 + Lake 5.0，32 GB）

- **28 道真实题**：27 解出、1 道诚实失败（调和级数上界，模型把输出预算全烧在推理上），零误判、零伪造 PASS
- core Lean 三批 21 题：$0.0335；Mathlib 四题：$0.0255，含强归纳、无穷递降与求和恒等式
- 真实内核对抗 12/12：留 `sorry`、自造 `axiom`、伪造审计行、命名空间/缩进定理全部正确处理
- 离线回归 56 项；干净目录复验 7/7
- `--verify --expect` 对改写/弱化命题判 `MISMATCH`；`native_decide` 默认拒绝并点名生成公理
- 环境故障：坏工具链 → `INFRA` + exit 3；编译超时 → 杀进程树 + exit 3，不重试、不回灌模型
- Mathlib：官方缓存 9165 个文件约 6.5 分钟；24 线程构建 62.5 GB commit 直接 `0xC0000017`，8 线程稳定

并行与持续验证（实测）：

- `--jobs 2` 跑三道 Mathlib 题：3/3 首轮解出，共 $0.000927；两个冷启动 compile 同时约 118 s，第三个等空闲 worker 后 48 s；随后 `verify` 3/3 通过
- 共享预算账本在并行下生效；注意 CSV 的 `cum_usd` 按完成顺序刷新，会非单调，看 JSON 里的 `spent_usd`
- GitHub Actions 在 `windows-latest` 与 `ubuntu-latest` 上跑 56 项回归（mock lake，不需要 Lean）
- 硬题重跑（调和级数上界）：第 1 轮回灌后暴露真缺口——它把 `harmonic_eq_sum_Icc` 猜成了 `harmonic_eq_sum_range`；两轮空响应即停，$0.0120 收工

## 目录

```
SKILL.md                     给 agent 的使用说明
scripts/leanloop.py          new / doctor / prepare / run / verify / selftest
scripts/test_leanloop.py     56 项离线回归（mock 后端，不需要 Lean）
scripts/build_mathlib.ps1    Mathlib 编译：jobs 自适应 + 内存采样 + OOM 自动降档
references/lean-pitfalls.md  30 条实际踩过的坑
references/bounty-pools.md   池子、真实成功率、提交清单、怎么挑题
assets/problem_template.lean 题目模板
.github/workflows/           CI：两个平台跑同一套回归
```

## 它不解决什么

公开猜想单题命中率 1–3%，期望成本高于赏金。这是流水线 + 彩票，不是收入来源。
`references/bounty-pools.md` 里有池子对比、成本模型和提交清单。
