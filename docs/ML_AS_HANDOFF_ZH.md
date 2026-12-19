# 随机 Kripke 框架研究交接

**接手入口**　仓库 [bujue81-commits/random-kripke-frames](https://github.com/bujue81-commits/random-kripke-frames/tree/research/three-point-central-frames)，分支 `research/three-point-central-frames`。本轮研究基线为 `3b582aa`。请从此分支开始，默认分支可能缺少下列成果。本文专门交接 ML_as 方向，早期有限目标计数另见 [旧交接](RESEARCH_HANDOFF.md)。

## 给新账号的第一条指令

> 请先读 docs/ML_AS_HANDOFF_ZH.md 和 paper/CRAIG_DEPTH.md，确认当前分支及 Git 状态，运行有限核验并重放 Lean。优先审查 Craig 插值的深度界线，独立检查定义、概率模型和文献优先权。随后按本文的任务一推进。请区分已形式化结论、手写证明和猜想，记录实际核验输出，不要把一般 FMP 标成已解决。

## 取回与复现

在空目录执行，已克隆的仓库可用 git fetch origin 后切换对应分支。新账号使用自己的 GitHub 身份。若没有上游写权限，可在自己的 fork 中保留研究分支，提交 PR。交接不涉及转移仓库所有权。

```sh
git clone --branch research/three-point-central-frames https://github.com/bujue81-commits/random-kripke-frames.git
cd random-kripke-frames
git status -sb
git log -3 --oneline
git merge-base --is-ancestor 3b582aa HEAD
```

最后一条命令应返回退出码 0。使用 Python 3.11+、Lean 4.36.0 和同版本 leanchecker，版本由根目录 lean-toolchain 指定。下列命令从仓库根目录运行，无需 Mathlib。不要用 Python 的 -O 选项。

```sh
python --version
lean --version
python experiments/craig_depth.py
python experiments/phase_separation.py
python -X utf8 experiments/verify_craig_depth.py --replay
```

基线完整重放通过，输出包括 `Checked 587 Lean declarations in 52 modules.`。这是依赖链合计。还应看到 512 张三点图中 272 张满足四后继条件，以及两个有限证书通过。驱动脚本会先编译、检查证明依赖并调用 leanchecker，再串行运行有限审计。请等进程退出码为 0。只跑 Python 有限枚举不能替代形式证明。修改代码后以新日志为准。

## 目标与术语

在 n 个有标号点上，包括自环在内的每条有向边独立以 1/2 出现。框架有效指对所有赋值、所有点成立。ML_as 收集框架有效概率趋于 1 的公式。**主问题仍开放。** 每个不属于 ML_as 的公式，是否都在某个验证整个 ML_as 的有限框架上失败？

[总证明稿](../paper/ALMOST_SURE_FMP.md) 和 [中文导读](ALMOST_SURE_FMP_ZH.md) 给出了两种语言间的归约。固定有限框架 S 是正概率像，指随机框架存在到 S 的满有界态射的概率上极限大于零。这里允许概率振荡。一般 FMP 归结为能否给每个失败公式找到这样的固定有限反例。不能让目标大小随样本大小无界增长。

## 证据分层与文件地图

| 研究基线 | 已有结果 | 核验边界 |
|---|---|---|
| 3b582aa | [Craig 插值](../paper/CRAIG_DEPTH.md) 在普通和全局语言均失败。基本语言两边共享字母时，最小失败最大深度为 2 | [反例](../RandomKripke/CraigDepth.lean) 和 [下界](../RandomKripke/ShallowInterpolation.lean) 已无条件形式化 |
| 3b582aa | 深度 1 对 3 的非对称反例 | [MultiplicityBridge](../RandomKripke/MultiplicityBridge.lean) 中 mark_valid 依赖 twoTraceProperty 的概率估计，copies_no_interpolant 依赖 positiveImage markFive |
| 668e9ef | [奇数编号构造](../paper/PHASE_SEPARATION.md)，不共享字母时深度 3 的分离、5 点和 50 点有限像、概率子序列 | [深度二下界](../RandomKripke/PhaseSeparation.lean) 已形式化，重叠计数、极限和一般像构造为手写证明 |
| 068768a、1aef439 | [三层可见性](../paper/THREE_LEVELS.md) 和 [同步命中](../paper/JOINT_HITS.md) | 带限制分类，概率部分待独立审阅。没有解决任意三测试 |
| 55de341 及更早 | [两测试分类](../paper/PAIR_CAPACITY.md)、[调色板归约](../paper/PALETTE_CAPACITY.md)、[有限像判据](../RandomKripke/AlmostSureFMP.lean) | 逻辑归约与具体概率分类分开核验。固定测试数量的结果不能直接推出一般 FMP |

## 建议下一步

**任务一，独立审查并整理论文。** 先检查 craig_correspondence、craig_valid、craig_no_interpolant、no_craig_property、small_side_craig。反例左右只共享 p，同一张 18 点框架上采用不同赋值与选定点。忘掉私有字母后，两边都映到同一张两点图且根像相同。核对 [JSON 证书](../experiments/results/craig_depth.json) 和 [驱动脚本](../experiments/verify_craig_depth.py)。查阅随机框架的几乎必然逻辑、共同后继公理和 Craig 插值的既有文献，逐项记录出处及覆盖范围。尚未确认首创性。交付一份独立的文献对照和审稿清单。正文可只依赖深度二的无条件结果。

**任务二，降低额外假设。** 从 CRAIG_DEPTH 第 5 节入手，先形式化独立集上两个单点命中同时缺失的概率趋零，再攻 PHASE_SEPARATION 第 3 至 7 节的 a=1 特例。只需证明五点目标的正上极限，无需先证明整个区间的子序列极限。验收标准是把 mark_valid 和 copies_no_interpolant 的两个概率前提分别消去，保留可重放的定理类型检查。

**任务三，回到一般 FMP。** 读 [深度三归约](../RandomKripke/DepthThreeReduction.lean)、[单着色归约](../RandomKripke/PaletteReduction.lean) 和 [固定测试归约](../RandomKripke/TestFragment.lean)。优先找出不属于现有分类的三测试记录表，例如存在两个互不包含的可见集合且自身属性组合超过三种。先用小实例排除重复情况，再尝试统一的概率趋零判据或固定正概率像构造。记录覆盖范围和反例，避免把有限搜索当作极限定理。

## 交接范围

本次同步包含 4ed13a3 之后到 3b582aa 的 12 个研究提交和本交接文档。复现所需源文件在 Git 中。旧工作区未提交的目标计数、度数界和 reciprocal 等探索脚本没有纳入这条研究线。聊天历史、本机路径、账户凭据及本地压缩包均无须复制。原账号的推送授权不会自动移交给新账号。
