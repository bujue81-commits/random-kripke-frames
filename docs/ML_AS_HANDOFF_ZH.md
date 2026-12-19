# 随机 Kripke 框架研究交接

**接手入口**　仓库 [bujue81-commits/random-kripke-frames](https://github.com/bujue81-commits/random-kripke-frames/tree/research/three-point-central-frames)，分支 `research/three-point-central-frames`。原始研究基线为 `3b582aa`。当前进展见[审稿记录](CRAIG_REVIEW_ZH.md)和[非对称插值定理](../RandomKripke/AsymmetricCraig.lean)。请从此分支开始，默认分支可能缺少下列成果。本文专门交接 ML_as 方向，早期有限目标计数另见 [旧交接](RESEARCH_HANDOFF.md)。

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

原基线的 52 个模块含 587 条声明。加入非对称反例和五点像的无条件证明后，重放输出为 `Checked 678 Lean declarations in 68 modules.`。这是依赖链合计。还应看到 512 张三点图中 272 张满足四后继条件，以及两个有限证书通过。驱动脚本会先编译、检查证明依赖并调用 leanchecker，再串行运行有限审计。请等进程退出码为 0。只跑 Python 有限枚举不能替代形式证明。修改代码后以新日志为准。

## 目标与术语

在 n 个有标号点上，包括自环在内的每条有向边独立以 1/2 出现。框架有效指对所有赋值、所有点成立。ML_as 收集框架有效概率趋于 1 的公式。**主问题仍开放。** 每个不属于 ML_as 的公式，是否都在某个验证整个 ML_as 的有限框架上失败？

[总证明稿](../paper/ALMOST_SURE_FMP.md) 和 [中文导读](ALMOST_SURE_FMP_ZH.md) 给出了两种语言间的归约。固定有限框架 S 是正概率像，指随机框架存在到 S 的满有界态射的概率上极限大于零。这里允许概率振荡。一般 FMP 归结为能否给每个失败公式找到这样的固定有限反例。不能让目标大小随样本大小无界增长。

## 证据分层与文件地图

| 研究基线 | 已有结果 | 核验边界 |
|---|---|---|
| 3b582aa | [Craig 插值](../paper/CRAIG_DEPTH.md) 在普通和全局语言均失败。基本语言两边共享字母时，最小失败最大深度为 2 | [反例](../RandomKripke/CraigDepth.lean) 和 [下界](../RandomKripke/ShallowInterpolation.lean) 已无条件形式化 |
| 当前工作区 | 深度 1 对 3 的非对称反例 | [asymmetric_craig](../RandomKripke/AsymmetricCraig.lean) 已无条件形式化，使用单点命中缺失的二阶矩。旧的条件版定理仍保留 |
| 668e9ef | [奇数编号构造](../paper/PHASE_SEPARATION.md)，不共享字母时深度 3 的分离、5 点和 50 点有限像、概率子序列 | [深度二下界](../RandomKripke/PhaseSeparation.lean) 已形式化，新工作另证五点像正上极限，一般重叠估计、完整极限和一般像构造为手写证明 |
| 068768a、1aef439 | [三层可见性](../paper/THREE_LEVELS.md) 和 [同步命中](../paper/JOINT_HITS.md) | 带限制分类，概率部分待独立审阅。没有解决任意三测试 |
| 55de341 及更早 | [两测试分类](../paper/PAIR_CAPACITY.md)、[调色板归约](../paper/PALETTE_CAPACITY.md)、[有限像判据](../RandomKripke/AlmostSureFMP.lean) | 逻辑归约与具体概率分类分开核验。固定测试数量的结果不能直接推出一般 FMP |

## 建议下一步

**任务一，独立审查并整理论文。** 先检查 craig_correspondence、craig_valid、craig_no_interpolant、no_craig_property、small_side_craig。反例左右只共享 p，同一张 18 点框架上采用不同赋值与选定点。忘掉私有字母后，两边都映到同一张两点图且根像相同。核对 [JSON 证书](../experiments/results/craig_depth.json) 和 [驱动脚本](../experiments/verify_craig_depth.py)。查阅随机框架的几乎必然逻辑、共同后继公理和 Craig 插值的既有文献，逐项记录出处及覆盖范围。尚未确认首创性。交付一份独立的文献对照和审稿清单。正文可只依赖深度二的无条件结果。

**任务二，消去非对称插值反例的两个概率前提（已完成）。** `mark_valid_unconditional` 使用 `fair_two_trace`。`copies_no_interpolant_unconditional` 使用 `singleton_interpolation_iff` 与 `not_fair_all_singletons`。新驱动逐项检查命题类型。原先建议的五点像路线也已完成。[MarkFivePositive](../RandomKripke/MarkFivePositive.lean) 给出 $1/2048$ 的子序列下界，`copies_via_mark_five` 直接应用旧的条件定理。

**任务三，回到一般 FMP。** 读 [深度三归约](../RandomKripke/DepthThreeReduction.lean)、[单着色归约](../RandomKripke/PaletteReduction.lean) 和 [固定测试归约](../RandomKripke/TestFragment.lean)。优先找出不属于现有分类的三测试记录表，例如存在两个互不包含的可见集合且自身属性组合超过三种。先用小实例排除重复情况，再尝试统一的概率趋零判据或固定正概率像构造。记录覆盖范围和反例，避免把有限搜索当作极限定理。

**任务三的进展。** [RESERVE_SUPPORT](../paper/RESERVE_SUPPORT.md) 固定三个带属性的行，允许删除四个无属性行中的任意子集。16 种情况中，乙至多一个点和两种必需命中模式已在 [ReserveSupport](../RandomKripke/ReserveSupport.lean) 形式化。四种可行情形的正概率像构造是手写证明，其中五点特例已有独立 Lean 证明。只允许一种看不到丙的无属性行时，[最小阶数手稿](../paper/RESERVE_ORDER.md) 给出 $N(r)=r+1+2^r\,2^{2^{r+1}}$，其中 $r$ 是该行要求的点数，其他行只要求一个点。含三个局部测试的公式族给出双重指数阶数。允许额外局部测试并加入二进制计数器，可得三重指数阶数。两项最小阶数结论均待独立复核。详见[中文导读](ALMOST_SURE_FMP_ZH.md#最小反例可以多大)。

执行 `python experiments/verify_reserve_support.py`，本次输出为 `Checked 608 Lean declarations in 56 modules.`。与 Craig 驱动的依赖有重叠，不能相加。有限核验检查了两侧波动各 42 个目标和 36 个临界目标，四点以内的计数，$r=1,2,3$ 的互补清单，以及 34 和 1027 点构造上的公式。有限核验不证明极限概率或最小性。

**双丙属性扩展（手写证明）。** [RESERVE_SPLIT](../paper/RESERVE_SPLIT.md) 允许两个互斥的丙属性，八种无属性行任意删减。乙只要求一个点时，256 种选择中推得 10 种可行。运行 `python experiments/reserve_split.py` 已检查 20 个有限构造。双丙特例中选例外点使用普通点指向大组的边，按是否看到例外点分组使用反向的边。两步使用不同的有向边。

**任意固定数目的丙属性。** [RESERVE_MASKS](../paper/RESERVE_MASKS.md) 将双丙判据推广到丙属性可重叠的情况，给出带限制的 FMP 和判定方法。[中文说明](ALMOST_SURE_FMP_ZH.md#丙属性任意重叠时的判据)列出了判据与计数。三丙互斥时通过 184/65,536 张表。允许重叠时通过 199,399/1,399,696 张表。后一个范围包含前一个。甲乙互斥且不能带丙属性，所有有属性点都必须恰好看到全部丙属性，无属性点必须看到甲。

运行 `python -X utf8 experiments/verify_reserve_masks.py`。含有限表定理的重放输出为 `Checked 687 Lean declarations in 69 modules.`。这是整个依赖链的合计。另有稀疏行计数、首次合格事件、命中表分类和守卫公式的有限核验。使用[公式判定器](../experiments/reserve_decision.py)时，输出的是失败赋值的有限表。可用 `expand_witness` 在规模允许时转移到实际构造上。

**证明边界和下一步。** [ReserveGuard](../RandomKripke/ReserveGuard.lean) 给出语义和标记唯一性，[ReserveSparse](../RandomKripke/ReserveSparse.lean) 给出整数估计。[ReserveTransfer](../RandomKripke/ReserveTransfer.lean) 的 `reserve_guard_fmp` 和 [ReserveDecision](../RandomKripke/ReserveDecision.lean) 的 `reserve_failure_iff` 都保留两个概率前提。先独立审阅手稿第 2 节的统一并合估计和第 4 节选点后对其余行的条件分布，再考虑放宽所有有属性点都必须看到全部丙属性的限制。一般三测试与一般 FMP 均未解决。

## 交接范围

原交接包含 4ed13a3 之后到 3b582aa 的 12 个研究提交。后续研究以当前工作区为准，跨机器复现前应确认新增文件已一并保存。旧工作区未提交的目标计数、度数界和 reciprocal 等探索脚本没有纳入这条研究线。聊天历史、本机路径、账户凭据及本地压缩包均无须复制。原账号的推送授权不会自动移交给新账号。
