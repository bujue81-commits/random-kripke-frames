# 随机 Kripke 框架研究交接

**接手入口**　仓库 [bujue81-commits/random-kripke-frames](https://github.com/bujue81-commits/random-kripke-frames/tree/research/three-point-central-frames)，分支 `research/three-point-central-frames`。原始研究基线为 `3b582aa`。一般 FMP 的最新进展见下文的任务三、[三字母统一排除](ALMOST_SURE_FMP_ZH.md#哪些三字母规则可以统一排除)、[八点见证](ALMOST_SURE_FMP_ZH.md#超出轮廓框架的八点见证)、[对数门槛](ALMOST_SURE_FMP_ZH.md#哪些失效赋值一定能给出有限反例)和[逐轮细分归约](ALMOST_SURE_FMP_ZH.md#从赋值出发什么时候不再分裂)。插值进展见[审稿记录](CRAIG_REVIEW_ZH.md)和[非对称插值定理](../RandomKripke/AsymmetricCraig.lean)。请从此分支开始，默认分支可能缺少下列成果。本文专门交接 ML_as 方向，早期有限目标计数另见 [旧交接](RESEARCH_HANDOFF.md)。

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
python -X utf8 experiments/verify_log_operands.py
python -X utf8 experiments/verify_shadow.py
python -X utf8 experiments/shadow_search.py
python -X utf8 experiments/verify_cross.py
python -X utf8 experiments/verify_marked_six.py
python -X utf8 experiments/verify_seven_projection.py
python -X utf8 experiments/marked_children.py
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

运行 `python -X utf8 experiments/verify_reserve_masks.py`。在 fd97ece，含有限表定理的重放输出为 `Checked 687 Lean declarations in 69 modules.`。这是整个依赖链的合计。另有稀疏行计数、首次合格事件、命中表分类和守卫公式的有限核验。使用[公式判定器](../experiments/reserve_decision.py)时，输出的是失败赋值的有限表。可用 `expand_witness` 在规模允许时转移到实际构造上。

**证明边界和下一步。** [ReserveGuard](../RandomKripke/ReserveGuard.lean) 给出语义和标记唯一性，[ReserveSparse](../RandomKripke/ReserveSparse.lean) 给出整数估计。[ReserveTransfer](../RandomKripke/ReserveTransfer.lean) 的 `reserve_guard_fmp` 和 [ReserveDecision](../RandomKripke/ReserveDecision.lean) 的 `reserve_failure_iff` 都保留两个概率前提。手稿第 2 节的统一并合估计和第 4 节选点后对其余行的条件分布仍值得独立审阅。

**部分内部命中。** [RESERVE_INTERNAL](../paper/RESERVE_INTERNAL.md)允许甲、乙、丙点漏掉部分丙属性。仍要求每种实际丙组合至少有一个代表看到全部丙属性。若存在看不到任何丙属性的无属性点，旧的安全组合覆盖条件可以放宽。对每个包含全部安全组合的可达命中集合，要在甲点和某个安全丙组合上同时出现该命中，而且该安全组合所含属性必须被所有有属性点看到。否则只需对全体丙属性检查这一要求。乙的单点限制保留。详见[中文例子](ALMOST_SURE_FMP_ZH.md#甲乙丙点都可以漏掉部分丙属性)。

[ReserveInternal](../RandomKripke/ReserveInternal.lean)证明了从有限元组到共同命中的推理、守卫语义和有条件的有限反例定理。[InternalDecision](../RandomKripke/InternalDecision.lean)给出了有条件的有限表等价刻画。两个定理都依赖 `internalNecessity` 和 `internalTargets`，对应手稿第 2 节和第 3 至 7 节。指定位置池中的稀疏行整数界已在 [ReserveSparse](../RandomKripke/ReserveSparse.lean) 无条件证明。

执行 `python -X utf8 experiments/verify_reserve_internal.py` 复核完整依赖链、旧判定器与[新判定器](../experiments/internal_decision.py)。本次重放输出为 `Checked 703 Lean declarations in 72 modules.`，含共用的旧模块。两项互斥丙属性时，乙只列一行且只需一个点的 983,040 张候选表中 292 张通过，含原来的 10 张。其中 72 张有无属性点看不到任何丙属性，且安全组合的并没有覆盖全部丙属性。有限核验也把一份十一行的失败赋值转移到 1027 点目标上。这些核验不能代替概率证明。

**守卫之外的排除结果。** [第 8 节](../paper/RESERVE_INTERNAL.md#8-an-obstruction-from-an-independent-reserve-subset)不要求全命中代表。设甲乙合计 $k$ 点。手写证明给出统一估计，高概率下每个非空且内部无边的丙点子集，都会被集合外超过 $(\log_2 k)/20$ 个有属性点漏掉。零遗漏情形的整数界已在 [ReserveKernel](../RandomKripke/ReserveKernel.lean) 形式化。加权界和极限仍是手写证明。例如丙一、丙二互斥，甲、乙、丙一都看到两个丙，丙二只看到丙一。这会迫使丙二集合在自身上没有边且被其余每个有属性点命中，因此被排除。

**去掉两种互斥丙属性的全命中代表假设。** 上一阶段建议研究的九行表已有 [17 点手写证明](../paper/DISJOINT_RESERVES.md#7-a-sharp-17-point-example)。[分类](../paper/DISJOINT_RESERVES.md)在乙只有一行且只需一点时，从 3,456,000 张候选表中选出 368 张，含原先的 292 张。新增加的 76 张中，有 64 张可让缺少全命中代表的丙属性只有固定数目的供应点，另外 12 张需要增长的独立集。对调两种丙属性后只需研究六种增长情形。[最小阶数](../paper/RESERVE_MINIMA.md)按甲允许部分命中或丙一允许部分命中分别给出 17、43、25 和 13、43、21。这些都是手写概率证明，尚待独立审查。

[KernelOverlap](../RandomKripke/KernelOverlap.lean)给出了内部配对的两条整数界。[KernelSeventeen](../RandomKripke/KernelSeventeen.lean)中的具体公式失效是无条件定理，最小阶数和细分阈值依赖 `kernelProfileLaw` 与 `kernelReadyLaw`。[DisjointReserves](../RandomKripke/DisjointReserves.lean)中的守卫 FMP 和有限表刻画依赖 `fourDisjointNecessity` 与 `fourDisjointTargets`。[判定器](../experiments/disjoint_decision.py)可以展开六种单位需求的目标。增长情形有重复行时仅返回有限表，手稿证明有界个候选目标中至少有一个可行。

**不带守卫的一般归约，已无条件形式化。** [Refinement](../RandomKripke/Refinement.lean)中的 `bounded_refutation_iff` 给出精确大小判据。[Stabilization](../RandomKripke/Stabilization.lean)中的 `fmp_stabilization_iff` 把一般 FMP 化成[赋值何时停止分裂](ALMOST_SURE_FMP_ZH.md#从赋值出发什么时候不再分裂)。只使用公式中的字母，先按字母赋值分组，每轮按后继组的集合细分。对每个失效概率不趋零的公式，需找只依赖公式的固定轮数，使存在已稳定的失效赋值的概率上极限为正。轮数可以随公式增加。这个存在性问题仍开放。

加入保留轮廓原像信息的引理后，重新运行 `python -X utf8 experiments/verify_disjoint_reserves.py` 输出 `Checked 752 Lean declarations in 77 modules.`，包括上述两项一般归约。脚本检查了证明依赖并以 `leanchecker --fresh` 重放。三点以内带两个字母的 33,033 个模型上，逐轮细分所得的组数与穷举保赋值满有界态射的最小像阶数一致。另核对了 42 组内部边模式的计数、32,768 个矩阵的两个矩、12 个增长构造和 128 个固定规模方案，其中 20 个方案实际展开。有限检查不能取代极限估计。

**允许交集上的点只看到丙一，手写证明。** [新手稿](../paper/OVERLAPPING_RESERVES.md)假设只带丙一、只带丙二、同时带两者的点都存在，交集上的点只看到丙一，只带丙二的点中有全命中代表。固定这一方向有 256/1,843,200 张表通过。运行 `python experiments/overlapping_reserves.py` 另核对了 180 组配对条件，以及八种设置下各 32,768 个内部矩阵的两个矩。该子类尚未接入判定器，也没有 Lean 概率证明。

**任意公式的对数门槛，已无条件形式化。** [中文说明](ALMOST_SURE_FMP_ZH.md#哪些失效赋值一定能给出有限反例)和[英文证明稿](../paper/LOG_OPERANDS.md)给出精确常数。取所有局部菱形内部公式的真值集合，允许重叠。只合并大小不超过指定门槛的集合。若并集大小不超过 $\lfloor\log_2 n\rfloor-2\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor-6-3d$ 的失效赋值以正上极限出现，就能在某个固定轮廓框架上失效。反向还能把并集大小压到只依赖公式的常数，存在这样的失效赋值的概率趋于一。见 [light_zero_one](../RandomKripke/ProfileSizes.lean) 和 [fmp_iff_log_mass](../RandomKripke/LogTransfer.lean)。仍需处理在所有轮廓框架上都有效但失效概率不趋零的公式。

[LogSharp](../RandomKripke/LogSharp.lean)证明首项系数一对上述剩余公式不可提高。禁止不相交的甲乙两组并集独立、乙非空且看到乙必看到甲，得到的公式在所有轮廓框架上有效，最小正概率反例像恰为五点，稳定失效所需轮数恰为一。[ProfileRules](../RandomKripke/ProfileRules.lean)给出任意字母数局部布尔规则的轮廓框架判据。`trace_rule_iff` 和 `trace_rule_sharp` 另证四种三字母规则与该双组要求在非空两步全通框架上的等价性和最小阶数。

运行 `python -X utf8 experiments/verify_log_operands.py` 输出 `Checked 781 Lean declarations in 78 modules.`，包含依赖审计与 `leanchecker --fresh` 重放。和上一驱动有重叠，不可相加。脚本还复核了 156 个定向边要求、33,033 个带赋值模型以及[两字母](../experiments/results/log_operand_rules.txt)和[三字母](../experiments/results/three_letter_profiles.txt)规则的边界。**以下是有限计算。** 两字母的 65,536 条规则中，63,328 条有轮廓见证。与[旧手稿](../paper/TWO_BIT_RULES.md)比对后，另有 564 条被手稿判为正上极限，这个判断仍依赖手写证明。三字母有 1,695 条极小有轮廓见证的规则，5,128 条极大无轮廓见证的规则。五点像在轮廓判据之外又给出 24 条极小规则，恰为上述四种形式的字母置换。计数和置换识别均为 Python 核验。

**用更少的集合生成字母组合。** [RuleUnions](../RandomKripke/RuleUnions.lean)已无条件证明，在每点都有后继的框架上，若每点的字母组合都由固定底集与 $k$ 个固定集合中的若干个取并得到，则可等价地研究逆像上的 $k$ 字母规则。`union_recurrence_iff` 还允许选择生成集合的方式随样本变化。`generated_rule_image` 以较少字母时的局部规则性质为明确前提。上述四种三字母规则的任一正概率像见证都无法由两个集合生成，随机样本也以趋于一的概率没有这种见证。这两条下界均不依赖两字母手稿。

**剩余规则的有限审计。** 运行 `python -X utf8 experiments/rule_unions.py`。合并轮廓与五点像的正例后重新计算极大剩余规则，得到 5,263 条，按字母置换合并为 900 类，其中 80 类新成为极大项。[列表](../experiments/results/three_letter_residual.txt)中第一列是十六进制允许行，第 $8M+H$ 位表示自身字母组合 $M$ 和命中组合 $H$。`new` 列标出新增极大项。`two` 和 `small` 两列分别对照两字母规则手稿和五点以内目标手稿。前者覆盖 710 类，后者覆盖 680 类，两者都没有覆盖的有 188 类。比对是有限计算，后两列作为正概率像证书仍依赖相应手写证明。见[说明](../paper/LOG_OPERANDS.md#6-fewer-generators-and-the-remaining-three-letter-rules)。

**稀疏删边与八点像，已无条件形式化。** [fair_shadow](../RandomKripke/ShadowLimit.lean)给出任意 $m\ge 1$ 的 $3m+1$ 点目标。核心的每个非空 $j$ 点子集至多删去 $2j-1$ 条有向边，外点只记录一个方向的缺失或全通。样本到目标存在满有界态射的概率沿全序列趋于一。见[中文说明](ALMOST_SURE_FMP_ZH.md#超出轮廓框架的八点见证)和[英文证明](../paper/SHADOW_FRAMES.md)。

上述 188 类中最短的 `081d1b8f00513198` 有 23 行，允许命中组合为 `347/045/046/-/01237/0134/0234/3`。现在已有[八点见证](../RandomKripke/ShadowEight.lean)，仅使用 `0800008000402080` 的五行。这个五行子规则[按包含关系极小](../RandomKripke/ShadowMinimal.lean)，删任意一行后可实现概率趋零。八点是否最小未知。[residual_log_separation](../RandomKripke/ShadowObstruction.lean)证明完整 23 行规则在所有轮廓框架上均不可实现，在随机样本上几乎必然可实现，且几乎必然所有实现都满足对数下界。运行 `python -X utf8 experiments/verify_shadow.py` 得到 `Checked 839 Lean declarations in 87 modules.`，含 `leanchecker --fresh` 与依赖审计。各驱动的统计有重叠。

**手写归约与有限审计。** [第 5 节](../paper/SHADOW_FRAMES.md#5-a-bounded-search-within-this-family)将本族中任意核大小的局部规则搜索化到 $m\le 2^d-1+2d$，此归约待复核。运行 `python -X utf8 experiments/shadow_search.py` 重算[全部 900 个代表](../experiments/results/three_letter_shadows.txt)。共找到 702 个见证，其中 1 个属于原先两列均为零的 188 类。正例均直接检查具体图和行集合，独立于此前两个手稿和本次搜索上界。其余 198 个代表在这一族中未搜到见证，不能据此断言可实现概率趋零。

**三字母统一排除，已无条件形式化。** [原有判据](../RandomKripke/RuleExclusion.lean)排除 179 个编码。[八个代表化为五张表](../RandomKripke/PrunedThree.lean)，其中四个共同化到 `1010108010503000`。[可重叠双组定理](../RandomKripke/CrossLimit.lean)已证明。[新证明](../paper/CROSS_PAIRS.md)按交集是否超过较小组的一半分段，直接求和，避开旧稿的泊松比较。[Lean](../RandomKripke/CrossExclusion.lean)已排除 183 个编码及其全部子规则，并给出两种语言中的几乎必然有效公式。`verify_cross.py` 重放 98 个模块的 918 条声明。

**有限计算。** [Python](../experiments/cross_exclusion.py)核对旧两列均为零的 188 个代表，183 个正式排除，1 个有正式八点像，4 个尚缺形式化的概率证明。183 个编码经字母置换共得 1,085 条不同规则，所有子规则合并去重共 7,836,185,812,800 条。这两个计数未在 Lean 中证明。

**其余四个代表，手写概率证明待独立复核。** 原编码与精简表的对应见[英文第 3 节](../paper/RULE_EXCLUSION.md#3-eight-representatives-reduce-to-five-tables)。三个正例由[两张六点图](../paper/MARKED_SIX.md)给出，手稿主张沿全序列出现概率趋一。[MarkedSix](../RandomKripke/MarkedSix.lean)核验 `200001a100000090` 的五行见证。[OuterSix](../RandomKripke/OuterSix.lean)核验 `00b5018500f100b0` 和 `0001c1a1000000d0` 在同一张图上的两组赋值。`verify_marked_six.py` 重放 87 个模块的 842 条声明，包含给定像前提后的推论。两族图分别覆盖六点旧余表的 8 类和 11 类。按手写结论更新后余 315 类。安装 NumPy 后运行 `python experiments/six_point_audit.py` 可重建有限分类表。

另一七行表 `0181004100000090` 有[手写排除](../paper/SEVEN_PROJECTION.md)。[SevenProjection](../RandomKripke/SevenProjection.lean)已证明必要条件。`verify_seven_projection.py` 重放 92 个模块的 880 条声明。以上各重放范围有重叠。不要将此规则计入正式排除名单。

**一般 FMP 的下一步。** 可以先把投影概率估计形式化。单点情形的外点失败概率是 $3q(1-q)/4$，双点情形是 $q(1-q)/2$，其中 $q=2^{-a}$。用相同的逐列计数和二项质量上界，再接回原规则。六点构造优先复核外标记重合或落入对方集合时的二阶矩，以及按类条件化后到各类的命中概率。另有[14 张子表](../paper/MARKED_SIX.md#9-what-remains-below-the-four-positive-representatives)供继续探索，可先看六行的 `2000018100000090` 和 `200001a100000080`。这份清单只覆盖四个正例下的指定搜索。一般三字母局部规则、三个任意测试和一般 FMP 均未解决。

**重叠丙属性方向。** 独立复核重叠手稿第 3 节对两个不同无属性点名单的联合概率上界，以及第 4 节中两组遗漏大小抵消后按小类再分一次的论证。继续研究相反情形，要求只带丙二的点只看到丙一，交集上的点有全命中代表。先研究甲、乙、只带丙一和交集均只允许全命中，无属性点的丙一和全命中两类有两种乙位，空命中出现且只命中丙二的行只有一种乙位。另可从一般归约入手，研究怎样把一轮局部要求的见证换成有限轮内稳定的见证。此前 [RESERVE_INTERNAL 第 6 节](../paper/RESERVE_INTERNAL.md)中给定首次合格位置后的条件分布仍值得复核。一般三测试与一般 FMP 均未解决。

## 交接范围

原交接包含 4ed13a3 之后到 3b582aa 的 12 个研究提交。非对称插值无条件证明、五点像和全命中丙属性扩展已在 fd97ece 提交。部分内部命中已在 fbc5509 提交。跨机器复现时请确认分支还包含逐轮细分、两种丙属性、对数门槛、八点像和三字母排除的后续提交。旧工作区未提交的目标计数、度数界和 reciprocal 等探索脚本没有纳入这条研究线。聊天历史、本机路径、账户凭据及本地压缩包均无须复制。原账号的推送授权不会自动移交给新账号。
