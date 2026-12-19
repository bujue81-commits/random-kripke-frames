# ML_as 的 Craig 深度界线与审稿核对

基线为研究分支的 `462524b`，含 `3b582aa`。对应[正文](../paper/CRAIG_DEPTH.md)。一般 FMP 仍开放。下述论证没有假设每个失败公式都有有限反例。

## 文献对照与优先权

本表区分书目定位与独立推导。网络对 Goranko 和 Kracht 的原文链接返回 403。以下页码及文献内容据仓库已有引文，尚未逐页复核，不能据此声称首创。

| 来源 | 与本稿的联系 | 投稿前须查明 |
|---|---|---|
| [Goranko 2020, AiML 13, 249–268](https://www.aiml.net/volumes/volume13/Goranko.pdf)，命题 4.2(ii) 及 265–266 页 | 全局语言的正上极限像判据、完备性问题。这里仅需满有界态射保持有效性这一方向 | 对照原文的语言、有限框架与可数框架之别，检查是否已给插值结论 |
| [Goranko 与 Kapron 2003](https://doi.org/10.1007/s001530100135)，Archive for Mathematical Logic 42, 221–243 | 可数随机框架的扩张性质提供共同后继背景。本文直接对有限样本并合估计 | 检查共同后继公理是否限于同一前驱下的元组，是否容许重复及自环 |
| Sliusarev 学位论文英文摘要 §3.2，见[已有摘录](RELATED_WORK.md) | 固定阶扩张性质足以推出本文需要的共同后继性质 | 查原文的 Ext 参数及适用分布，区分 Horn 闭包模型 |
| [Kracht, Tools and Techniques in Modal Logic](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf#page=144) | 对照蕴涵式 Craig 定义。此处插值公式只用共享字母，可以任意深 | 核对常量、空共享集、全局后承与局部蕴涵的约定。另检索 confluence、Church–Rosser、amalgamation 与 Craig failure 的组合 |

即使较弱逻辑已有反例，扩张中也可能新增插值公式。要移植该反例，须验证两条蕴涵不能在扩张中同时成立。这里固定的 18 点像承担这一工作。仓库已有 [DISJOINT_WINDOWS](../paper/DISJOINT_WINDOWS.md) 的虚共享字母路线，比较优先权时要分别记录一般失败、单共享字母、最小深度及机器核验。

## 审稿清单

- [x] 概率空间有 $2^{n^2}$ 个等可能带标号关系，自环参与抽样。`fairLimit` 用任意正整数 $k$ 控制失败比例小于 $1/k$。先在样本上量化所有赋值和点，再取概率。
- [x] `craig_correspondence` 的反向赋值取 $p=R(i)∩R(j), q=R(i), r=R(k)$。四重交为空保证后两行在 $p$ 上不相交。允许重复，公共后继无须从根可达一步。
- [x] `craig_valid` 的独立核对。固定四元组有 $d≤4$ 个不同源点，每列成功率为 $2^{-d}$。先删去共同前驱限制再并合，失败率至多 $n^4(15/16)^n$。无需对根再乘 $n$。
- [x] `craig_no_interpolant` 与 `no_craig_property`。JSON 的旧点为 0、1，新点编号 $2+4I+O$。根 17 与 5 分别取 $(3,3),(0,3)$。两次赋值的 $p$ 互补，两根都映到真。每行都看到两色，满射保证全局算子。Lean 的 `both_agree` 用结构归纳直接实现这一点。
- [x] `small_side_craig` 仅对基本语言、非空共享字母、两侧均至多二且一侧至多一。复制模型时新根与普通副本分开，故第二根有环也不会破坏匹配。中心副本入边含新根，出边仍全。不能推出两边含全局算子时同样的下界。
- [x] `verify_craig_depth.py` 单独固定命题类型，递归编译导入闭包，核对公理报告，再以 leanchecker --fresh 重放。有限脚本对生成证书与已存 JSON 作结构比较，检查四张商映射。512 个三点关系中 272 个通过，不能据此外推任意阶。
- [ ] 外部文献逐页核查及优先权检索。

## 加强结论与独立概率估计

[UniformCraig.lean](../RandomKripke/UniformCraig.lean) 把全称量词移入高概率事件。对每个候选 $I$，先在左模型根 17 计算真值。若真，则右模型根 5 使 $I→B$ 失败。若假，则左模型使 $A→I$ 失败。这一选择与随机样本无关。凡映满该框架的样本同时继承所有相应失败，再与 $A→B$ 有效事件相交即可。这里没有对无穷多个零概率极限作并合。

**手写的显式误差界。** 对 $n≥2$ 固定不同的 $u,v$，令 $C=R(u)∩R(v)$。每行 $x$ 看到 $C$ 的失败率至多 $(7/8)^n$。要看到补集，对 $x≠u$ 要求某列有 $x$ 的边且无 $u$ 的边，对 $x=u$ 则用 $v$ 代替 $u$，失败率均为 $(3/4)^n$。另在其余 $n-2$ 个点中分别寻找与 $u,v$ 双向相连的根，以及指向二者且二者均不指回的根。每个模式每次概率 $1/16$，不同候选点所用边互异。用正文相同的互补赋值即可。故同时结论的失败概率至多

$$n^4(15/16)^n+n(7/8)^n+n(3/4)^n+2(15/16)^{n-2}.$$

## 两个单点词缺失的二项式证明

**Lean 已证明极限结论。** 下式用无序点对说明计数。 对 $2≤s≤n$ 固定 $S$ 和其中两点。仅看指向 $S$ 的 $n$ 行。内部 $s$ 行只能全零，外部每行有 $2^s-2$ 种选择。其余列任意。对集合与点对并合，令 $X_s$ 服从参数 $n,2^{1-s}$ 的二项分布，得到

$$P_s≤\binom{s}{2}\binom{n}{s}(2^s-2)^{n-s}/2^{sn}
=\binom{s}{2}2^{-s} \Pr(X_s=s).$$

[TwoTraceWeight.lean](../RandomKripke/TwoTraceWeight.lean) 用 `bin_le` 证明抽去点对因子后的整数上界。固定 $s$ 时点概率以指数压过多项式而趋零。对 $m≥2$，尾和 $∑_{s≥m}\binom{s}{2}2^{-s}=(m^2+m+2)2^{-m}$，可由相邻两项相减验证。先取大 $m$ 再处理有限前段即可。[TwoTraceCount](../RandomKripke/TwoTraceCount.lean) 中的并合按有序对用 $s^2$ 作上界，[TwoTraceLimit](../RandomKripke/TwoTraceLimit.lean) 用扩张性质控制有限前段，用可望远镜求和的上界控制尾部，得到 `fair_two_trace` 和 `mark_valid_unconditional`。

## 单点缺失与非对称插值

**已形式化。** [SingletonInterpolation](../RandomKripke/SingletonInterpolation.lean) 的等价判据允许插值公式有任意深度和全局算子。若几乎必然所有独立集中的点都可单独命中，$◇p$ 就是插值公式。反过来，若样本中有 $x∈S$ 未被单独命中，取 $p=\{x\}$、$r=S∖\{x\}$。在扩张性质下，样本按“是 $x$、能看到 $x$、其余”映满同一张三点图。十八点模型上的左蕴涵迫使插值公式在第二类点上成立，右蕴涵却在这些点失败。

令 $Y$ 数带标记的成功摆放 $(S,x)$，其中 $|S|=k$。取 $k=2m>0$、$8k^4≤2^m$、$n=k2^k$。证明用自然数计算样本数，不用浮点数或 Stirling 公式。

| 证明环节 | 代码与结论 |
|---|---|
| 期望 | [SingletonMean](../RandomKripke/SingletonMean.lean) 用二项分布众数得到 $\mathbb E Y≥1/4$ |
| 固定一对摆放 | [SingletonOverlap](../RandomKripke/SingletonOverlap.lean) 与 [SingletonRatios](../RandomKripke/SingletonRatios.lean) 区分共有行、独有行、外部行 |
| 重叠求和 | [SingletonClasses](../RandomKripke/SingletonClasses.lean)、[SingletonSizes](../RandomKripke/SingletonSizes.lean)、[SingletonSecond](../RandomKripke/SingletonSecond.lean) 按交集大小求和。同集合不同标记单独用双缺失计数 |
| 概率与逻辑 | [AsymmetricCraig](../RandomKripke/AsymmetricCraig.lean) 给出 $\mathbb E [Y^2]≤16(\mathbb E Y)^2$，故 $\Pr(Y>0)≥1/16$，再推得 `asymmetric_craig` |

这个子序列下界足以直接排除插值。下面给出另一条经过固定有限像的证明。

## 五点正概率像

**已形式化。** [MarkFivePositive](../RandomKripke/MarkFivePositive.lean) 证明对任意 $N$，存在 $n≥N$ 使到 `markFive` 的满有界态射存在概率至少为 $1/2048$。由此得到 `mark_five_positive`、`mark_five_theory` 和沿原路线的 `copies_via_mark_five`。

固定一组带标记的列，并条件于摆放成功。令 $E$ 为独立集外在该独立集中没有后继的所有点组成的集合。其大小服从均值为 $k$ 的二项分布。取 $k=1024c^2$ 且 $c$ 足够大。[CompletionTail](../RandomKripke/CompletionTail.lean) 通过对称位置的点概率比较，证明 $|E|≥k+c$ 的条件概率至少为 $1/4$。[CompletionCount](../RandomKripke/CompletionCount.lean) 与 [CompletionMean](../RandomKripke/CompletionMean.lean) 按 $E$ 的身份分别计数，扣掉有源点看不到 $E$ 的情形，保留至少 $1/8$ 的成功摆放期望。二阶矩界给出存在可补全摆放的概率至少为 $1/1024$。再扣掉三点扩张性质失败的样本，[CompletionMap](../RandomKripke/CompletionMap.lean) 给出满有界态射。

更强的完整子序列极限结论和一般奇数编号的构造仍为手写证明。一般 FMP 仍开放。

## 复现记录

在仓库根目录使用 Python 3.12.14 和 Lean 4.36.0。两个闭包有大量重叠，声明数不能相加。

```sh
python -X utf8 experiments/verify_craig_depth.py --replay
# Checked 678 Lean declarations in 68 modules.
python experiments/verify_uniform_craig.py
# Checked 565 Lean declarations in 51 modules.
python experiments/two_trace_weight.py
# n=1: 0 bad frames, 0 witnesses
# n=2: 1 bad frames, 1 witnesses
# n=3: 46 bad frames, 51 witnesses
# n=4: 5846 bad frames, 7302 witnesses
```

最后一个脚本逐关系、逐集合计算未命中成员数，并核对带标记摆放的一阶矩和二阶矩。四点时 7302 是带见证的计数，同一框架可能多次出现。单独重放整数不等式可在临时目录执行以下命令，源文件路径相对于仓库根目录。

```sh
set -e
export LEAN_PATH="$(mktemp -d)"
mkdir -p "$LEAN_PATH/RandomKripke"
lean -o "$LEAN_PATH/RandomKripke/MissedBinomial.olean" RandomKripke/MissedBinomial.lean
lean -o "$LEAN_PATH/RandomKripke/TwoTraceWeight.olean" RandomKripke/TwoTraceWeight.lean
leanchecker --fresh RandomKripke.TwoTraceWeight
```
