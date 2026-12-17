# 缺边循环、有限公理化与标记循环

## 最值得先审的结论

[Goranko 2020，第 265 页，猜想 4.8](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=17) 问，在可数随机框架的逻辑上，能否只增加有限条公理，就得到有限随机框架中几乎必然有效的全部公式。原猜想对普通模态语言和带全称模态的语言都给出否定预测。

**公平模型的两版结论已通过 Lean 验证。** [中文导读](FAIR_SEPARATION_ZH.md)解释为什么即使允许无限多条公理，只要每条使用的不同局部测试数有统一上限，仍然不够。[英文证明对照](../paper/FAIR_SEPARATION.md)列出 Lean 定理及手稿与形式化证明的差异。

[独立英文稿](../output/pdf/MISSING_EDGES.pdf)第 1 至 4 页给出主论证。第 5 页给出单变量独立族，第 5 至 8 页另证公式复杂度的精确界。[审阅说明](../paper/MISSING_EDGES_REVIEW.md)列出逐项核验范围。[早期写法](../paper/NONFINITE_AXIOMATIZABILITY.md)使用整个特征公式。取一个中心和 m 个外围点，保留所有边，只沿外围循环删去 m 条边。

1. 记 \(N(S)\) 为没有后继落在 S 中的点集。随机框架中出现 m 个非空互不相交的集合、满足 \(A_{i-1}=N(A_i)\) 的概率趋零。只给最后一个集合分配命题变量，向前驱方向反复应用 \(\neg\Diamond\) 即可命名其余集合。这样就得到一个几乎必然有效、却在这个目标上失败的单变量公式。
2. 原稿论证补回任意一条缺边后映满概率趋一。Lean 在公平模型中证明，对每种补法，存在任意大的样本规模使映满概率至少为四分之一。这就足以推出补边后的框架满足所有几乎必然有效的公式。
3. 固定一个反例赋值。每个局部模态测试至多能单独指出一处缺边。只要 m 大于公式的局部模态算子数，就能补回一条边而保留反例。这与第 2 条矛盾。
4. 对任意有限组候选公理，取同一个足够大的 m。这个框架满足全部候选公理和基础逻辑，仍然不满足第 1 条的单变量公式。每个候选公理已对所有赋值有效，所以任意复杂的统一代换也无济于事。

以上推理允许每个公式、每个赋值各自选补哪条边。它不要求在所有赋值下同时保留真值。证明适用于每个固定边概率 \(0<p<1\)，含环并按有序对独立抽样。原猜想对应 \(p=1/2\)。这里没有证明猜想 4.5 的无限特征公式公理化，也没有排除递归公理化。

## 为什么可以独立选择每一条公式

记上述公式为 \(\psi_m\)，有 k 个外围点的缺边循环为 \(D_k\)。在这个框架上，一行能漏掉的非空集合只能是单个外围点。若 \(\psi_m\) 失败，所有 \(A_i\) 都必须是单点，沿循环走 m 步回到原处，故 k 整除 m。各集合互不相交又给出 \(m\le k\)，所以 \(m=k\)。

因此任选一批长度，把对应公式加到基础逻辑里，再按通常规则推导。只要没有选长度 m，\(D_m\) 就满足所有选中的公理，却反驳 \(\psi_m\)。不同长度集合生成不同的逻辑，数量达到连续统。区分它们只需单变量公式。

## 额外结论与依赖

给定 \(v\ge1\) 个可用变量，问至少需要多深的几乎必然有效公式，才能在上述目标上失败。设 \(h=\lceil m/(2^v-1)\rceil\)。独立稿定理 6 还计算了不同模态子公式的最少数量。只统计最外层为模态算子的子公式，重复出现的相同表达式只计一次。两个最小值可由同一个公式同时达到。

| 语言 | 最小深度 | 最少不同模态子公式数 |
|---|---:|---:|
| 带全称模态，每个算子计一层 | \(h+1\) | \(m+1\) |
| 普通模态 | \(h+2\) | \(m+2\) |

例如 m 为 4 且只有一个变量时，两种语言分别需 5 层和 6 层。独立稿对两种语言都使用[指定点构造](../paper/ROOTED_MISSING_CYCLE.md)。下界只需要沿一条子列构造高概率反例，足以排除全序列有效概率趋一。审稿时尤其应检查指定点所在行与其他候选共享边位时的二阶矩计算。

[标记循环原稿](../paper/MARKED_CYCLES_ZH.md)另有两个后续结果。[计数稿](../paper/MARKED_CYCLE_COUNTS_ZH.md)把“能否映满”推广到“有多少个映射轨道”，给出联合泊松近似及一个 11 点参数偏差例子。[真商稿](../paper/MARKED_CYCLE_QUOTIENTS_ZH.md)证明该族的全部真商都趋一，与早期的全称模态深度下界共用[外部点引理](../paper/CYCLE_RESERVE.md)。这些推导都不参与猜想 4.8 的主证明。

## 核验范围

* [Lean 模块](../RandomKripke/InvisibleEdge.lean)只依赖 Std。exceptions 和 cycle_transfer 检查补边论证，按局部算子出现次数计。image_valid 检查满射有界态射对公式有效性的保持。sound 检查统一代换、分离规则和必然化规则。not_generated 对任意有限公理表给出条件式分离结论。
* [单变量模块](../RandomKripke/CycleSeparator.lean)显式构造公式。cycle_separator_exact 验证长度判别，cycle_logic_recovers 验证闭包能恢复所选的长度集合。fair_one_letter_gap 用标号关系的精确计数定义概率趋一，去掉了原来关于分离公式存在的假设。后续的 [bit_frame_gap](../RandomKripke/ExplicitFrame.lean) 已构造满足扩展性的可数框架，证明它映满这些循环，并用 [fair_two_steps](../RandomKripke/FairTwoSteps.lean) 证明两步可达趋一。[最终证明](../RandomKripke/FairSeparation.lean)结合所有长度同时趋零和补边后沿子序列的概率下界，消除了主结论对两条概率引理的依赖假设。手稿的精确深度和全部模态子公式数界仍是手写证明。
* 在仓库根目录运行 `python experiments/verify_missing_edges.py` 可检查 27 个模块的 327 条定理并运行九组核验。[单变量检查](../experiments/cycle_separator_audit.py)构造 468 个公式，测试 42,912 种赋值，并对所有四点关系分别通过枚举命题赋值和枚举集合分划交叉核对。
* [类型核验](../experiments/missing_cycle_logic.py)比较 3,768 个颜色分划，并检查 693 个命名构造。[指定点核验](../experiments/rooted_cycle_audit.py)穷举四点框架的全部 65,536 种关系，按 17 个不同的有理边概率核对 6 种固定选择的一阶矩因子，另检验 170,432 次局部类型相等。程序不验证渐近极限。

* [反方向的统一传递](FAIR_FRAME_LIMITS_ZH.md)研究可数框架上有效、在有限样本上失败的公式。Lean 已验证缺边矩形覆盖判据和一组统一充分界。[临界区间的两种概率公式](../paper/TRANSFER_WINDOW.md)另有手写证明。两种语言的反例构造、删点引理和重叠事件概率下界已有 Lean 核验。

## 文献边界

* [Goranko 与 Kapron 2003](https://doi.org/10.1007/s001530100135) 已证明可数随机框架逻辑自身不能有限公理化。更强的逻辑可能仍可用有限条附加公理得到，因而这里需要单独的相对分离论证。[Goranko 2020](https://www.aiml.net/volumes/volume13/Goranko.pdf) 引理 2.3、命题 3.5 分别给出特征公式和带中心有限框架的联系。命题 4.7 讨论无穷独立族。本文不依赖其证明。
* Schamm 2002 第 3.3.5 节研究目标分划及一阶矩，详见[已有综述](RELATED_WORK.md)。[Le Bars 2002 摘要](https://lics.siglog.org/2002/LeBars-The01lawfailsforfra.html)与 Goranko 第 3 节已经涉及零一律失败和不收敛。未取得 Le Bars 全文核对所有结论。[Akhmejanova 与 Zhukovskii](https://arxiv.org/abs/2106.13968)讨论无向随机图的存在一元二阶逻辑，概率模型和公式语言均有区别。计数稿使用 [Arratia、Goldstein 与 Gordon 1989，定理 2](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf) 的泊松过程估计。
* [Sliusarev 学位论文英文摘要](https://www.hse.ru/data/2025/10/24/1949835949/2resume_en.pdf)列举了若干受限框架类的几乎必然逻辑。本次按作者、猜想编号、almost sure frame validities、finite axiomatizability、random Kripke frames 等词定向检索，尚未定位到直接给出上述相对分离证明或相同深度公式的论文。这不构成首创性认定。
