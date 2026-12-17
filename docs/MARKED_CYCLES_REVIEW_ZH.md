# 缺边循环、有限公理化与标记循环

## 最值得先审的结论

[Goranko 2020，第 265 页，猜想 4.8](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=17) 问，在可数随机框架的逻辑上，能否只增加有限条公理，就得到有限随机框架中几乎必然有效的全部公式。原猜想对普通模态语言和带全称模态的语言都给出否定预测。

[英文证明稿第 1 至 4 节](../paper/NONFINITE_AXIOMATIZABILITY.md)提出一条直接证明路线。读者只需看这四节就能审查主论证。取一个中心和 m 个外围点，保留所有边，只沿外围循环删去 m 条边。

1. 随机框架映满这个目标的概率趋零。因此该目标自己的特征公式几乎必然有效，却在目标上失败。
2. 补回任意一条缺边，映满概率都趋一。因此补边后的框架满足所有几乎必然有效的公式。
3. 固定一个反例赋值。每个局部模态测试至多能单独指出一处缺边。只要 m 大于公式的局部模态算子数，就能补回一条边而保留反例。这与第 2 条矛盾。
4. 对任意有限组候选公理，取同一个足够大的 m。这个框架满足全部候选公理和基础逻辑，仍然不满足第 1 条的特征公式。每个候选公理已对所有赋值有效，所以任意复杂的统一代换也无济于事。

以上推理允许每个公式、每个赋值各自选补哪条边。它不要求在所有赋值下同时保留真值。证明适用于每个固定边概率 \(0<p<1\)，含环并按有序对独立抽样。原猜想对应 \(p=1/2\)。这里没有证明猜想 4.5 的无限特征公式公理化，也没有排除递归公理化。

## 额外结论与依赖

给定 \(v\ge1\) 个可用变量，问至少需要多深的几乎必然有效公式，才能在上述目标上失败。设 \(h=\lceil m/(2^v-1)\rceil\)。[第 5 节](../paper/NONFINITE_AXIOMATIZABILITY.md#5-exact-variable-and-depth-bounds)推导出以下精确界。

| 语言 | 最小深度 | 下界额外使用的引理 |
|---|---:|---|
| 带全称模态，每个算子计一层 | \(h+1\) | [增加一个外部点](../paper/CYCLE_RESERVE.md) |
| 普通模态 | \(h+2\) | [让指定点看不到例外行](../paper/ROOTED_MISSING_CYCLE.md) |

例如 m 为 4 且只有一个变量时，两种语言分别需 5 层和 6 层。普通语言下界只需要沿一条子列构造高概率反例，足以排除全序列有效概率趋一。审稿时尤其应检查指定点所在行与其他候选共享边位时的二阶矩计算。

[标记循环原稿](../paper/MARKED_CYCLES_ZH.md)另有两个后续结果。[计数稿](../paper/MARKED_CYCLE_COUNTS_ZH.md)把“能否映满”推广到“有多少个映射轨道”，给出联合泊松近似及一个 11 点参数偏差例子。[真商稿](../paper/MARKED_CYCLE_QUOTIENTS_ZH.md)证明该族的全部真商都趋一，与深度下界共用外部点引理。这些推导都不参与猜想 4.8 的主证明。

## 核验范围

* [Lean 模块](../RandomKripke/InvisibleEdge.lean)只依赖 Std。exceptions 和 cycle_transfer 检查补边论证，按局部算子出现次数计。image_valid 检查满射有界态射对公式有效性的保持。sound 检查统一代换、分离规则和必然化规则。not_generated 对任意有限公理表给出条件式分离结论。
* Lean 仍假设三件事。原循环验证基础逻辑，每种补边框架验证目标逻辑，且每条循环都能反驳某个目标逻辑公式。这三项的数学理由见英文稿。概率界、特征公式的具体构造、精确深度界都尚未形式化。正式结论仍待独立审阅。
* [类型核验](../experiments/missing_cycle_logic.py)比较 3,768 个颜色分划，并检查 693 个命名构造。[指定点核验](../experiments/rooted_cycle_audit.py)穷举四点框架的全部 65,536 种关系，按 17 个不同的有理边概率核对 6 种固定选择的一阶矩因子，另检验 170,432 次局部类型相等。程序不验证渐近极限。

## 文献边界

* [Goranko 与 Kapron 2003](https://doi.org/10.1007/s001530100135) 已证明可数随机框架逻辑自身不能有限公理化。更强的逻辑可能仍可用有限条附加公理得到，因而这里需要单独的相对分离论证。[Goranko 2020](https://www.aiml.net/volumes/volume13/Goranko.pdf) 引理 2.3、命题 3.5 分别给出特征公式和带中心有限框架的联系。命题 4.7 讨论无穷独立族。本文不依赖其证明。
* Schamm 2002 第 3.3.5 节研究目标分划及一阶矩，详见[已有综述](RELATED_WORK.md)。[Le Bars 2002 摘要](https://lics.siglog.org/2002/LeBars-The01lawfailsforfra.html)与 Goranko 第 3 节已经涉及零一律失败和不收敛。未取得 Le Bars 全文核对所有结论。[Akhmejanova 与 Zhukovskii](https://arxiv.org/abs/2106.13968)讨论无向随机图的存在一元二阶逻辑，概率模型和公式语言均有区别。计数稿使用 [Arratia、Goldstein 与 Gordon 1989，定理 2](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf) 的泊松过程估计。
* [Sliusarev 学位论文英文摘要](https://www.hse.ru/data/2025/10/24/1949835949/2resume_en.pdf)列举了若干受限框架类的几乎必然逻辑。本次按作者、猜想编号、almost sure frame validities、finite axiomatizability、random Kripke frames 等词定向检索，尚未定位到直接给出上述相对分离证明或相同深度公式的论文。这不构成首创性认定。
