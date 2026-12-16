# 公平模型下五点中心框架的分类（研究稿）

**手稿结论。** 3,044 个五点中心目标同构类中，存在满射有界态射的概率有 2,966 类趋零、74 类趋一、4 类不收敛。四个振荡目标的子列极限集各为整个 [0,1]，且在同一随机源上渐近相互独立。所有分类均依赖所链的数学手稿，尚待独立审阅。有限枚举核验了覆盖范围和编码，不能验证极限证明。

[下载逐类 CSV](../experiments/results/five_point_fair.csv)。第一列是 16 位文本编码，导入表格时请保留前导零。第二列为极限类别，第三列为脚本中首先适用的规则。

采用每条有向边和自环独立以 1/2 出现的模型。固定五点中心目标，考察源点数增大时存在满射有界态射的概率。下表按首次适用的规则计数。概率结论依赖相应手稿，程序验证有限分类。

| 判据 | 类型数 | 极限 |
|---|---:|---|
| [全图度数判据](../proofs/NO_SINGLETON_MISS_DEGREE_CRITERION.md)或[局部缺边判据](LOCAL_MISSING_CORE_ZH.md) | 2820 | 0 |
| 存在极限为零的真商框架 | 121 | 0 |
| [完全核心判据](../proofs/COMPLETE_LARGE_CORE_SIGNATURE_CRITERION.md) | 21 | 1 |
| [小纤维和多个支配集](SIGNATURE_RESERVE_ZH.md)新增 | 33 | 1 |
| 拆分具有相同后继的标签新增 | 3 | 1 |
| [缺边森林](MISSING_FOREST_ZH.md)新增 | 1 | 1 |
| [三步链与平行构造](FORCED_CHAIN_AND_PAIRS_ZH.md)新增 | 2 | 1 |
| [截取四点见证的小纤维](THIN_WITNESS_ZH.md)新增 | 1 | 1 |
| [双目的标签障碍](DOUBLE_DESTINATION_OBSTRUCTION_ZH.md)新增 | 1 | 0 |
| [双向缺边障碍](FIVE_POINT_OSCILLATION_ZH.md)新增 | 1 | 0 |
| [子列极限充满整个区间](FIVE_POINT_LIMIT_SET_ZH.md) | 1 | 不存在 |
| [局部缺边排列](LOCAL_PERMUTATION_ZH.md)新增 | 5 | 0 |
| [允许外部单漏行的排列判据](PERMUTATION_EXCEPTIONS_ZH.md)新增 | 3 | 0 |
| [控制漏掉独立集的行数](SMALL_FORCED_FIBRE_ZH.md)新增 | 2 | 1 |
| [同时控制空行和空列](TWO_SIDED_FIBRE_ZH.md)新增 | 1 | 1 |
| [留出标记行的构造](MARKED_ROW_ZH.md)新增 | 1 | 1 |
| [三个标签的缺边与命中判据](THREE_LABEL_BALANCE_ZH.md)新增 | 12 | 0 |
| [标记行无环变体](MARKED_LOOP_PAIR_ZH.md)新增 | 1 | 1 |
| [第二个振荡目标](MARKED_LOOP_PAIR_ZH.md)新增 | 1 | 不存在 |
| [双向缺边与小纤维](THIRD_OSCILLATION_ZH.md)新增 | 2 | 0 |
| [小无边纤维的三种方向](SMALL_AUXILIARY_ZH.md)新增 | 3 | 1 |
| [第三个振荡目标](THIRD_OSCILLATION_ZH.md)新增 | 1 | 不存在 |
| [最后五个趋一构造](LAST_FIVE_POSITIVE_ZH.md) | 5 | 1 |
| [缺边反向判据](FOURTH_OSCILLATION_ZH.md) | 1 | 0 |
| [第四个振荡目标](FOURTH_OSCILLATION_ZH.md) | 1 | 不存在 |

固定中心后，枚举外围四点的 16 个有序边位，含自环。按外围点的 24 个排列取字典序最小的行优先编码，1 表示有边。多个中心可由自同构互换，故共得到 3044 个无标号同构类。

对第一步余下的 224 类，枚举点集的全部非平凡真分划。同一块内每个点能到达的块集合相同，当且仅当该分划定义了满射有界态射。所得商仍有中心。按[主稿](manuscript.tex)中二至四点的公平模型分类查表。若目标能映到一个极限为零的商，那么从源到目标的映射可以与商映射复合，故前者的存在概率至多为后者的存在概率。剩余各类依次检查完全核心、多个支配集、标签拆分、缺边森林、带缺环的构造、四点见证截取法与双目的标签障碍。随后检查双向缺边障碍、振荡算例、局部缺边排列及其外部单漏行推广，并加入单侧、双侧独立集构造及标记行构造。再应用三个标签的判据、标记自环变体及小纤维的方向分析。最后 7 类由交叠二阶矩构造与缺边反向分析处理。

四个振荡目标的规范编码为 0011001100110111、0011011100111011、0011101100110111、0111010101111101。它们的共同概率公式见[全规模推导](FIVE_POINT_PROFILE_ZH.md)，联合极限见[第四个振荡目标](FOURTH_OSCILLATION_ZH.md)。

## 拆分引理

设一个标签接收全部标签的来边，把它复制为固定 \(k\ge2\) 个标签，复制每条入边和出边，原自环扩展为副本间含环的完全关系。若原满射的这一纤维中每个源点都有至少 \(d\) 个出邻点，且 \(nk(1-1/k)^d<1\)，就能实现复制后的目标。事实上，独立均匀地给纤维内的点分配副本编号，联合界给出某行漏掉某编号的概率小于一。选取无遗漏的编号，每行仍满足后继像等式，所有副本非空。

这里 \(n\) 为源点数。对于[两阶段构造](../proofs/TWO_STAGE_FORCED_FIBRE_POSITIVE.md)的 011011101，中心和只漏掉 A 的 Z 标签均可复制。该稿固定独立集后，决定 A、Z 和中心 C 的步骤只揭示终点在独立集或 A 的列。其余列仍独立，Z 和 C 的大小以高条件概率均至少为某个 \(n^\epsilon\)，其中 \(\epsilon>0\) 固定。在这些列中每行命中数的均值至少为 \(n^\epsilon/2\)。切尔诺夫界与逐行联合界保证所有行各命中至少 \(n^\epsilon/4\) 个点的条件概率趋于一。将此要求加入原稿的坏独立集计数，失败数的期望仍为总数期望的低阶量。故可用拆分引理，分别得到 0111011110111111 和 0111011110111011。

对于[重叠二阶矩构造](../proofs/LAST_FOUR_POINT_SECOND_MOMENT.md)的 011010111，中心外只有 \(O(\log n)\) 个点。公平模型中所有行总出度至少为 \(n/3\) 的概率趋于一，故任意这种构造每行在中心内至少有 \(n/4\) 个出邻点。拆分中心得到 0111010111111111。以上两种论证也适用于固定数目的副本。

在仓库根目录运行以下命令。第一行交叉核验四点表，第二行打印分类计数与全部待定编码，第三行核对两个编码及见证的单行计数，并输出两列规模的数值诊断。

```sh
python experiments/manuscript_census_crosscheck.py
python experiments/five_point_census.py
python experiments/five_point_oscillation.py
python experiments/five_point_limit_set.py
python experiments/three_label_audit.py
python experiments/auxiliary_audit.py
python experiments/final_five_audit.py
```

其中 five_point_limit_set.py 核对见证期望公式及其近似，输出由均值换算的概率近似值，未直接测量有限规模的映射概率。three_label_audit.py 从必要边位出发独立生成满足新判据的全部带标号目标，核对该阶段新增的 14 个编码，并检查小规模的边块概率。auxiliary_audit.py 核对小纤维判据、六个新增编码、小候选池计数和三个振荡目标的标记相容性。

final_five_audit.py 复核最后七个编码、五个构造的均值公式及四种内部图案，检查全部 65,536 个带标号矩阵恰好被 3,044 个同构类覆盖，并核对 CSV。加 --write 可重新生成 CSV。
