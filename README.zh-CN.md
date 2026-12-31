# 守护事件模型的表达能力

**[MIT + NO CLAUDE 许可协议（MITNC-1.0）](LICENSE)** · `LicenseRef-MITNC-1.0` · [上游模板](https://github.com/the-shop/mitnc/blob/c60939f0d38bcd3368c16680de33d2cf96adb87a/LICENSE)

本许可适用于本项目的原创论文、证明、代码、文档和研究数据。第 2 条不向 Anthropic 及条款界定的其他排除主体授予使用权限，涵盖训练、评测等用途。独立用户可按第 2(c) 条自行选择工具。再分发时须保留许可声明及排除条款。第三方材料沿用其原有条款。具体范围以英文许可全文为准。

[英文论文](expressiveness.pdf) · [模型对照表](SURVEY.md) · [Lean 4 证明](lean/) · [有限检查](checks/)

**[IEEE 双栏稿目录](paper/ieee/README.md)** · [打包下载全部双栏 PDF、独立 TeX 源码和许可](paper/ieee/event-structures-ieee.zip)。下表保留原阅读版。

## 《分析事件结构》研究校订本与最新结果

[课本 PDF，320 页](records/第九阶段/宽度三与循环记录/校订本/output/pdf/分析事件结构.pdf) · [随书练习纸，42 页](records/第九阶段/宽度三与循环记录/校订本/output/pdf/随书练习纸.pdf) · [下载互动读本和教材全套](https://github.com/orangecat345/event-structure-expressiveness/raw/refs/heads/main/records/downloads/analysis-of-event-structures.zip) · [研究导航](records/README.md) · [下载 18 组研究复算包](https://github.com/orangecat345/event-structure-expressiveness/raw/refs/heads/main/records/downloads/research-replay.zip)

**三台控制器共用 17 位时，能忘掉跨模块的先后吗？** 在[循环许可模型](records/第九阶段/宽度三与循环记录/README.md)中，若每个切面最多用三个码，最少共需 **130,832** 个可达码。若再要求各台动作日志分别相同就必须同码，最少需要 **135,200** 个，超过 17 位的容量。把宽度上限放宽到四，就已有 130,000 码且能忘掉先后的实现。

[五份恰好 243 码](records/第九阶段/宽度三与循环记录/单起点/五份恰好243码.md) · [六路合流为什么分两组三路](records/第九阶段/宽度三与循环记录/合流计数/逐位/三路上限/README.md) · [一路带数据时的变化](records/第九阶段/宽度三与循环记录/合流计数/逐位/三路上限/带数据/README.md) · [两路 WaitMerge 从 GES 到 RTL](waitmerge2/README.md) · [公开副本说明](records/PROVENANCE.md)

## 循环控制与结构子选择

[同价最优实现的记录宽度能否相差指数倍](controllers/optimal.md) · [验证时可以合并哪些历史](controllers/design.md) · [Lean 证书宽度定理](controllers/ControllerAudit.lean) · [研究结果与复核入口](controllers/README.md) · [32 组复核](controllers/第九阶段/事件结构谱分类/合成算术上同调/总复核.md)。给定循环许可合同，允许历史与强制同切面同码的代价分别为 50、52 码。三份共用 17 位时，同切面至少需要容纳三种内部码，且三种足够。公开版通过两份导出表独立核对有限模型。

## 英文研究稿

| 研究问题 | 主要结论 | 论文与源码 |
|---|---|---|
| I　守护事件系统必须记住什么？ | 更新器可读完整配置时，单份最小成本为冲突图色数，渐近成本为分数色数。 | [PDF](paper/memory.pdf) · [TeX](paper/memory.tex) |
| II　什么时候必须记住并发先后？ | 最低预算附近的记录稳定性、三份宽度全曲线、四份以内混合系统的严格汇合成本。 | [PDF](paper/records.pdf) · [TeX](paper/records.tex) |
| III　单起点与多起点的渐近成本是否会分离？ | 严格分离、最低起点信息率的必要条件、局部更新下的精确曲线与两份 $X,Y$ 混合的全部保留成本。 | [PDF](paper/spectrum.pdf) · [TeX](paper/spectrum.tex) |
| IV　素事件结构怎样测出存储谱？ | 用普通单起点背景测出一类系统的共同谱下端，给出五步静态网络和七边选择树的最小分离例。 | [PDF](paper/contexts.pdf) · [TeX](paper/contexts.tex) |
| V　有多少起点必须保留下来？ | 两种独立测试在三步素结构上分别测得 $6$ 和 $19/3$。近线性规模的分组实验测出普通谱的共同最小值。 | [PDF](paper/surplus.pdf) · [TeX](paper/surplus.tex) |
| VI　并发控制器的一条读线值多少？ | 缺失读线图决定一族素结构的所有保留费用，每个严格谱点都能读出整位预算。两类逐位接口在五份以内严格相乘。 | [PDF](paper/wires.pdf) · [TeX](paper/wires.tex) |
| VII　最低存储倍率首次能在多大规模实现？ | 两类素结构的最优倍率都是整数 $m+1$。只改变写入能读哪些门，首次精确达到该倍率所需的保留数可从 $2m^2$ 降为 2。20 个事件的例子中为 128 和 2。 | [PDF](paper/attainment.pdf) · [TeX](paper/attainment.tex) |

[中文分离证明与有理数估计器](spectrum/selector.md) · [Lean 离散引理](spectrum/Selector.lean) · [复核记录](spectrum/results.txt)

五环和四事件系统都存在严格分离。四事件系统 $X$ 的单起点增长率现已证明大于 [**2.56309246**](records/第九阶段/宽度三与循环记录/恢复边界/README.md)，上界为 3。熵论证是纸面证明。各篇均为讨论稿。使用 Python 和 pdfLaTeX 在根目录运行 `python -B paper/check_series.py` 重建，`--exact` 要求 PDF 逐字节一致。

## 研究续稿

[五份以内严格相乘](contexts/cube.md)。两种逐位读权限系统可任意混合。任意严格表都有一个固定开门方向，可以解出全部指定信号。组合部分由 13 份独立检查的 RUP 反证给出。

**[从缺失读线图计算存储](contexts/wires.md)**。固定一个素事件结构，只改变一族更新器的读权限，就能实现二部图两侧负荷的极小极大覆盖。每个保留数都有精确公式，[任一严格谱点都能读出单次最优位数](contexts/wire_prices.md)。[估计器](contexts/wires.py) · [Lean 下界](contexts/Wires.lean)。

[读权限的逐位价格](contexts/exposure.md)。两族素结构较小侧隐藏 $d$ 位，严格费用为 $2^{1+d}$，允许宽度二只需两码。[多份先后记录](contexts/exposure_order.md)给出最低预算的精确宽度、增加存储时的熵界，以及任意有界价格区间上相对严格谱的一致反向排序。

**[一个触发位检验一组信号](contexts/pool.md)** 测出共同最小谱值的素结构实验只需 $(\log N)^{2+o(1)}$ 个事件、$\Theta(\log N)$ 步。严格费用 $N$，宽度二起只用三码。[重放](contexts/pool.py) · [Lean](contexts/Pool.lean)。

**[两端分别选位](contexts/opposite.md)** 在 $\Theta(\log N)$ 深度下，事件数降到 $(\log N)^{3+o(1)}$。保持两端列名一致，允许位号不同。严格费用、宽度二的三码价格和共同谱下端均保留。[复核](contexts/opposite.py) · [Lean](contexts/Opposite.lean)。

**[可选信号的多对数规模测试](contexts/parity.md)** 在 $O(\log N)$ 深度下，严格费用为 $N=2^p(s^2+1)$ 的素事件结构只需 $(\log N)^{4+o(1)}$ 个事件就能测出相同的 $b(A)$。允许每个交换类出现两个码时总费用降至三。[逐键核验](contexts/parity.py) · [Lean 计数](contexts/Parity.lean)。

**[近线性规模的最低谱值测试](contexts/bits.md)** 在历史恢复条件下，同一族原始位素事件结构测得 $b(A)$。严格码数为 $N$ 时，事件数为 $N(\log N)^{3+o(1)}$，宽度 $w\ge 2$ 时恒为三码。对数指数 3 的最小性限于这种二进制构造。[图论界](contexts/adapted.md) · [核验](contexts/bits.py) · [Lean](contexts/Bits.lean) · [前一版两层门](contexts/layered.md)。

**[十列素结构与最小性](contexts/corners.md)** 原始位素结构可将背景指数降到 $\log_2 10$。对三事件 $H$，恰好达到单选体积下界，三角测试最少 8 列，四角测试最少 10 列。允许逐层改变编码。[验证程序](contexts/corners.py) · [Lean 引理](contexts/Corners.lean)。

**[生成起点的代价](contexts/empty.md)** $H$ 的自由起点只需每份保留一比特，普通独立背景的代价指数却满足 $\log_2 3\le\tau(H)\le3$。即使背景尚未动作，近乎最优的实现也必须区分约 $6^n$ 种联合码。[Lean 引理](contexts/Empty.lean) · [两种有限构造](contexts/empty.py)。

**[三事件的一比特阈值](contexts/flip.md)** $b(H)=\iota(H)=2$，$M(H)=3$，$\rho(H)>2.2518$。$M_k(H^n)=2^nk$ 当且仅当 $2^n\mid k$。归一化指数达到 1 也恰需每份保留一比特的起点信息。[Lean 引理](contexts/Flip.lean) · [两份系统的独立反证](contexts/flip.py)。

**[三事件任意原始读线](contexts/two.md)** 9,703,424 个带标记与读线的组合都满足 $M_2=I_2$。额外起点要严格降低两个保留像的费用至少需要四个事件。[核验器](contexts/two.py) · [压缩证书](contexts/two.json.xz)。

**[三个事件以内全盲读写的完整分类](contexts/blind.md)** 2369 个带标记契约均满足 $M_k=I_k=\lceil kb\rceil$。十一种谱下端，分母最大为五。[余语言推广](contexts/residual.md) · [有理数证书](contexts/blind.json) · [核验器](contexts/blind.py)。

**[省下一码恰需三种记录](contexts/square.md)** 两份顺序系统独立并行，宽度一和二都要 25 码，从宽度三起恰需 24 码。全部交换都来自并行组合。[控制表](contexts/loose24_3s.json) · [全部前缀核验](contexts/square_loose.py) · [最后四份反证](contexts/square_split.py)。

**[素事件结构的共同最小谱点](contexts/prime_grouped.md)** 同一列原始标志素结构测试能测出每个有限素事件结构的 $b$，也适用于保留并发与接口的静态 CSP 和进程代数表示。[三步、20 事件的例子](contexts/prime_surplus.md)满足 $6=b<\iota=19/3<M=7$。[联合复核](contexts/prime_joint.py) · [Lean](contexts/PrimeGrouped.lean)。

**[分组表示定理](contexts/grouped.md)** 同一列单起点背景满足 $M(AC_s)/(s^2+1)\to b(A)$。在满足标签条件且包含这些背景的库中，$b$ 是普通严格谱的共同最小点。[15 事件顺序系统](contexts/surplus.md)满足 $b=4<\iota=17/4$，每个保留量的两种最优值都已求出。[有限分离核验](contexts/grouped_finite.py) · [Lean](contexts/Grouped.lean)。

**[有限节省与普通背景增长率](contexts/compact.md)** 素事件结构测试在 16 列使 $X,Y$ 的联合上界为 50 码，分开相乘为 51。$Z$ 在 20 列为 83 对 84。多份混合系统用单指数规模、只读原始标志的测试可逼近最低边际成本，整体比值趋于 1。[核查](contexts/compact.py) · [Lean](contexts/Compact.lean)。

**[静态 CSP、进程代数和事件结构的谱测试](contexts/static.md)** [五步素事件结构](contexts/projection.md)只读原始标志即可测得保留全部起点的归一化成本，并且[事件数可取多项式规模](contexts/graphs.md)。[顺序树最小性](contexts/minimum.md)给出严格谱分离的最短深度 2。在每个事件身份只标一条边、守护读原始标志子集的树中，任意深度至少 7 个事件，深度二至少 8 个，均可达。[Lean](contexts/Projection.lean) · [程序](contexts/projection.py) · [树枚举](contexts/small_tree.py)。

**[只用普通单起点背景测出最低谱值](contexts/README.md)** 显式五步背景能同时测出保留所有起点的归一化成本。允许这些背景时，普通严格谱中有一个点同时在 $X,Y,Z$ 上取 $5/2,5/2,7/2$。这个[五步系统](contexts/device.md)严格汇合恰需 $N+1$ 码，宽度二只需三码。[异构节省实例](contexts/tag.md) · [Lean](contexts/Context.lean) · [复核](contexts/results.txt)。

**[同步与独立实例的混合乘积](lift/mixed.md)** 四份以内严格汇合恰需 $3^p4^q$ 个码，其中 $p$ 是 $X,Y$ 总数，$q$ 是同步实例 $Z$ 的份数。两份 $Z$ 配一份 $X$ 和一份 $Y$ 时，保留或删除 $Z$ 的指定方形使最优值分别为 144 和 81。[Lean](lift/Mixed.lean) · [双枚举复核](lift/mixed.txt)。

**[四份严格汇合恰好 81 码](lift/README.md)** 任意共享编码的 $X,Y$ 混合也适用。两个枚举器独立复核双份有限引理。[五份的精确值](records/第九阶段/宽度三与循环记录/单起点/五份恰好243码.md)为 243，封闭了[原先的区间](lift/five.md)。[Lean](lift/Lift.lean) · [常规检查](lift/results.txt) · [扩展复核](lift/extended.txt)。

**[两份系统保留两个起点像](recovery/pair.md)** 任意联合编码下 $XX,XZ,ZZ$ 恰需 15、20、28 码。[两份余数定理](recovery/residues.md)给出任意两份 $X,Y$ 的精确费用 $M_{4j+r}=25j+(0,9,15,21)_r$。[饱和切片与奇偶性](recovery/saturation.md)排除了最后一类中的少一码方案，实际起点数不限。

**[起点信息率的门槛](recovery/reserve.md)** 达到 $5/2$ 至少每份保留 $1/5$ 位起点信息。允许起点相关、各份独立更新时，[整条曲线](recovery/factor.md)在每份 1 位处首次到达平台。[13 码最小反例](recovery/patterns.md)说明不能直接按全部标签组合计数。

**[四事件系统突破 5/2](recovery/README.md)** 固定待恢复位置数，随机选择先恢复的坐标。两条互补的熵界给出无条件分离。[一般定理](recovery/general.md)也适用于三事件 $Y$ 及同步 CSP、扩展束事件结构、进程代数共同表示的 $Z$。[加强常数](recovery/sharpen.md) · [Lean](recovery/Recovery.lean) · [验证记录](recovery/results.txt)。

**[最低存储附近的稳定性](stability/README.md)** 全盲四事件系统即使有 $n+o(n)$ 位额外控制存储，仍有一个交换类留下至少 $2^{n-o(n)}$ 种顺序记录。对数价格在零点的右导数恰为 1。[有限常数](stability/one.md) · [Lean](stability/Stability.lean) · [复核记录](stability/results.txt)。

**[三份系统的最优记录宽度](width3/README.md)** 预算门槛恰为 8、12、18、27 码，最优宽度依次为 8、4、2、1。独立检查器复核 17 码不能达到宽度 3。结论适用于四事件系统与三事件方形测试的任意三份混合。[复核入口](width3/proof.py) · [Lean](width3/Reach.lean)。

**[同步测试下的完全抽象](testing/README.md)** 即使所有独立背景的资源价格都相同，也可能有指数多个不同的连通偏序。增加同步测试后可以从标量成本恢复合法词、局部方形及联合观察需求的最低价格。全盲严格汇合只需[一个新事件](testing/one.md)。[有限正价格证明](testing/entropy.md) · [Lean](testing/Testing.lean) · [实验](testing/results.txt)。

**[事件结构与 CSP、进程代数的双向表示](translation/README.md)** 对静态同步和无通信嵌套项给出精确判据，证明在相同观察接口下保留并发方形与资源谱。[四事件 EBES](translation/separation.md) 展示普通强互模拟下的严格汇合成本分离，多起点成本恰为 $\lceil7k/2\rceil$。[双向工具](translation/roundtrip.py) · [Lean 引理](translation/Translation.lean) · [复跑记录](translation/results.txt)。

**[五类控制结构的最优构造](construction/README.md)** 包含两类收集协议的通式、三步协议的 24 组完整前沿及[43 张可执行表](construction/fronts.json)。五路选择与合并每步只翻一位时，最小位宽恰为 7。

**[事件结构、CSP 与进程代数](construction/models.md)** 给出独立链的精确存储与观察定理、共享预算下的 $\sqrt{12}$ 渐近例子和三事件强制记录证明，比较 1,000 个语言的汇合代价。[Lean 引理](construction/Construction.lean) · [复跑记录](construction/results.txt)。

**[真实单起点的渐近成本](spectrum/slice-loss.md)** 递归切片中若到达汇合终点时不合并背景码，可证明增长因子至少为 $2.548$。两张反例表说明正确性本身不保证这一条件。

**[多起点费用与最小谱点](spectrum/multi.md)** 同一张五码表可以从两个起点分别汇合。[有理数证书](spectrum/transport.json)证明归一化下界恰为 $5/2$。单起点的渐近成本仍待确定。

[并发资源的渐近谱](spectrum/README.md) · [下界证书与预算估计](spectrum/estimates.md) · [Lean 引理](spectrum/Resource.lean)

[表示与渐近记忆](representation/README.md) · [并发记录与交换代价](concurrency/README.md) · [零记录下界与读线预算](concurrency/profile.md) · [更新观察充要条件](concurrency/sensors.md) · [英文摘要](ORDER.md)

[联合编码与观察的精确预算曲线](concurrency/branches.md)给出一族严格次乘的例子。每份有五个五环分支时，盲更新下两份完全汇合恰需 356 个码，逐份编码需要 361 个码。

四事件例中，最小预算下的顺序记录可以随副本数线性增长。12 种单条标志读取中，5 种可以让两个次序在二值码上汇合。一般的零记录最优值仍未解出。续稿与下方原论文分别维护。

在根目录运行 `python -B verify_research.py`。需要 Python 3.10+、Lean 4.34.1 和支持 C++17 的 g++。详见[验证记录](concurrency/results.txt)和[尚未判定的预算区间](concurrency/frontier.md)。

## 主定理

固定有限事件身份集，每个身份至多发生一次。观察不隐藏、不合并身份的单事件执行，语言包含空历史且前缀闭。以下三个条件等价。

1. 语言可由采用精确上下文匹配的 CDES 表达。
2. 任意两条历史只要发生过的事件集合相同，下一步可发生的事件就相同。
3. 任意两条这样的历史都具有完全相同的合法后缀集合。

证明的关键是每个目标事件建立一张以完整事件集为键的表。允许时依赖集为空，禁止时要求目标自身已发生，因新鲜性排除这一步。该构造允许不可达事件，表规模可能指数增长。普通 CDES 的使能只依赖集合，故也满足条件 2。Lean 形式化了完整表的充要条件。

对有理权重的有限终止分布，若摘要能由当前摘要和下一个符号确定更新，还必须检查每个正质量前缀的下一符号条件分布，包括停止。相同摘要上的条件行一致，恰好允许通过同一个概率核复现原分布。Lean 证明了行分解以及重放前缀质量的等式，输入概率律的合法性是应用前提。

## 重要推论

- 若 a 添加 c 到 t 的依赖，d 删除同一依赖，则 ad 后可以发生 t，da 后必须等待 c。这个来自 Arbach 等人图 9 的反例区分了顺序敏感的动态因果和集合上下文。Pinna 对照中的单状态动态定义禁止同一依赖的相反编辑。
- 反过来，任意两个不同事件都允许、第三个禁止的语言可由上下文表表达。若某目标可以最先发生且紧接任一其他事件发生，它不能有初始原因，也不能由任何修改者添加尚未发生的原因。因此上述单步动态规则无法表达该语言。两个模型族在这一观察下不可比较。
- EBES 必须同时满足全局静态约束。所有包含目标语言的同身份 EBES 可以合并约束，得到唯一最小外包语言。外包与原语言相等是精确表示判据。
- 固定期限的不同历史能产生任意大的单位测试矩阵。若截面除离散状态外无其他计时信息，则至少需要同样多的可区分中间状态。
- 时间和数据的边缘分布可以完全相同，而联合分布仍可携带共享指标。Lean 验证了有限解码和对角支撑的隐藏源下界。算术张量几何的双误差定理为外部前提，范数部分为纸面推导。

## 解释边界

[有限普查](checks/census.json) 对三个有名事件的 1,000 个前缀闭语言计数。CDES 有 560 个，顺序敏感动态规则有 502 个，两边各自独有 157 和 99 个。一般不可比性由反例证明，不由数目大小推出。对照表中的 34 个条目包括基线、变体和相邻框架，覆盖范围按定义列明。尚未逐篇穷尽 1996 年后所有工作，也没有对所有模型做 Lean 形式化。

复现命令见[项目首页](README.md)。讨论稿未投 arXiv，公开仓库关联 GitHub 账号。
