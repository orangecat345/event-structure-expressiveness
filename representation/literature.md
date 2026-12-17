# 表示、最小化与可实现性文献核查

[本轮定理和证明](README.md) · [前稿的模型对照](../SURVEY.md)

本轮从四个问题反查原文。什么语义能恢复什么结构？最小对象在哪种等价下唯一？实现如何利用外部信息？组合代价如何随副本增长？这是针对主张的检索，尚未完成系统综述或优先权检索。

## 事件结构本身已经做到哪里

| 原文定位 | 对本题的限制或启发 |
|---|---|
| [van Glabbeek 与 Plotkin，Configuration Structures, Event Structures and Petri Nets](https://www.pure.ed.ac.uk/ws/portalfiles/portal/17909815/Van_Glabbeek_Plotkin_2009_Configuration_Structures_Event_Structures_and_Petri_Nets.pdf) | 论文在不同等价和闭包条件下建立配置、事件结构与网的对应。仅由配置族恢复某种事件结构已有先例。必须写清保留的是配置、转移、步骤还是因果历史。 |
| [Pinna，Representing Dependencies in Event Structures，定理 4.12](https://lmcs.episciences.org/6470/pdf) | 对 simple、complete 且所有事件出现在状态并集中的事件自动机给出 CDES 构造。允许行用空依赖，拒绝行用自身依赖。前稿的表构造有这个直接先例。未出现事件要单独处理。 |
| [Arbach 等，Dynamic Causality in Event Structures，图 9](https://arxiv.org/pdf/1801.02857) | 添加与删除原因的先后次序已经被用来区分同集合历史。前稿计算这种区别需要多少记忆，不能主张首次发现次序效应。 |
| [Baldan 与 Raffaetà，Minimisation of Event Structures，摘要及图 6](https://arxiv.org/pdf/1907.07042) | 对给定结构，在论文的一般偏序事件结构框架及素事件结构中存在唯一最小折叠商，参照遗传历史保持互模拟。限制在非对称事件结构内会失去唯一性。该结果约束的是折叠，未替我们最小化寄存器。 |
| [Chalopin 与 Chepoi，A Counterexample to Thiagarajan's Conjecture](https://arxiv.org/abs/1605.08288) | 即使规则事件结构具有有限种未来，也会遇到有限安全网表示障碍。这里的“未来”按带偏序的剩余结构同构计，和本稿固定身份的后缀语言不同。 |
| [Chepoi，Nice Labeling Problem for Event Structures](https://arxiv.org/pdf/1107.1207) | 事件结构上的着色已有深入研究。该文给正交图的事件顶点分配标签。本稿给可达配置分配控制码，两类图的顶点和邻接定义都不同。 |

## 真正接近寄存器问题的研究

1. [不完全指定有限状态机的状态压缩，DAC 1996，第 2 页](https://www.cs.york.ac.uk/rts/docs/SIGDA-Compendium-1994-2004/papers/1996/dac96/pdffiles/30_3.pdf)把相容集及其后继闭覆盖用于约简。[MeMin](https://embedded.cs.uni-saarland.de/MeMin.php)已有 SAT 精确最小化。新鲜性由环境提供时，已经发生的事件不会再被查询，恰好产生未指定输入。允许重叠这一想法已有先例。
2. [Cai 与 Wonham，Supervisor Localization，第 4 页](https://www.caikai.org/publication/CaiWonham_10TAC.pdf)明确区分可重叠的控制覆盖和分割。这里把每个事件的守护观察与更新观察分开。若二者相同，直接把事件和视图合成输入，就能借用不完全指定机器的框架。若二者不同，直接把两个视图拼给同一机器会额外泄露信息。
3. [零误差边信息编码](https://scl.ece.ucsb.edu/sites/default/files/publications/d03_3_0.pdf)已把译码混淆与色数相连。[Graph Powers，第 4.2 节，观察 4.2.1 和式 (4.5)](https://math.nyu.edu/~eyal/papers/phd.pdf)更接近，既有独立编码任务的冲突图 OR 积，又有 OR 幂色数的分数极限。不能把这两条图论事实作为新发现。
4. [Zuiddam，The Asymptotic Spectrum of Graphs](https://arxiv.org/pdf/1807.00169)用不交并、强积和相应预序。对我们的图先取补，分数色数变成分数团覆盖数。图谱点给出了一个可检验的渐近量。尚未建立整个事件结构类别上的谱对偶。
5. [Workcraft 的 CSC 冲突消解示例](https://workcraft.org/tutorial/method/csc_resolution/start)展示异步电路状态编码冲突和内部信号插入。[STG 展开上的 SAT 检测](https://eprints.ncl.ac.uk/160736)提供对照。本文暂时没有处理新信号的插入顺序、输出持久性和无冒险实现。

## 事件结构已有的用途，及我们的量化边界

[Unfolding-based Partial Order Reduction，第 4 页](https://subodhvsharma.github.io/publication/concur15/concur15.pdf)直接使用素事件结构保存并发探索结果。[Symbolic Partial-Order Execution](https://www.diffblue.com/wp-content/uploads/2024/04/Symbolic-Partial-Order-Execution-for-Testing-Multi-Threaded-Programs.pdf)有基于 KLEE 的原型和实验。两者说明偏序方法已进入验证工具。STG 工具属于相邻的网综合实践，三者不能合并计作事件结构在芯片产业的采用率。

[Katoen 等的实时束事件结构，第 4 节](https://ris.utwente.nl/ws/files/168408833/Katoen1996on.pdf)分别考虑绝对时间和相对延迟。[Varacca、Völzer 与 Winskel](https://www.cl.cam.ac.uk/~gw104/VVW-TCS05.pdf)研究配置域赋值与概率事件结构的对应，并区分独立性、质量损失等条件。相同可达支撑可以承载不同的计时和概率规律。本稿布尔守护的色数不能判定这些规律是否可表达。

## 哪条主张值得继续查重

最接近的组合先例是索引编码。下一轮应针对只有一次发生、共同新鲜查询、按事件选定投影、在线确定更新这四个限制，寻找任意图嵌入和受限更新的分离结果。若已有等价定理，保留从 CDES 语义到该定理的归约、可执行反例和电路假设。更强的研究目标是把编码与偏序保持同时纳入同一实现判据。
