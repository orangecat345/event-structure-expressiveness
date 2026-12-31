# 分析事件结构 · 研究校订本与复算资料

Y.jinyu · LZU Async lab　[MITNC-1.0](LICENSE)　[研究地图](第九阶段/宽度三与循环记录/研究地图.md)　[English guide](#english-guide)

两张纸条分别写着「验券」和「备杯」。两件事都做完才能发水。如果先做完的人能得一颗星，服务员还得记住什么？从这个问题开始，书里一步步讨论怎样读并发图、怎样数必须保留的状态，再用真实的异步电路检查这些判断。

## 读书和做题

| 想做什么 | 入口 |
| --- | --- |
| 先试一堂课 | [三张纸片](第九阶段/宽度三与循环记录/校订本/先读我.md) |
| 连续阅读 | [《分析事件结构》研究校订本 PDF，320 页](第九阶段/宽度三与循环记录/校订本/output/pdf/分析事件结构.pdf) |
| 动手推演 | [下载教材全套 ZIP](https://github.com/orangecat345/event-structure-expressiveness/raw/refs/heads/main/records/downloads/analysis-of-event-structures.zip)，解压后用浏览器打开 `output/分析事件结构·互动读本.html` |
| 打印习题 | [随书练习纸 PDF，42 页](第九阶段/宽度三与循环记录/校订本/output/pdf/随书练习纸.pdf) |
| 追查一道题的推导 | [资料索引](第九阶段/宽度三与循环记录/校订本/书稿/资料索引.md) · [研究正文](第九阶段/宽度三与循环记录/README.md) |
| 复算全部 18 组研究 | [下载研究复算 ZIP](https://github.com/orangecat345/event-structure-expressiveness/raw/refs/heads/main/records/downloads/research-replay.zip) · [分组说明](第九阶段/宽度三与循环记录/复算包/README.md) · [校验值](downloads/SHA256SUMS) |

两个压缩包均可独立使用。研究包已包含书本和课堂材料。另一个[两路 WaitMerge 实验](../waitmerge2/README.md)带独立的 RTL 生成与检查程序，使用时请保留仓库中的 `waitmerge2` 目录。

## 哪些区别值得花存储

| 问题 | 在相应模型中能断定什么 |
| --- | --- |
| [五份系统能否共用少于 243 个码？](第九阶段/宽度三与循环记录/单起点/五份恰好243码.md) | 单起点、指定交换严格汇合的五份 $X,Y$ 任意混合，允许联合编码，恰需 243 个可达码。 |
| [份数增长后，平均代价会到哪里？](第九阶段/宽度三与循环记录/恢复边界/README.md) | 四事件系统满足 $2.56309246 < \rho_X \le 3$。更窄的区间只界定文中两条信息不等式的能力。 |
| [要记住不同模块的交错顺序吗？](第九阶段/宽度三与循环记录/跨模块的先后.md) | 限定三份循环协议、合法具名输入、仅报告登记与发布许可。同切面至多三码时，[精确最小值](第九阶段/宽度三与循环记录/最后一面.md)是 130,832。要求各份日志相同就必须同码，最低代价升至 135,200，超过 17 位。 |
| [能从六次到达反推出接线吗？](第九阶段/宽度三与循环记录/合流计数/逐位/三路上限/README.md) | 在每位只读自身和输入名、至多三名写者、同集合严格同码的留灯模型中，最低 25 码迫使分成两组三路。若一路须独立保存[四值数据](第九阶段/宽度三与循环记录/合流计数/逐位/三路上限/带数据/README.md)，将它单列可把 85 个状态降至 75 个。 |
| [五路方案库要存几套？](第九阶段/宽度三与循环记录/备选方案/三色/README.md) | 每路四选二，必须预存完整方案。一般情形仍在 78 至 85 套之间。若至少一对位置的投影占用[不超过十二格](第九阶段/宽度三与循环记录/备选方案/十二格/README.md)，恰需 85 套，忽略换路和独立改名后有 21 类最优库。 |
| [输入被记住，下游一定收到吗？](第九阶段/宽度三与循环记录/时差观察/一皮秒/准入/11_trigger.md) | 沿同一条门级记录分别核对写入标志、脉冲传播和接收，下游接收还依赖时序条件。 |

这些结论分别计量可达码、配套方案数或实测时间。比较电路时请同时看接口条件、面积边界和时序假设。

## 复算

在仓库根目录使用 Python 3.11 或更高版本。下面三条命令分别核对文件与链接、快速复算 18 组研究、检查独立的 WaitMerge 实验。

~~~sh
python -B records/复算.py --hashes
python -B records/复算.py
python -B waitmerge2/verify.py
~~~

只下载研究包时，进入解压目录，把前两条命令中的 `records/` 去掉。加 `--only join cells three payload` 可只查合流问题。标准复算 `python -B records/复算.py --full` 还需 Lean 4.34.1、支持 C++17 的 g++ 和 Icarus Verilog。完整穷举和原始门级波形采集的范围见[复算说明](第九阶段/宽度三与循环记录/复算包/README.md)。

[公开副本说明](PROVENANCE.md)记录实验室路径的处理及新旧摘要。`SHA256SUMS.txt` 对应研究包内的文件。仓库导航、两个下载包及这个说明另行存放。

## English guide

The revised Chinese textbook starts with three paper cards and ends with a circuit trace. The [book bundle](https://github.com/orangecat345/event-structure-expressiveness/raw/refs/heads/main/records/downloads/analysis-of-event-structures.zip) includes an offline interactive edition, a 320-page PDF, worksheets and classroom checks. The [research bundle](https://github.com/orangecat345/event-structure-expressiveness/raw/refs/heads/main/records/downloads/research-replay.zip) also includes proofs, evidence, and 18 replay suites. Run the commands above from the repository root. The [two-input WaitMerge example](../waitmerge2/复现.md) is a separate directory. It starts from an exported guarded event structure, regenerates 280 RTL candidates and checks measured readouts against a finite model. The archived timing results require the stated laboratory assumptions.
