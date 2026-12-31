# 循环控制器的存储、观察与并发记录

[English overview](#english-overview) · [阶段结论](第九阶段/事件结构谱分类/合成算术上同调/阶段结论.md) · [证明与实验索引](第九阶段/事件结构谱分类/合成算术上同调/README.md) · [复核总表](第九阶段/事件结构谱分类/合成算术上同调/总复核.md) · [许可 MITNC-1.0](../LICENSE)

**[存储最优、最大符合关系相同，记录宽度仍能相差多少？](optimal.md)**　同一个九切面合同，两族实现都只用 $8^q$ 个码，记录宽度分别为 1 与 $2^q$。[Lean 主例](ControllerOptimal.lean) · [五事件小表](evidence/nine.json)

**[设计实验　验证时每个切面可以只留一条历史吗？](design.md)**　[运行检查器](audit.py) · [证书宽度定理](ControllerAudit.lean) · [31,512 次单处替换](evidence/faults.json) · [第 17 步反例](evidence/horizon.json)。这组新增结果单独用 `python -B controllers/verify_design.py` 重放。

## 先看设计问题

一个控制器要报告三个登记许可和一个共同发布许可。八份归还有各自的名字，环境保证输入合法且不会重复归还。每次只能根据旧码和当前动作名更新，没有免费读取物理切面的通道。切面记录哪些登记已经发生、哪些归还仍未完成。用 $M$ 计从复位可达的内部码总数，用 $W$ 计到达**同一具名切面**的所有前缀最多会留下多少种不同内部码。

|合同与预算|可用结论|选型含义|
|---|---|---|
|[一份循环](第九阶段/事件结构谱分类/合成算术上同调/循环接口/README.md)|允许保留历史的最小 $M$ 为 50，强制 $W=1$ 为 52。两者都需 6 位。|若只比固定位宽，可以先评估 52 码方案。|
|[三份循环联合编码](第九阶段/事件结构谱分类/合成算术上同调/全表与共同归还/README.md)|$W=1$ 时 140,608 码，$W\le 2$ 时 134,056 码，$W\le 3$ 时[最少 130,832 码](../records/第九阶段/宽度三与循环记录/最后一面.md)。|17 位可用 131,072 码。所需最小 $W$ 恰为 3。在 $W\le3$ 下，若[跨模块交换必须同码](../records/第九阶段/宽度三与循环记录/跨模块的先后.md)，最低需要 135,200 码。|
|[三份的最低总码数](第九阶段/事件结构谱分类/合成算术上同调/回程与记忆/README.md)|125,000 码时，$W$ 最小为 8。|最少码与限制历史分裂是两个目标。|
|[额外报告归还身份](第九阶段/事件结构谱分类/合成算术上同调/循环接口/观察公式.md)|增加一个指定归还的待还位后，同一新合同下两种最低价相同。|比较前固定输出。要求报告与免费提供传感器有不同的成本。|
|[单归还 WaitMerge](第九阶段/WaitMerge无模板推导/读线与写入.md)|在固定读集、所有动作许可、单步单翻转的模型中，最少读位关联为 $3n+3+[E=I]$。|等号给出独立写入位置与 Muller 一致性更新。外部确认、延时和门电路需要另查。|
|[同谱复位选型](第九阶段/事件结构谱分类/合成算术上同调/整数周期与乘积/复位选型.md)|两种 378 点接口在二重要求时为 128、129 码，三重时为 193、192 码。|按实际层数与入口要求算整数价格。这里的重数指不同层的服务次数。|

[从合成算术上同调借鉴了什么](第九阶段/事件结构谱分类/合成算术上同调/合成算术上同调研读.md) 解释类比的边界。[整数周期定理](第九阶段/事件结构谱分类/合成算术上同调/整数周期与乘积/最小周期.md) 使用明确给出的整数复形。没有把一般 GES 或电路资源问题归约到预印本中的算术比较定理。

## 从仓库根目录重放

~~~text
python -B controllers/replay.py --only cycle
python -B controllers/replay.py
python -B controllers/replay.py --full
~~~

- 快速检查核对 [文件摘要](SHA256SUMS)、原始 32 份结果摘要、快速用例和冻结结果的一致性。完整检查另外运行扩展计算、重新编译对应的 Lean 4 模块并核对所列声明依赖。可用 `--list` 列出组名，用 `--only` 选择一组。需要完整检出，包含 `.xz` 证明文件。
- 建议使用 Python 3.11 以上版本。完整回放用 Lean 4.34.1，将环境变量 `LEAN` 设为可执行文件的绝对路径或将其放进 PATH。NumPy 可加速三份两码的枚举。这里复核已有证明，无需运行搜索阶段的 SAT 求解器。长路径环境建议用短路径检出。
- [原工作区复核输出](第九阶段/事件结构谱分类/合成算术上同调/联合复核输出.md) 记录 32 组，其中 31 组位于主研究目录，另有 [自适应许可](第九阶段/事件结构谱分类/许可与并发/自适应/README.md)。包括重复依赖在内，共 112 次 Lean 文件编译和 839 次声明检查。一般证明、有限枚举、LRAT 核验与 Lean 声明的区别见各组说明。背景材料的全部文件并不都在这 32 组的证明范围内。
- 公开版保留 32 份原始 `verified.json`。31 组直接调用各自的验证器，循环接口由 [单独脚本](cycle_snapshot.py) 核对原记录中的 20 份公开输入与两份导出表。另 15 个本地编译器和解释器模块只保留来源摘要。原始 `verify.py` 中依赖这些模块的调用只适用于完整本地工作区。

### 公开复核能检查什么

[输入 GES](第九阶段/事件结构谱分类/合成算术上同调/循环接口/triangle.ges.json) 是一个有限、恒真守护、无赋值、无重启的合成例。公开脚本从 16 个发生和 36 条单源原因束重新生成下闭集，比较 [就绪及转移表](evidence/triangle.readiness.json) 的 281 个配置、4,496 个就绪判断和 1,071 条转移，并核对 [R-GES 导出](evidence/triangle.rges.json) 的事件双射、动作、守护、更新和原因边。公开脚本还会刻意删掉许可和损坏标签，要求这两种改动均被拒绝。

编译器记录为 `MATCHED_ONE_ROUND` 与 `CANDIDATE`。公开回放核对导出内容，无法重新运行未发布的编译器或确认其编译过程。第一次和第二次发布之间有 272 个切面。重复循环的结论另依赖稳定重复模型及其从复位开始的可达性检查。没有据此证明独立 RTL、握手活性或物理时序。

## English overview

[Optimal separation](optimal.md#english-summary) · [Design audit](design.md#summary) · [Direct certificate theorem](ControllerAudit.lean) · Run `python -B controllers/verify_design.py` to check the new results separately.

The unit of cost is a reachable controller code. With legal named inputs, no free cut sensor, and only registration and publication permissions as outputs, one cyclic example admits 50 codes with history and needs 52 with one code per cut. For three copies under 17 bits the minimum number of codes permitted at the same cut is exactly three. Under that width cap the [exact minimum](../records/第九阶段/宽度三与循环记录/README.md) is 130,832 reachable codes. Requiring all interleavings of fixed local histories to have the same code raises it to 135,200.

Run `python -B controllers/replay.py` for a quick check or add `--full` for the extended checks and Lean 4.34.1. The public cycle check reconstructs a finite observation and compares it to two exports. The 15 local compiler and interpreter source hashes are provenance only. The remaining 31 suites use their original verifiers. The experiments establish specific behavioral and coding claims, with separate assumptions for the single-return read-set theorem, finite implementation evidence, and reset-sensitive costs.
