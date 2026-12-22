# IEEE 双栏研究稿

[一次下载 PDF、LaTeX 源码、许可与 SHA-256 清单](event-structures-ieee.zip) · [原阅读版与研究目录](../../README.zh-CN.md)

| 序号 | 研究主题 | 正文页数 | 双栏 PDF | 独立源码 |
|---|---|---:|---|---|
| 总览 | 守护事件模型的表达力、时间、概率与共享指标 | 5 | [PDF](main.pdf) | [TeX](main.tex) |
| I | 最低存储、冲突图与分数色数 | 2 | [PDF](memory.pdf) | [TeX](memory.tex) |
| II | 何时被迫记住事件先后 | 6 | [PDF](records.pdf) | [TeX](records.tex) |
| III | 单起点与多起点的渐近成本 | 7 | [PDF](spectrum.pdf) | [TeX](spectrum.tex) |
| IV | 用素事件结构测试资源谱 | 7 | [PDF](contexts.pdf) | [TeX](contexts.tex) |
| V | 起点保留与两类独立测试的极限 | 10 | [PDF](surplus.pdf) | [TeX](surplus.tex) |
| VI | 读权限的代价、覆盖与并发控制器 | 10 | [PDF](wires.pdf) | [TeX](wires.tex) |
| VII | 最低存储倍率首次能在多大规模实现 | 9 | [PDF](attainment.pdf) | [TeX](attainment.tex) |

每篇另附一页 [MITNC-1.0 许可全文](../../LICENSE)。本系列使用 `IEEEtran` 的 `conference,letterpaper` 选项，保留研究稿正文、证明与文献，在双栏宽度下重排公式、表格和图示。每篇单独编号，文内节号用罗马数字。作者为 **Y.jinyu**，单位为 **LZU Async lab**。未指定会议或页限，尚未经过特定会议的投稿合规检查。

## 单独编译

解压下载包，在装有完整 TeX Live 的环境中进入解压目录。保留同目录下的 `LICENSE`。图与文献均内嵌在各自源文件中。例如编译第六篇时运行

```sh
pdflatex -halt-on-error wires.tex
pdflatex -halt-on-error wires.tex
```

## 在仓库中更新或复核

修改上一级的阅读版源码。双栏版由 [build.py](build.py)、[format.tex.in](format.tex.in) 和 [columns.py](columns.py) 生成。在本目录下运行

```sh
python -B build.py wires --preview
python -B build.py --write
python -B build.py
```

第一条在 `preview/` 生成指定文章的校样。第二条编译全部文章两次，写入 PDF、独立 TeX 和压缩包。最后一条在临时目录独立重建，核对源码、PDF 字节与压缩包内容，不改跟踪文件。不同版本的引擎或字体可能使 PDF 字节不同。可选的 `python -B inspect_pdf.py` 还需要 PyMuPDF，用于检查页数、纸型、标题、嵌入字体、栏间越界和末页许可文字。本版使用 TeX Live 2025 和 IEEEtran 1.8b。

## English

[Download all manuscripts and self-contained sources](event-structures-ieee.zip). Each paper is a research draft using the IEEEtran conference class on US Letter. The page counts above exclude the final license page. The byline is **Y.jinyu** of **LZU Async lab**. Run pdfLaTeX twice on any included TeX file with the supplied license alongside it. No IEEE acceptance, endorsement, venue-specific page limit or double-blind compliance is claimed.
