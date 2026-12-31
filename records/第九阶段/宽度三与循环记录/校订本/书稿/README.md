# 《分析事件结构》可编辑书稿

阅读请先打开上一级的 [先读我](../先读我.md)。这里是改字、换图、重算例题和生成新版本的地方。许可见 [LICENSE](LICENSE)。

## 一份课文，三种读法

- [正文](正文/) 按课分成 UTF-8 文本。`00.md` 是开场，`01.md` 到 `24.md` 是各课，第 90 至 94 号文件依次放结业、选读证明、词表与出处、研究补课、合书页。
- `catalog.py` 读取课文，安排页码、回读目标与解答。`review.py` 给出讲解后的再试建议。`art.py`、`timingart.py`、`cardsart.py`、`partart.py` 和 `poster.py` 画图。PDF 用矢量指令，浏览器显示内联 SVG。
- `typeset.py` 排课本，`workbook.py` 把相同的题目带到 A4 练习纸。`fonts.py` 只在本地生成固定字重的缓存。
- `reader.py` 生成单文件读本。`reader.tpl`、`reader.css`、`reader.js` 负责页面与导航。`activities.js` 和 `coder.js` 实现动手台，`checkpoint.py` 给出各课的自测和不同错选的提示。`research.js`、`seven.js`、`timed.js`、`exchange.js` 和 `part.js` 驱动三十六个补课实验，换码表和时差数据内嵌在生成的 HTML 中。
- [资料索引](资料索引.md) 标出结果的出处和使用条件。[复核记录](复核记录.md) 说明实际检查过哪些内容。

## 第一次改字

请先在一份副本上做。用文本编辑器打开 [第 1 课](正文/01.md)，找到「先别往下翻」，把它改成自己喜欢的一句提醒，保存文件。在本目录打开终端，使用 Python 3.10 或更新的版本。

```
python -B build.py --only html
```

重开上一级 `output/分析事件结构·互动读本.html`，在第 7 页找改动。这一步只用 Python 标准库。脚本按自身路径查找课文，重建会覆盖同名成品，请另存想保留的版本。

### 课文中几个约定

| 行首或标记 | 作用 |
| --- | --- |
| `# 01 三张卡，谁要等谁` | 第 1 课首页，编号用两位 |
| `## start 两次不同的经过` | 另起一页，start 是页的唯一名字 |
| `### 一行小标题` | 当前页内分段 |
| `@ photos` | 放入 art.py 里同名的图 |
| `= 2 × 2 = 4` | 单独排一行算式 |
| `[[start]]` | 指向同名页，自动转成页码 |
| `**词语**` | 强调一个词 |
| `%%` | 本课解答从下一行开始 |

普通段落一段一行。提示框、三道题、提示和三则解答请照第 1 课末尾的写法。每一页单独排，增加长段后要看是否挤出页面。改动页数后，同时更新页数断言和手写的说明。程序只会自动替换双中括号中的交叉引用。增删活动或自测时，注意保持课号、目标页和测试脚本一致。

## 排印和检验

若只阅读、做题、复算课堂例子或重建互动读本，可跳过字体和 PDF 依赖。其余操作建议在独立 Python 环境运行。

```
python -m pip install -r requirements.txt
python -B build.py
python -B verify_lessons.py
```

1. 第一次排印要有 `NotoSerifSC-VF.ttf` 和 `NotoSansSC-VF.ttf` 两个简体中文 TrueType 可变字体。默认从 Windows 的 `C:/Windows/Fonts` 读取。其他位置请将环境变量 `AES_FONTS` 设为放这两个文件的目录。书包中不分发系统字体文件。
2. 缓存默认写在上一级 `tmp/pdfs/fonts`。可将 `AES_CACHE` 指向另一处缓存。若换字体，请指定空的缓存目录。只在要重建 PDF 时才需要字体。只排印可用 `python -B build.py --only pdf`。
3. 正常重建会执行 `check_text.py` 的逐页核对，报告文字、链接和排版问题。不要用 `-O` 关闭断言。字形库、字体、运行环境和程序版本改变后，建议重看图表与换行。
4. 单独执行 `python -B verify_lessons.py` 只需标准库和随书数据。它还调用四组补课的核对脚本，分别为 verify_supplement.py、verify_timecase.py、verify_exchange.py、verify_part.py。它和 `extract_results.py` 的分工见资料索引。没有原工作区也可复算书中小例子。

## 进一步检查与打包

```
python -m pip install -r requirements-audit.txt
python -B inspect_book.py --render
python -B inspect_reader.py
python -B pack.py
```

- `inspect_book.py` 用 PyMuPDF 核对页面、书签和链接。加 `--render` 优先用 PATH 中的 Poppler 工具 `pdftoppm` 渲染，没有该工具时使用 PyMuPDF 生成缩略图。检查图写在上一级 `tmp/pdfs`。如在原目录替换了 PDF，建议改用新目录做渲染检查，以免读到上次的 PNG。
- `inspect_reader.py` 用 Playwright 在离线浏览器环境做操作测试。加 `--benches` 单测三十六个研究实验，测试程序在 `inspect_benches.py`、`inspect_timed.py`、`inspect_exchange.py` 和 `inspect_part.py`。默认尝试 Windows 的 Edge。可用 `AES_BROWSER` 指定兼容的浏览器程序，或先运行 `python -m playwright install chromium`。
- `pack.py` 将已有的三种成品、此目录的源码、数据与说明封装到上一级的 `output`。归档内的 `SHA256SUMS.txt` 列出解压后的相对文件名和指纹。改稿后请先重新生成、复核，再打包。只核对包内文件可运行 `python -B pack.py --check`。

### 从一次接收到整套交付

第 245–276 页的原稿在[把设计交给别人](正文/93c-把设计交给别人.md)。改图时请同时核对 cardsart.py 里的无障碍说明和图中的数字。练习纸第 35 至 38 页由 exchange_sheets.py 生成。新增九个交互实验可单独运行下列两行检查。

~~~powershell
python -B verify_exchange.py
python -B inspect_exchange.py
~~~

第二行需要已经生成读本，且装有 Playwright 和兼容浏览器。第一行只使用标准库与本目录模块。随书的交付数据包含摘录所用五份数据文件的散列值。保留研究工作区相对路径时可加 --compare，与研究档案对照。

### 从行为读回接法

第 277 至 319 页的原稿见[从行为读回接法](正文/93d-从行为读回接法.md)。partart.py 负责十六幅矢量图，part_sheets.py 生成第 39 至 42 页练习纸，part.js 在本地计算读数、分组、订单和取整。下面第一行独立检查数字，第二行通过浏览器实际操作十二个实验。

~~~powershell
python -B verify_part.py
python -B inspect_part.py
~~~

保留第九阶段研究目录时，第一行可加 --compare 逐项对照存档。随书的[分组与备卡](分组与备卡.json)只存四件的单价和九份五路报价库。互动读本中的五路教学构造另由蓝、绿两册现场推导，允许与研究目录中的样例换名。浏览器核对这份构造对所有订单的答复，Python 另按每张卡能覆盖哪些订单回查九份报价库。
