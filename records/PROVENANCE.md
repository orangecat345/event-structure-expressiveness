# 公开副本的来源与改动

本目录从研究归档导出。原始归档的 SHA-256 为
`93956db1a1341c3f006b7bf4bbe057620961b2e57e97ce78b4e8e32712fc5cb0`。
这里列出公开前的全部内容差异，方便按原始摘要核查来源。

- 在可选的实验室脚本中，`vm.py` 从本地环境变量 `BD_EDA_ROOT` 读取远端目录，`trial.sh` 从远端环境变量 `BD_EDA_STD_VERILOG` 读取标准单元模型路径。主机仍由 `BD_EDA_HOST` 指定。离线复算不需要这些变量。
- 八份 `checks.json` 只更新了 `sources` 下的文件摘要，五份 `verify.py` 只更新了上游摘要常量。其余字段、验证逻辑、Lean 源码和所有实验观测均与原归档相同。历史采集记录中的输入摘要仍指实际采集时所用的文件。
- [归档清单](SHA256SUMS.txt)按上述改动重新计算。[两个下载包的清单](downloads/SHA256SUMS)单独列出。教材、练习纸、互动读本与全套教材压缩包均保持原始字节。

公开版保留离线复核所需的记录。重新采集专有工具的波形还需要实验室原档、授权软件及工艺库，这些材料不随仓库发布。复算范围见[说明](第九阶段/宽度三与循环记录/复算包/README.md)。

## 文件摘要对照

路径相对于 [宽度三与循环记录](第九阶段/宽度三与循环记录/README.md)。表内为 SHA-256。

| 文件 | 原始归档 | 公开副本 |
| --- | --- | --- |
| [时差观察/一皮秒/vm.py](第九阶段/宽度三与循环记录/时差观察/一皮秒/vm.py) | `7d4f702752585405624c1dc5c6478c5a221fbc0dfe505216c03f8f2889ff75e3` | `d1c5272b6900f56a22fe6c4e7b53841fd860b370d85b4eac69afc3684f015611` |
| [时差观察/一皮秒/trial.sh](第九阶段/宽度三与循环记录/时差观察/一皮秒/trial.sh) | `239b428f41d73a44f6b0ca937e06c6a2bd8b3b4b2131048602aae555e54dadd8` | `490b2dda504b75270d4f8380d833e6dc3ebfa4a4cadb89d70b3201db0354a119` |
| [时差观察/一皮秒/evidence/checks.json](第九阶段/宽度三与循环记录/时差观察/一皮秒/evidence/checks.json) | `e0bed12155cc02750442fb4cb8da94f4b846da547a692405be375669ae2af7bb` | `7cd0c9b353debe22669669887c877f47da5b56c8d986168aa68bc4ce90775d4c` |
| [时差观察/一皮秒/准入/verify.py](第九阶段/宽度三与循环记录/时差观察/一皮秒/准入/verify.py) | `b0248f8e363020febb79a9368115bd72172855c3664d028fdff45659cc64cc66` | `947b6d3d2e78d6d9cc6fc1edf8aa8f247436db3ff8ff321e9f43093c8c5193b9` |
| [时差观察/一皮秒/准入/evidence/checks.json](第九阶段/宽度三与循环记录/时差观察/一皮秒/准入/evidence/checks.json) | `e8375ba0cb4c7ce8e22981972cd50244f458bb53259d05a34a714fc9a055302e` | `adf51f9ac2e7fa3f2a50e26d4fcf2cc3eddec632fdad258ffa05b3cc39a5bf72` |
| [分开判断/verify.py](第九阶段/宽度三与循环记录/分开判断/verify.py) | `afb767aa504c4f4e1addf9ed5c9742cd178c92333c7d77f21d49d48f32cdc8bb` | `748032d52280dd3d3afe8d04708aaaac3ae3a21e8805a68599e016e580ceea49` |
| [分开判断/checks.json](第九阶段/宽度三与循环记录/分开判断/checks.json) | `adc722a4813b1c3fb40a538036a0324dc71694707fa712d4511559764d9ff0f7` | `fe4ecc45bea9019559dfeb966cd3731126eb1e3c26bea4ea82fd5134a0c83da9` |
| [备选方案/verify.py](第九阶段/宽度三与循环记录/备选方案/verify.py) | `9f47893281d9b8e4fcb468f3b8fc3306ea5979c6e7bd0f1c66d33a46a82fc36b` | `3b292c53decab8aa2f8f343373ca01d2c01a93f150b594f79dccbc3e297e2a59` |
| [备选方案/evidence/checks.json](第九阶段/宽度三与循环记录/备选方案/evidence/checks.json) | `bd1679677d2383275e36512558d41992cc1b39acff0f121d041fbb5a6503a95b` | `aa6ecf5284d5489c256cc501fbc37869593fecb6cd64ef6c8e737e3202a03f25` |
| [备选方案/五路/verify.py](第九阶段/宽度三与循环记录/备选方案/五路/verify.py) | `f45347c9bfed62df51fb0bbadff8e2efef8b97536ca171e043f3293cb243a020` | `4611c5cb662f8f4c4b3dc357bd44480eb5e01d1caf9b20f69565158e5c12fddb` |
| [备选方案/五路/evidence/checks.json](第九阶段/宽度三与循环记录/备选方案/五路/evidence/checks.json) | `d2a89e49ef08147323c78ffce10c9edd38499e3aedec62bc55ad6a963d902a14` | `0cb2eaf85c44d3eb874386a2cb607315313b04f1a073dc15baa3763f55c22e9a` |
| [备选方案/七十六/verify.py](第九阶段/宽度三与循环记录/备选方案/七十六/verify.py) | `4264f8c6553a7f260d71fdadd9d22fbbb94a81e15d420ae70168c89b5c0fec32` | `c6f224c4d841c68b323a59a96184ba66d954defab085565ad57b31bc23cc0a44` |
| [备选方案/七十六/evidence/checks.json](第九阶段/宽度三与循环记录/备选方案/七十六/evidence/checks.json) | `843f3c1ace5d60f8ac0643fe8e1e25a995c765bb7e3355ef603b0cafc806edae` | `e87e9cf4edb3a8df0012707304d17ea7841cae8f7de2248f792d6bdf2d67f617` |
| [备选方案/三色/evidence/checks.json](第九阶段/宽度三与循环记录/备选方案/三色/evidence/checks.json) | `bc5bd7f887093bca4f90230bad468d32bc8a81a076f920ee8b5a553caca299d0` | `20c240ae6492694801cca0987c23ca929e702f0d12a1cc63c706ee3699437710` |
| [备选方案/十二格/evidence/checks.json](第九阶段/宽度三与循环记录/备选方案/十二格/evidence/checks.json) | `3740a46a0e8f2653a3668184d6e07593b34aeaa54a57a8b6d843141381442943` | `dfe70b9974b082a448918b45cec14329cd4b060e1db44bd66692a43f607784eb` |
