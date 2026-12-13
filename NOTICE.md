# 来源、许可与发布范围

## 原创材料的授权

项目初稿由 [Phat-137](https://github.com/Phat-137) 提供。各任务署名见[贡献人员](https://phat-137.github.io/spherical-configuration-ecology-I/#people)。

权利人将其有权授权的本项目原创材料按 **[知识共享署名—非商业性使用 4.0 国际许可协议（CC BY-NC 4.0）](https://creativecommons.org/licenses/by-nc/4.0/deed.zh-hans)** 提供。范围包括论文、随文计算附件、Lean 源码、脚本、任务卡和项目文档中的原创部分。根目录的 [LICENSE](LICENSE) 收录[官方英文全文](https://creativecommons.org/licenses/by-nc/4.0/legalcode.txt)。第三方材料适用各自的条款。后续贡献的署名与第三方材料说明见[贡献指南](CONTRIBUTING.md)。

按照[协议第 2、3 条](https://creativecommons.org/licenses/by-nc/4.0/legalcode.en)，在非商业目的下可以复制、分享和改编获许可的材料。分享时应以合理方式保留原有的署名、版权、许可和免责声明，附上许可文本或链接，在合理可行时保留所提供的原作链接，注明自己的修改并保留原有修改说明。引用本工程可注明项目名称《七点与八点球面能量的 Lean 形式化》、所用文件和版本，按原文件或贡献者提供的信息署名。许可不限制依法无需取得许可的使用。

[Creative Commons 关于软件的说明](https://creativecommons.org/faq/#can-i-apply-a-creative-commons-license-to-software)建议软件使用专门的软件许可，原因包括源代码分发、专利及兼容性问题。本项目按权利人的选择，对上述原创 Lean 代码和脚本同样采用 CC BY-NC 4.0，未另授软件许可。向其他工程移植代码时请先核对用途与许可兼容性。

## 本地已有材料

|材料|来源和现状|发布处理|
|---|---|---|
|[论文重构稿](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md)|项目提供的数学原稿。文献和外部定理的出处见原稿参考文献。|原创部分适用 CC BY-NC 4.0。引用文献不代表获得原文的再分发许可。|
|[随文证明附件](论文全文/cert/)|原稿附带的程序、证明、证书及重放记录。另有下列明确标注来源的七份数据。|原创部分适用 CC BY-NC 4.0。按文件保留第三方署名、许可文本和摘要，核对外部程序产生的日志、摘录和导出文件。|
|[Lean 工程](formal/)及仓库管理材料|本项目的题面、转换证明、证明样例、验收程序、任务卡、登记数据和发布工具。|原创部分适用 CC BY-NC 4.0。保留贡献记录与署名。|
|[Lean 与 mathlib 依赖](formal/lake-manifest.json)、[计算库依赖](论文全文/cert/requirements.txt)|这些文件指定构建或复算要取用的依赖。|保留版本约束。不要把外部依赖源码、构建缓存或工具链随仓库打包。若另行分发依赖，逐一核对其许可。|

## 已随附的七点逆平方势证书

[七份 JSON 文件](论文全文/cert/seven/riesz/)来自 Alejandro Zarco 的 [thomson-n7-log 固定提交](https://github.com/alejandrozarco/thomson-n7-log/tree/72a738bc55c4463a19929fd491a1b5485153ded5/riesz2)，用于本稿第 9.1 节。上游许可中的版权声明为

> Copyright 2026 the repository owner (alejandrozarco)

- 本地将上游 `riesz2` 下的证书集中存放。七份 JSON 的 Git 文件对象摘要均与所列提交一致。逐文件 SHA-256 见[摘要表](论文全文/cert/seven/riesz/SHA256SUMS)。[本地说明](论文全文/cert/seven/riesz/README.md)中沿用较早的章节编号，阅读时以重构稿为准。
- [随附 Apache License 2.0](论文全文/cert/seven/riesz/LICENSE) 与[上游许可文件](https://github.com/alejandrozarco/thomson-n7-log/blob/72a738bc55c4463a19929fd491a1b5485153ded5/LICENSE) 字节一致。保留该文件及数据来源。后续若改动相关文件，注明变更，并按其[第 4 节](https://www.apache.org/licenses/LICENSE-2.0#redistribution)核对再分发条件。
- [上游说明](https://github.com/alejandrozarco/thomson-n7-log/blob/72a738bc55c4463a19929fd491a1b5485153ded5/README.md)明确列出其许可不涵盖的第三方材料，其中包括 Tran 的上游代码。这七份数据涉及逆平方势。该许可只随相应数据提供，不适用于七点库仑势项目或本项目全部材料。

## 仅作外部接入的两个证明工程

按固定提交检查仓库文件树和 README，未在下列两份文件树中找到名称含 LICENSE、COPYING 或 NOTICE 的文件，也未在其 README 中找到面向全库的明确授权。此处只记录本次核对的范围，不据此判断其他渠道是否存在单独许可。

1. [huwngtran/thomson-n7-lean](https://github.com/huwngtran/thomson-n7-lean/tree/25f2fa53119273458cfbb3c4230904bffdd61e53)，七点库仑势。
2. [lukasliehr/Energy-Minimization-8-Points](https://github.com/lukasliehr/Energy-Minimization-8-Points/tree/51c415bc78d4c3b164e4296d458a9d0e98c3f74d)，八点对数势与幂律势。

本仓库只提供本地编写的条件转换、接入模板、引用和按摘要检查原声明的程序。[接入说明](EXTERNAL.md)列出复核步骤。不要提交这两个工程的证明源码、临时提取的声明、证书、完整内核导出或构建产物。需要核对时，由维护者在独立工作目录读取指定版本。若将来希望纳入相关文件或移植改写的证明，应先确认授权、署名及变更说明，再审定纳入范围。技术上的编译通过不替代此项核对。

## 发布时的复核

1. 在发布包中保留 LICENSE、本说明、源文件中的署名和第三方许可。核对原作者及后续贡献者提供的署名方式。
2. 按[维护手册](MAINTAINERS.md)核对贡献署名及第三方材料的许可。对来自其他工程的文件，记录出处、提交号、许可、改动和批准记录。
3. 对实际发布快照检查目录和历史，剔除未确认的第三方副本、临时下载、缓存及含个人环境信息的日志。保留允许分发的原始通知和数据摘要。若剔除材料影响复算或导航，先修订清单并重验。
