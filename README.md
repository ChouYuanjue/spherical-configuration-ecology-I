# 七点与八点球面能量的 Lean 形式化

[论文全文](https://github.com/Phat-137/spherical-configuration-ecology-I/blob/main/论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md) · [构型全分类](https://phat-137.github.io/spherical-configuration-ecology-I/atlas.html) · [众包进度](https://phat-137.github.io/spherical-configuration-ecology-I/) · [参与证明](CONTRIBUTING.md)

[论文](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L57)研究单位二球面上，哪些构型能使某个非恒定完全单调的平方弦长势达到全局最小。以下是拟验证的数学结论。Lean 全文证明仍在进行。

- [定理 1.1](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L63) 给出七点六种、八点五种完整点群及轨道类型的实现与维数。证明依赖见 [M901](formal/任务卡/M901.md)。
- [定理 1.2](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L79) 确定三种指定镜面下必然出现的垂直镜面及固定点关系。第 10 章的三个结果由 [M902](formal/任务卡/M902.md) 汇合。
- [定理 1.3](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L87) 完成七点分类和八点非平凡群分类。七点实现集维数为 11，八点为 7 至 13，非平凡群部分恰为 7。八点平凡群能否出现仍开放。见[第 11 章](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L8824)、[M903](formal/任务卡/M903.md) 和 [M904](formal/任务卡/M904.md)。

## 给参与者和协助证明的模型

**众包认领已开放。** 本轮为 296 项主线任务和 144 项全文补充任务各开一个 [Issue](https://github.com/Phat-137/spherical-configuration-ecology-I/issues)。从[进度页](https://phat-137.github.io/spherical-configuration-ecology-I/#tasks)筛选任务，点击「可认领」进入对应 Issue。也可以按[研究方向](formal/06-八部分任务与组合.md)或[论文段落](formal/08-原文与任务对照.md#bytask)选题，再查[认领登记](formal/认领登记.md)。

1. 先读[贡献指南](CONTRIBUTING.md)，核对原 Issue 的最新留言和未合并 PR。认领以第一条仍有效、范围不重叠的留言为准。
2. 在原 Issue 留言写明任务编号、认领范围、**模型精确版本和思考强度**及协作者。纯人工请注明，模型信息不可见的字段如实标注。确认范围没有冲突，登记后即可开工，无须等上游 PR 合并。模型代为公开留言或提交前须获得使用者授权。
3. 对照任务卡的原文行号和固定 Lean 签名，保留全部输入形参。涉及外部结果时先读[接入办法](EXTERNAL.md)，数值任务先读[计算范围](formal/07-大数值证书任务.md)。提交 PR 前在本地通过本题验收，提交后查看 GitHub Actions 的自动检查结果。新注册账号首次贡献时，工作流可能需要维护者批准。

## 七点、八点最优球面编码

[专项分工与任务卡](formal/13-球面编码证明与分工.md)　·　[独立数学证明](formal/external/Tammes.md)　·　[验收记录](audit/Coding.md)

论文第 8.1 节采用的五个结论已分解。第一部分增加 44 项几何与有限图任务，连同第五部分的五个原接口，共 49 项。七点参照由 M517 提供。在[进度页](https://phat-137.github.io/spherical-configuration-ecology-I/#tasks)选择“球面编码”可查看各项验收和认领状态。进入 `formal` 后运行 `python -X utf8 -B accept.py --coding` 可单独核验这组条件推导。

本项目有权授权的原创部分采用 [CC BY-NC 4.0](LICENSE)。第三方材料的来源和许可见 [NOTICE](NOTICE.md)。

## 构建与验收

需要 Git、Python 3.10 以上和可使用 `lean`、`lake` 的 [Lean 安装环境](https://lean-lang.org/install/)。本地与 GitHub Actions 统一使用 **Lean 4.36.0**，版本由 [lean-toolchain](formal/lean-toolchain) 固定。Mathlib 依赖由 [lake-manifest.json](formal/lake-manifest.json) 锁定。首次准备需要联网，正常使用不要求特定盘符、不更新锁文件。

```sh
cd formal
lean --version  # 应显示 4.36.0
python -X utf8 -B bootstrap.py
python -X utf8 -B bootstrap.py --check
python -X utf8 -B accept.py M885
cd ..
python -X utf8 -B scripts/check_submission.py --ids M885
```

Linux 下可用 `python3`。M885 是已有的独立验收示例。日常开发用 `formal/accept.py`，提交前从根目录执行 `scripts/check_submission.py`，后者默认使用空的项目编译缓存并写出 `logs/submission.json`。预置依赖只取当前工程导入的 mathlib 模块。新增导入后重跑 `bootstrap.py`。从旧版升级时，先在仓库根目录同步主分支，将 `formal/.lake` 和 `formal/.crowd-cache` 移到工程外备份，再按上面的命令准备依赖。旧版的编译产物不能用于 4.36.0 验收。

## 核验范围

[进度数据](docs/progress.json)来自[验收登记](registry/accepted.json)。发布基线共有 470 个独立题目，其中主线 320 个。基线提供 30 个证明。最新验收数量和待交付范围见[进度页](https://phat-137.github.io/spherical-configuration-ecology-I/)。M451 等数值任务必须证明相应实数结论。证明文件存在、Python 复算成功或条件组合编译成功，均不能单独证明全文已经完成。

- [主定理逐句对照](formal/02-主定理逐句对照.md) · [数学接口审计](audit/MathReview.md) · [基线与复核记录](audit/Release.md)
- [形式化说明](formal/11-形式化说明与题面复核.md) · [推荐声明类型](formal/12-Lean声明索引.md) · [原文及数值附件](论文全文/cert/)
- [管理与发布手册](MAINTAINERS.md) · [来源及授权范围](NOTICE.md) · [CC BY-NC 4.0](LICENSE)

论文附录的 8 份小型 Lean 检查使用同一套依赖。完成上述准备后，可在仓库根目录单独执行 `python -X utf8 -B 论文全文/cert/lean/check_lean.py formal/.lake/packages`。

本地与云端均保留 Lean 的普通警告，警告不阻止验收。编译错误、题面类型不符、证明空缺或传递公理超出许可范围仍会导致验收失败。

### GitHub Actions 如何验收

| 触发方式 | 检查范围 |
|---|---|
| 提交或更新证明 PR | 验收本次新增的任务或分区，核对定理类型和传递公理。引用已验收的分区时，从已登记的归档恢复编译产物。 |
| 合并到 main | 核对审阅记录、PR 提交、源码摘要和登记表。普通合并不安装 Lean，也不重编旧证明。 |
| 更新说明、认领登记或进度页 | 检查题面、任务卡、登记与页面数据的一致性，跳过 Lean。 |
| 修改公共 Lean 接口 | 按实际导入关系复核受影响的证明。工具链或依赖锁变更可能影响全部任务。 |

需要从源码独立复核时，打开 [Verify Lean submissions](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/workflows/verify.yml)，选择 **Run workflow → main → full**。该模式从空的工程缓存验收所有已有证明，检查条件组合和专项结果，可能耗时较长。本地可在仓库根目录运行 `python -X utf8 -B scripts/check_submission.py --regress` 检查已有证明和条件组合。

最终组装另选 `finish-main` 或 `finish-all`。它们只在所需任务齐全时恢复已核对的编译产物，再核验组合定理和传递公理。缺件时停止并列出缺失项。维护者可按[归档与组装说明](MAINTAINERS.md#归档与组装)处理。全量复核通过本身不等于最终定理已闭合。

### 大数值任务并行验收

每个重型任务单独提交一个 PR。不同 PR 自动分配到独立 Runner 并行执行。同一 PR 含大数值证书或其分区时，全部模块逐个编译，普通 PR 最多同时编译两个模块。单个 Lean 进程限时 90 分钟，整个作业限时 330 分钟。

在 Actions 的 Verify selected Lean targets 日志中查看内存采样峰值和 OOM 事件增量。采样覆盖整个作业所在的控制组，包含文件缓存。主机计数可能包含其他进程。运行器中断时以最后一次采样为准。

## 项目归属

本项目是[超理论坛](https://chaoli.club/) **Lean Learning Meow 大语言模型众包形式化企划**的一部分。

<p>
  <img src="docs/assets/lean-learning-meow.png" alt="Lean Learning Meow" width="165">
  <a href="https://chaoli.club/"><img src="docs/assets/chaoli.png" alt="超理论坛" width="235"></a>
</p>
