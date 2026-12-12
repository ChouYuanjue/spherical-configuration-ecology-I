# 登记数据

- `accepted.json` 中的 `baseline` 是发布基线提供的证明。`merged` 表示合并后经复核的新证明。总组合保留基线尚缺的形参，最终绑定由 `--finish-main` 或 `--finish-all` 完成。
- `issues.json` 把编号映射到完整 GitHub Issue URL。`claims.json` 把编号映射到包含 `owner`、`comment`、`scope` 的对象。原 Issue 的留言顺序是判断认领冲突的依据。维护者在审阅后更新登记。释放认领时去掉该编号。
- `issue-drafts.json` 收录未验收任务的 Issue 草稿，发布时用仓库名和已审定提交替换模板路径。
- `partitions.json` 由维护者先行审定。键形如 `M869_Zero`。下面是演练用的零次分区，实际未拆出此项供认领。

```json
{
  "M869_Zero": {
    "task": "M869",
    "proof": "SphereWork/M869/M869_Zero.lean",
    "type": "pairLegSum 0 = 64",
    "region": "只含零次",
    "coverage": "其余 1 至 255 次由同题其他部分证明，最终 M869 合并"
  }
}
```

声明名用 `Sphere.Proofs.verifiedM869_Zero`，验收器在 `open Sphere.Tasks` 下读取类型。该分区独立通过后仍要提交 `verifiedM869` 的完整证明。实际分区宜选取有意义的引理或一组计算，不按演练粒度逐次数发任务。
