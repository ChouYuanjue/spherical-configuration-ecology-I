# 七点 Riesz 逆平方能量的三点下界

七份 JSON 文件来自 [alejandrozarco, thomson-n7-log, riesz2](https://github.com/alejandrozarco/thomson-n7-log/tree/72a738bc55c4463a19929fd491a1b5485153ded5/riesz2)，原始目录中的 certs 子目录已合并到本目录。数据内容照录，已逐字节比对提交 72a738bc55c4463a19929fd491a1b5485153ded5。其 Apache License 2.0 见 LICENSE。SHA256SUMS 给出完整摘要。

本地独立核验程序使用 Python 3.10 及以上标准库，在本目录执行 `python3 proof.py`。程序逐一检查全部分区、单变量多项式下界、各对称矩阵的正定性、三元多项式恒等式、各分区的有理能量下界。详见论文第 6 章。程序重放有理数证书，采用整数行列式和区间上 Bernstein 多项式系数判正。原始 Lean 工程与浮点优化器均为独立工具。
