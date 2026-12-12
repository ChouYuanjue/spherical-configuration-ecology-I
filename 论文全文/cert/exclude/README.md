# 第 4 章的计算证明

在本目录运行以下命令。Python 程序只使用标准库，运行时保留断言。C++ 编译器使用支持 128 位整数和 GNU 标准库的 g++。日志文件记录各阶终止盒、深度与检查结果。

```sh
python3 profile.py
python3 latitudes.py
python3 force.py --atlas
python3 convexity.py
g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all antipode.cpp -o antipode
./antipode
g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all mirror.cpp -o mirror
./mirror
```

- profile.py 对应命题 4.1 的两张表。每项输出有限阶的最小归一化余量以及开始用指数增长率比较的阶数。
- antipode.cpp 对应式 (4.1) 至 (4.2)。有限阶共 25867 个终止盒，尾部局部正定 60 个，整体不等式 348 个，共 26275 个。
- mirror.cpp 对应式 (4.3) 至 (4.4)。两个 C++ 程序均允许传入整数阶数单独验证，分别以 20 和 24 代表无限尾部。
- latitudes.py、force.py、convexity.py 依次对应命题 4.7 的矩比较、方向导数与严格凸性。force.py 的附加网格中点号表示通过排除，井号表示留存。
- 数学下界、各程序的初始域、区间扩张和尾部论证见第 4 章对应证明。各程序独立运行，日志仅用于比对。中途触发断言或输出 INCOMPLETE 时，该次验证失败。

附录 A.3 的运行命令为 `python3 packing.py`。用标准库分数和整数开方核对两个参照构型的最大内积、高指数比较和混合谱差值。
