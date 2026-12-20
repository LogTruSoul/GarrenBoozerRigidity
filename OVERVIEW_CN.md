# 圆形磁轴附近准轴对称磁流体静力平衡的局部非线性刚性

从[定理对照表](theorem_map.md)可以找到论文各命题的实际 Lean 声明及假设。[证明概述](proof_overview.md)说明如何由 MHD、Boozer 圆盘坐标和有限阶导数得到近轴方程，再通过环向傅里叶分解和精确代数得到刚性结论。

定理 1 的单个倍频系数下界要求场强径向三次项对族参数的一阶变分保持准轴对称。推论 1 的总均方根估计允许这一变分含有非准轴对称部分。压强分支的最优值和抵消机制是在有限阶相容性方程中实现的，真空场的最优值则由实际局部调和势达到。

本仓库含 474 个论文专用 Lean 文件及 214 个基础库文件。`vendor/LeanMagneticConfinement` 是基础库对应提交的完整源码快照。只下载本仓库即可复验，无需另一个仓库。首次构建还需要获取锁定版本的 Lean、Mathlib 和传递依赖。

- 仅核对源码与审计记录可运行 `python -B scripts/check_release.py`。
- 从新检出构建并重新审计可运行 `python -B scripts/verify.py --fetch-cache`。
- [复验指南](REPRODUCE.md)还列出了独立符号复算、核对基础库提交和核对 arXiv 归档的命令。

论文作者依次为 Xinan Dai、Hanxiao Zhang、Tailin Wu。Hanxiao Zhang 与 Tailin Wu 为共同通讯作者。Hanxiao Zhang 完成了独立核验、论文修订和 Lean 4 形式化证明，明确了指定倍频下界所用的附加假设，并补充了总均方根估计。详见[贡献与授权说明](AUTHORS.md)。

本仓库的原创 Lean 证明与软件采用 [Apache-2.0](LICENSE)。论文和第三方材料沿用各自的授权条款。
