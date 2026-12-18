import SphereTasks.Part5
import SphereWork.M522.Final

/-!
# M522：七点九条接触等式和间隙参数

由 M518 的编码唯一性与 M520 的局部线性增长，约束极小者经标号与旋转后离编码 `Cδ` 以内。
拉动场 `X_q - ⟪X_p, X_q⟫ X_p` 的边导数只依赖格拉姆矩阵：在编码处为北极边 `(0,1)` 与
跨层边 `(1,2)` 各构造一个见证场，除见证边外十一条接触行为负；由 M521 的正乘子，取与
两个乘子相适的参数后一阶变分为负。一阶必要条件推出这两条边取到上界，编码的转动与反射把
结论传到全部九条接触边。以北极为竖轴取标架，上环三点高度为 `M`，下环点落在相邻上环点
方位的角平分线上，深度为 `gapDepth`，故点组全等于 `gapPoints (codeM+δ) z`；
间隙角由上环内积经局部 Lipschitz 的 `arccos` 读出，`‖z‖ ≤ Cδ`。
M518、M520、M521 只作显式形参使用。
-/

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM522 (hM518 : M518) (hM520 : M520) (hM521 : M521) : M522 :=
  Sphere.Work.M522.m522 hM518 hM520 hM521

end Sphere.Proofs
