import SphereTasks.Part5
import SphereWork.M539.Final

/-!
# M539：八点单指数原势的三种约束极小者

第一部分：沿曲线 `γ(v) = (q, curveU q v, v, curvePsi q v)` 用二阶链式法则。由对称性，能量的梯度
在编码点对 `u, v, ψ` 三个方向为零、二阶型交叉项为零；`curveU` 在零处斜率为零，扭角斜率
`ψ₁ = √2·q(1 + q)/(1 - q)²`，于是 `curveCoef 2 s = heightCoef + ψ₁²·eightGamma/2 = q²K²σ/2`。
第二部分：高度系数为正时，截面二阶型 `2h(a² + b²) + γc²` 在编码点附近正定，结合 M537
得受限最低者为正方反棱柱；高度系数为负时，由 M538 受限最低者在曲线上，曲线能量在 `v = 0`
的一阶导数为零、二阶导数与 `σ` 同号，于是 `σ > 0` 取左端、`σ < 0` 取右端。
三个情形由 M536 的符号刻画区分，扭转系数的正性取自 M535。
-/

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM539 (hM535 : M535) (hM536 : M536) (hM537 : M537) (hM538 : M538) : M539 :=
  ⟨fun s _ => Sphere.Work.M539.part1 s, Sphere.Work.M539.part2 hM535 hM536 hM537 hM538⟩

end Sphere.Proofs
