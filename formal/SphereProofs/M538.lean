import SphereTasks.Part5
import SphereWork.M538.Part3

/-!
# M538：半转固定空间内的约束曲线

第一部分：`curveU (q + δ) v - v` 对 `v` 的导数接近 `-1`，在 `v = 0` 处约为 `eightL·δ`，
故最小正根 `curveV (q + δ)` 满足 `curveV (q + δ)/δ → eightL`。
第二部分：曲线段上两条近端边恰取 `M`，其余跨环正号边由单调性不超过 `M`；
对径边 `{0, 4}` 的内积 `2a² - 1` 不被其余点对取到（右端另有 `{1, 5}`），由此确定竖轴，
再按高度与方位确定完整群：左端 `C₂ᵥ`、右端 `D₂`、开区间内 `C₂`。
第三部分：由 M537 与三个全等对称取 `u ≥ v ≥ 0` 的代表；高度二次系数为负时能量关于
`x = u + v` 与 `y = u - v` 都是偶函数且严格凹，故两条近端约束取等，解出曲线参数。
-/

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM538 (hM537 : M537) : M538 :=
  ⟨Sphere.Work.M538.curveV_tendsto, Sphere.Work.M538.part2, Sphere.Work.M538.part3 hM537⟩

end Sphere.Proofs
