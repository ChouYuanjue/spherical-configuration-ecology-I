import SphereTasks.Part1B
import SphereTasks.Part6
import SphereWork.M610.Final

/-!
# M610 临界二次型及稳定子空间

记 `r = √5`，`c₁ = cos 72° = (r - 1)/4`，`c₂ = cos 144°`，`s₁ = sin 72°`。双锥的坐标、两两内积表
（只取 `-1, 0, c₁, c₂`）和基础核 `1/(1 - t)` 在这四处的一、二阶导数见 `Trig.lean`、
`Expand.lean`。切向量在每个赤道点写成方位分量 `α` 与竖直分量 `β`，两极写成水平分量，
共十四个局部坐标；切片条件与稳定块条件化为五个线性等式（`Final.lean`）。

* 任意势：一次变分在局部坐标下恒为零，故双锥驻定；沿临界方向 `criticalMode z` 平移时，
  二次变分增加 `5 D(f) |z|²`，交叉项是 `4 D(f)` 乘两个临界约束（`Ident.lean` 的
  `fv_loc`、`sv_split`）。
* `D(1/(1 - t)) = 2 - (r/2)(4r/5) = 0`。
* 基础核的二次变分等于九个 Fourier 坐标的分块二次型
  `8/5 B₀² + 16/5 (A₁c² + A₁s²) + 2 A₁c R - 2 A₁s P + 81/10 (B₁c² + B₁s²)`
  `+ 36/5 (A₂c² + A₂s²) + 11/4 (P² + R²)` 加两个旋转约束的倍数（`sv_inv`），配方后各块正定；
  九个坐标与五个约束全为零时由 Fourier 反演得十四个局部坐标全为零，故稳定块上严格正定。
* 切片上的零空间：先减去临界分量，再用前两条得零空间恰为临界方向。

各多项式恒等式中 `r² = 5`、`s₁² = (5 + r)/8` 的倍数由计算机代数求出，全部在 Lean 中逐项核验。
题卡给出的 M125、M129、M130 在这一直接计算中没有用到。
-/

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Work.M610

theorem verifiedM610 (_hM125 : M125) (_hM129 : M129) (_hM130 : M130) : M610 :=
  ⟨fun f _ => ⟨stationary_all f, fun z w hw => split_all f z w hw⟩, critD_inv,
    fun w hw hne => stable_pos w hw hne, fun v hv => kernel_all v hv⟩

end Sphere.Proofs
