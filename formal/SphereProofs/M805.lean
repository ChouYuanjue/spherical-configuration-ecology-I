import SphereTasks.Part1A
import SphereTasks.Part8AB
import SphereWork.M805.Group
import SphereWork.M805.S4
import SphereWork.M805.Mirror

/-!
# M805 八点旋转反射和四固定点镜面的最优编码

代表取 `q = jointQ` 时高度为 `±qq`、`±ww` 的两个四点轨道（`Ref.lean`）：
`(±pp, 0, qq)`、`(0, ±pp, -qq)`、`(0, ±rr, ww)`、`(±rr, 0, -ww)`，其中
`qq² = (1 + q)/2`、`ww² = 4q - 1`，最大内积为 `q`。`Group.lean` 用二阶矩唯一的单特征轴
限制全部保持映射，得到完整群恰为 `D2d`，并验证四重旋转反射、固定四点的镜面和轨道 `[4, 4]`。

反过来，最大内积不超过 `q` 的构型：有四重旋转反射时由 `S4.lean` 处理，两轨道高度平方
`A ≥ B` 满足 `A ≤ (1 + q)/2`、`AB ≤ q²` 与 `A + B + AB ≥ 1 - 2q²`，只能取等号值，
相位随之确定；有固定四点的镜面时由 `Mirror.lean` 与 `MirrorAlg.lean` 处理，
每个闭半圆至多两个固定点，两段排除弧的角距不等式化为多项式后与水平长度的约束同时取等。
两处都由坐标表经 M101 得到全等。
-/

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Work.M805

theorem verifiedM805 (hM101 : M101) : M805 :=
  ⟨ref8, ref_config, ref_maxEq, ref_S4, ref_mirror4, ref_type, fun _X hX hP hmax =>
    hP.elim (fun hS => s4_case hM101 hX hS hmax) (fun hM => mirror_case hM101 hX hM hmax)⟩

end Sphere.Proofs
