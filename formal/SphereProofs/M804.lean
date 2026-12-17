import SphereTasks.Part1A
import SphereTasks.Part8AB
import SphereWork.M804.Group
import SphereWork.M804.Mirror

/-!
# M804 七点半转和一固定点镜面的最优编码

代表取 `m = τ₇` 时的七点 `(0,0,1)`、`(0,±h,-R)`、`(±s,±h,m)`（`Ref.lean`），它的内积都是
`m` 的一次式，最大内积为 `m`，有竖直二重轴和只固定北极的镜面，完整群为 `C₂ᵥ`、
轨道为 `[1, 2, 4]`（`Group.lean`）。反过来，最大内积不超过 `m` 且有二重轴的构型由
`Half.lean` 证明与代表全等：高度满足的多项式不等式在每个坐标上是凸的，取等只在
`(-R, m, m)` 的排列处（`Opt.lean`）；有恰固定一点镜面的构型由 `Mirror.lean` 证明与代表全等。
两处都由坐标表经 M101 得到全等。
-/

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Work.M804

theorem verifiedM804 (hM101 : M101) : M804 :=
  ⟨ref, ref_config, ref_maxEq, ref_axisHalf, ref_mirror1, ref_type, fun _X hX hP hmax =>
    hP.elim (fun hH => half_case hM101 hX hH hmax) (fun hM => mirror_case hM101 hX hM hmax)⟩

end Sphere.Proofs
