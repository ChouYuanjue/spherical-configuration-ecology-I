import SphereWork.M545.Stat

/-!
# M545：光滑性的辅助引理

点组的分量、坐标、内积与 `xyz` 组合都光滑，供 `fun_prop` 使用。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

section cd
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}

@[fun_prop]
theorem cd_pt (i : Fin 8) : ContDiff ℝ n (fun Y : Points 8 => Y i) :=
  contDiff_apply ℝ (fun _ : Fin 8 => E) i

@[fun_prop]
theorem cd_coord {g : F → E} (hg : ContDiff ℝ n g) (k : Fin 3) :
    ContDiff ℝ n (fun x => g x k) :=
  (EuclideanSpace.proj k : StrongDual ℝ E).contDiff.comp hg

@[fun_prop]
theorem cd_inner {g h : F → E} (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun x => ⟪g x, h x⟫) :=
  hg.inner ℝ hh

theorem xyz_split (a b c : ℝ) :
    xyz a b c = a • xyz 1 0 0 + b • xyz 0 1 0 + c • xyz 0 0 1 := by
  ext k; fin_cases k <;> simp [xyz]

@[fun_prop]
theorem cd_xyz {a b c : F → ℝ} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b)
    (hc : ContDiff ℝ n c) : ContDiff ℝ n (fun x => xyz (a x) (b x) (c x)) := by
  have e : (fun x => xyz (a x) (b x) (c x)) =
      fun x => a x • xyz 1 0 0 + b x • xyz 0 1 0 + c x • xyz 0 0 1 :=
    funext fun x => xyz_split _ _ _
  rw [e]
  fun_prop

end cd

end Sphere.Work.M545
