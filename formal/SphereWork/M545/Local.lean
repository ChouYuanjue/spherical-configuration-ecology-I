import SphereWork.M545.Code
import Mathlib.Topology.Order.Lattice

/-!
# M545：最大内积的基本性质

二十八条边上内积的最大值、内积上界的单调性、形状距离与点组距离的比较，以及内积上界
小于一时点组必互异。
本文件复制自本人已合并的 `SphereWork/M537/` 同名文件（PR #826），删去了用到 M519、M534
的定位部分。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

/-! ## 最大内积 -/

def pairs8 : Finset (Fin 8 × Fin 8) := Finset.univ.filter (fun p => p.1 < p.2)

theorem pairs8_ne : pairs8.Nonempty := ⟨(0, 1), by decide⟩

/-- 两两内积的最大值。 -/
def gmax (X : Points 8) : ℝ := pairs8.sup' pairs8_ne (fun p => ⟪X p.1, X p.2⟫)

theorem gmax_cont : Continuous gmax := by
  unfold gmax
  apply Continuous.finset_sup'_apply
  intro p _
  fun_prop

theorem le_gmax (X : Points 8) {i j : Fin 8} (hij : i < j) : ⟪X i, X j⟫ ≤ gmax X :=
  Finset.le_sup' (fun p : Fin 8 × Fin 8 => ⟪X p.1, X p.2⟫) (show (i, j) ∈ pairs8 by
    simp [pairs8, hij])

theorem gmax_le {X : Points 8} {M : ℝ} (h : MaxLe X M) : gmax X ≤ M :=
  Finset.sup'_le _ _ fun p hp => h p.1 p.2 (by simpa [pairs8] using hp)

theorem maxLe_of_gmax {X : Points 8} {M : ℝ} (h : gmax X ≤ M) : MaxLe X M :=
  fun _ _ hij => (le_gmax X hij).trans h

theorem MaxLe.mono {n : ℕ} {X : Points n} {M M' : ℝ} (h : MaxLe X M) (hM : M ≤ M') :
    MaxLe X M' := fun i j hij => (h i j hij).trans hM

theorem maxDot_le {X : Points 8} {M : ℝ} (h : MaxLe X M) : maxDot X ≤ M := by
  unfold maxDot
  have hne : (InnerValues X).Nonempty := ⟨⟪X 0, X 1⟫, 0, 1, by decide, rfl⟩
  apply csSup_le hne
  rintro t ⟨a, b, hab, rfl⟩
  exact h a b hab

/-- 不同下标的内积上界。 -/
theorem maxLe_ne {n : ℕ} {X : Points n} {M : ℝ} (h : MaxLe X M) {i j : Fin n} (hij : i ≠ j) :
    ⟪X i, X j⟫ ≤ M := by
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact h i j h1
  · rw [real_inner_comm]; exact h j i h1

/-! ## 形状距离 -/

theorem dist_shape_le {n : ℕ} (X Y : Points n) : dist (shape X) (shape Y) ≤ dist X Y := by
  rw [shape_dist_le_iff X Y dist_nonneg]
  refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, fun i => ?_⟩
  show ‖X i - Y i‖ ≤ dist X Y
  rw [← dist_eq_norm]
  exact dist_le_pi_dist X Y i

theorem cont_shape_dist {n : ℕ} (Z : Points n) :
    Continuous (fun X : Points n => dist (shape X) (shape Z)) := by
  have hL : LipschitzWith 1 (fun X : Points n => shape X) :=
    LipschitzWith.of_dist_le_mul fun X Y => by simpa using dist_shape_le X Y
  exact hL.continuous.dist continuous_const

/-- 内积不超过 `q` 的单位点组两两不同。 -/
theorem inj_of_le {X : Points 8} (hX : ∀ i, ‖X i‖ = 1) {M : ℝ} (hM : M < 1)
    (h : MaxLe X M) : Function.Injective X := by
  intro i j hij
  by_contra hne
  have := maxLe_ne h hne
  rw [hij, real_inner_self_eq_norm_sq, hX j] at this
  linarith

end Sphere.Work.M545
