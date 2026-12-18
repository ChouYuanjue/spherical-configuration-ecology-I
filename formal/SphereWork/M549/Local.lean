/- Adapted from SphereWork/M537/Local.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Code
import Mathlib.Topology.Order.Lattice

/-!
# M537：可行点向编码的定位

单位点组构成紧集。离编码形状至少 `r` 的单位点组上，两两内积的最大值连续且严格大于 `q`
（否则由 M519 的唯一性，它与编码全等），故其最小值为 `q + η`。于是最大内积不超过 `q + η/2`
的构型都在编码形状的 `r` 邻域内；再用 M534 的局部线性增长，商距离至多 `Cδ`，
从而取到与编码逐点相差至多 `Cδ` 的代表。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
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

/-- 最大内积接近 `q` 的构型在编码形状附近。 -/
theorem near_code (hM519 : M519) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ X : Points 8, Configuration X → MaxLe X (codeQ + η) →
      dist (shape X) (shape optEight) < r := by
  set K : Set (Points 8) := {X | ∀ i, ‖X i‖ = 1} with hKdef
  have hK : IsCompact K := by
    have : K = Set.pi Set.univ (fun _ => Metric.sphere (0 : E) 1) := by
      ext X; simp [K]
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_sphere 0 1
  set S := K ∩ {X | r ≤ dist (shape X) (shape optEight)} with hSdef
  have hS : IsCompact S :=
    hK.inter_right (isClosed_le continuous_const (cont_shape_dist optEight))
  have hq1 : codeQ < 1 := by have := q_bounds; linarith
  by_cases hne : S.Nonempty
  · obtain ⟨X0, hX0, hmin⟩ := hS.exists_isMinOn hne gmax_cont.continuousOn
    have hgt : codeQ < gmax X0 := by
      by_contra hle
      have hML : MaxLe X0 codeQ := maxLe_of_gmax (not_lt.mp hle)
      have hcfg : Configuration X0 := ⟨inj_of_le hX0.1 hq1 hML, hX0.1⟩
      have h1 := hM519.2.2.2 X0 hcfg
      have heq : maxDot X0 = codeQ := le_antisymm (maxDot_le hML) h1.1
      have hsh := h1.2.mp heq
      have := hX0.2
      simp only [Set.mem_ofPred_eq, hsh, dist_self] at this
      linarith
    refine ⟨(gmax X0 - codeQ) / 2, by linarith, fun X hX hML => ?_⟩
    by_contra hcon
    have hXS : X ∈ S := ⟨hX.2, not_lt.mp hcon⟩
    have h1 : gmax X0 ≤ gmax X := hmin hXS
    have h2 := gmax_le hML
    linarith
  · refine ⟨1, one_pos, fun X hX _ => ?_⟩
    by_contra hcon
    exact hne ⟨X, hX.2, not_lt.mp hcon⟩

/-- 可行构型有与编码逐点相差至多 `Cδ` 的代表。 -/
theorem localize (hM519 : M519) (hM534 : M534) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X : Points 8, Configuration X → MaxLe X (codeQ + δ) →
      ∃ Q : O, ∃ σ : Equiv.Perm (Fin 8), ∀ i, ‖optEight i - Q (X (σ i))‖ ≤ C * δ := by
  obtain ⟨C, r, hC, hr, hgrow⟩ := hM534.2.1
  obtain ⟨η, hη, hnear⟩ := near_code hM519 hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ X hX hML
  have hd := hnear X hX (MaxLe.mono hML (by linarith [hδ.2]))
  obtain ⟨Q, σ, hQ⟩ := (shape_dist_le_iff X optEight dist_nonneg).mp le_rfl
  set Y : Points 8 := fun i => Q.symm (X (σ.symm i)) with hYdef
  have hY : Configuration Y := by
    refine ⟨fun i j hij => ?_, fun i => by simp [hYdef, hX.2]⟩
    have := Q.symm.injective hij
    exact σ.symm.injective (hX.1 this)
  have hYd : dist optEight Y < r := by
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr fun i => ?_) hd
    rw [dist_comm]
    show dist (Q.symm (X (σ.symm i))) (optEight i) ≤ _
    rw [← Q.isometry.dist_eq, LinearIsometryEquiv.apply_symm_apply, dist_eq_norm]
    have := hQ (σ.symm i)
    simpa only [Equiv.apply_symm_apply] using this
  have hYM : MaxLe Y (codeQ + δ) := by
    intro i j hij
    show ⟪Q.symm (X (σ.symm i)), Q.symm (X (σ.symm j))⟫ ≤ _
    rw [LinearIsometryEquiv.inner_map_map]
    exact maxLe_ne hML (σ.symm.injective.ne hij.ne)
  have hg := hgrow Y hY hYd
  have hmd := maxDot_le hYM
  have hsY : shape Y = shape X := by
    rw [shape_eq_iff]
    exact ⟨Q.symm, σ.symm, fun i => rfl⟩
  have hfin : dist (shape optEight) (shape X) ≤ C * δ := by
    rw [← hsY]
    calc dist (shape optEight) (shape Y) ≤ C * (maxDot Y - codeQ) := hg
      _ ≤ C * δ := by gcongr; linarith
  exact (shape_dist_le_iff optEight X (mul_pos hC hδ.1).le).mp hfin

end Sphere.Proofs.M549Work
