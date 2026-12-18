import SphereWork.M864.RankBoundsPhi

/-! Equality case of the repeated-eigenvalue rank bound: the column images span `E`. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

/-- Equal-norm orthogonal columns `l₀,l₁` have image dimension at most two. -/
lemma range_finrank_le_two_of_eqnorm_orth {U : Type*} [AddCommGroup U] [Module ℝ U]
    (l0 l1 : U →ₗ[ℝ] E)
    (horth : ∀ u, ⟪l0 u, l1 u⟫ = 0)
    (heq : ∀ u, ⟪l0 u, l0 u⟫ = ⟪l1 u, l1 u⟫) :
    Module.finrank ℝ l0.range ≤ 2 := by
  by_contra hgt
  push_neg at hgt
  have hle3 : Module.finrank ℝ l0.range ≤ 3 := by
    have h1 := Submodule.finrank_le l0.range
    simpa [finrank_euclideanSpace_fin] using h1
  have htop : l0.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_euclideanSpace_fin]
    omega
  have hsurj : Function.Surjective l0 := LinearMap.range_eq_top.mp htop
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective l0
    (LinearMap.range_eq_top.mpr hsurj)
  have hRy : ∀ y : E, l0 (R y) = y := fun y => LinearMap.congr_fun hR y
  let Q : E →ₗ[ℝ] E := l1.comp R
  have hQq : ∀ y : E, ⟪Q y, y⟫ = 0 := by
    intro y
    have h := horth (R y)
    have h' : ⟪l1 (R y), l0 (R y)⟫ = 0 := by
      rw [real_inner_comm]; exact h
    simpa [Q, hRy y] using h'
  have hskewM : (linMat Q)ᵀ = -linMat Q := by
    ext i j
    have h := linMat_skew_of_quad_zero Q hQq i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, linMat] at h ⊢
    linarith
  have hQn : ∀ y : E, ⟪Q y, Q y⟫ = ⟪y, y⟫ := by
    intro y
    have h := heq (R y)
    simpa [Q, hRy y] using h.symm
  exact mat_orth_skew_impossible (linMat Q) hskewM (linMat_orth_of_quad_eq Q hQn)

/-- If the first two columns have equal norms and the column map has rank three,
then the three column images span `E`. -/
lemma repeated_span_eq_top {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U]
    (l : Fin 3 → U →ₗ[ℝ] E)
    (horth : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪l i u, l j u⟫ = 0)
    (heq : ∀ u, ⟪l 0 u, l 0 u⟫ = ⟪l 1 u, l 1 u⟫)
    (hrank : Module.finrank ℝ (colMap l).range = 3) :
    ((l 0).range ⊔ (l 1).range) ⊔ (l 2).range = ⊤ := by
  classical
  let S01 : Submodule ℝ E := (l 0).range ⊔ (l 1).range
  let S : Submodule ℝ E := S01 ⊔ (l 2).range
  have hK1 : (l 0).ker = (l 1).ker := ker_eq_of_quad_eq (l 0) (l 1) heq
  have hker01 : ∀ u, l 0 u = 0 ↔ l 1 u = 0 := by
    intro u
    have := congrArg (fun T : Submodule ℝ U => u ∈ T) hK1
    simpa [LinearMap.mem_ker] using this
  have hρle : Module.finrank ℝ (l 0).range ≤ 2 := by
    apply range_finrank_le_two_of_eqnorm_orth (l 0) (l 1)
    · intro u
      exact horth 0 1 (by decide) u
    · exact heq
  by_contra hSne
  have hfrE : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hSle2 : Module.finrank ℝ S ≤ 2 := by
    have hle3 : Module.finrank ℝ S ≤ 3 := by
      simpa [hfrE] using Submodule.finrank_le S
    by_contra hgt
    push_neg at hgt
    apply hSne
    apply Submodule.eq_top_of_finrank_eq
    rw [hfrE]
    exact le_antisymm hle3 (Nat.succ_le_of_lt hgt)
  have hl0 : l 0 ≠ 0 := by
    intro hl0
    have hl1 : l 1 = 0 := by
      apply LinearMap.ext; intro u
      have h := heq u
      have h0 : l 0 u = 0 := by rw [hl0]; rfl
      rw [h0, inner_zero_left] at h
      exact inner_self_eq_zero.mp h.symm
    have hker : (colMap l).ker = (l 2).ker := by
      ext u
      rw [colMap_ker]
      constructor
      · intro h
        exact LinearMap.mem_ker.mpr (h 2)
      · intro h i
        fin_cases i
        · simp [hl0]
        · simp [hl1]
        · exact LinearMap.mem_ker.mp h
    have h1 := LinearMap.finrank_range_add_finrank_ker (colMap l)
    have h2 := LinearMap.finrank_range_add_finrank_ker (l 2)
    rw [hker] at h1
    have hr2 : Module.finrank ℝ (l 2).range ≤ 2 := by
      have hleS : (l 2).range ≤ S := le_sup_right
      have hle := Submodule.finrank_mono hleS
      omega
    omega
  obtain ⟨u0, hu0⟩ : ∃ u0 : U, l 0 u0 ≠ 0 := by
    by_contra! h
    exact hl0 (LinearMap.ext h)
  have hρpos : 0 < Module.finrank ℝ (l 0).range := by
    have hmem : l 0 u0 ∈ (l 0).range := ⟨u0, rfl⟩
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨l 0 u0, hmem⟩, by
      intro hh; exact hu0 (congrArg Subtype.val hh)⟩
  have hS01ge2 : 2 ≤ Module.finrank ℝ S01 := by
    by_contra hlt
    push_neg at hlt
    have hfr01le : Module.finrank ℝ S01 ≤ 1 := by omega
    have hle0 : Module.finrank ℝ (l 0).range ≤ Module.finrank ℝ S01 :=
      Submodule.finrank_mono le_sup_left
    have hρeq1 : Module.finrank ℝ (l 0).range = 1 := by omega
    have hS01eq1 : Module.finrank ℝ S01 = 1 := by omega
    have hS01eq : S01 = (l 0).range :=
      (Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)).symm
    have hl1mem : ∀ v, l 1 v ∈ (l 0).range := by
      intro v
      have : l 1 v ∈ S01 := Submodule.mem_sup_right (show l 1 v ∈ (l 1).range from ⟨v, rfl⟩)
      rwa [hS01eq] at this
    have hspan0 : (l 0).range = Submodule.span ℝ {l 0 u0} := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst x
        exact ⟨u0, rfl⟩
      · rw [finrank_span_singleton (K := ℝ) (V := E) (v := l 0 u0) hu0]
        exact hρeq1.symm
    have hl1u0_mem : l 1 u0 ∈ (l 0).range := hl1mem u0
    rw [hspan0, Submodule.mem_span_singleton] at hl1u0_mem
    obtain ⟨c, hc⟩ := hl1u0_mem
    have hl1_eq : l 1 = c • l 0 := by
      apply LinearMap.ext
      intro v
      have hvmem : l 0 v ∈ (l 0).range := ⟨v, rfl⟩
      rw [hspan0, Submodule.mem_span_singleton] at hvmem
      obtain ⟨a, ha⟩ := hvmem
      have hker : v - a • u0 ∈ (l 0).ker := by
        apply LinearMap.mem_ker.mpr
        rw [map_sub, map_smul, ha, sub_self]
      have hker1 : v - a • u0 ∈ (l 1).ker := by
        rw [← hK1]; exact hker
      have h1v : l 1 (v - a • u0) = 0 := LinearMap.mem_ker.mp hker1
      rw [map_sub, map_smul, ← hc, sub_eq_zero] at h1v
      rw [LinearMap.smul_apply, h1v, ← ha, smul_smul]
      simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
    have hpos0 : 0 < ⟪l 0 u0, l 0 u0⟫ := by
      rw [real_inner_self_eq_norm_sq]
      have : 0 < ‖l 0 u0‖ := norm_pos_iff.mpr hu0
      positivity
    have heqn : c * c = 1 := by
      have h := heq u0
      rw [hl1_eq, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right] at h
      have hcc : c * c * ⟪l 0 u0, l 0 u0⟫ = 1 * ⟪l 0 u0, l 0 u0⟫ := by
        rw [one_mul]; nlinarith
      exact mul_right_cancel₀ hpos0.ne' hcc
    have hc0 : c ≠ 0 := by
      intro hc0; rw [hc0, mul_zero] at heqn; norm_num at heqn
    have horth0 := horth 0 1 (by decide) u0
    rw [hl1_eq, LinearMap.smul_apply, real_inner_smul_right] at horth0
    exact hc0 ((mul_eq_zero.mp horth0).resolve_right hpos0.ne')
  have hS01le : S01 ≤ S := le_sup_left
  have hS01le_fr : Module.finrank ℝ S01 ≤ Module.finrank ℝ S :=
    Submodule.finrank_mono hS01le
  have hS01eq2 : Module.finrank ℝ S01 = 2 := by omega
  have hS01eqS : S01 = S := by
    exact Submodule.eq_of_le_of_finrank_eq hS01le (by omega)
  have hSeq : S = S01 := hS01eqS.symm
  -- S equals S01, so l2 lands in S01 and is orthogonal to S01 on K01
  have hKorth : ∀ u ∈ (l 0).ker, l 2 u = 0 := by
    intro u hu
    have hu0 : l 0 u = 0 := LinearMap.mem_ker.mp hu
    have hu1 : l 1 u = 0 := (hker01 u).mp hu0
    have horth02 : ∀ w, ⟪l 2 u, l 0 w⟫ = 0 := by
      intro w
      have h := horth 2 0 (by decide) (u + w)
      rw [map_add, map_add, hu0, zero_add] at h
      rw [inner_add_left] at h
      have h2w := horth 2 0 (by decide) w
      linarith
    have horth12 : ∀ w, ⟪l 2 u, l 1 w⟫ = 0 := by
      intro w
      have h := horth 2 1 (by decide) (u + w)
      rw [map_add, map_add, hu1, zero_add] at h
      rw [inner_add_left] at h
      have h2w := horth 2 1 (by decide) w
      linarith
    have hmemS : l 2 u ∈ S01 := by
      have : l 2 u ∈ S := Submodule.mem_sup_right (show l 2 u ∈ (l 2).range from ⟨u, rfl⟩)
      rwa [hSeq] at this
    have horthS : ∀ x ∈ S01, ⟪x, l 2 u⟫ = 0 := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨v, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hb
      rw [inner_add_left, real_inner_comm (l 2 u) (l 0 v),
        real_inner_comm (l 2 u) (l 1 w), horth02 v, horth12 w, add_zero]
    have hinner0 : ⟪l 2 u, l 2 u⟫ = 0 := horthS (l 2 u) hmemS
    exact inner_self_eq_zero.mp hinner0
  have hkerCol : (colMap l).ker = (l 0).ker := by
    ext u
    rw [colMap_ker]
    constructor
    · intro h
      exact LinearMap.mem_ker.mpr (h 0)
    · intro h i
      rw [LinearMap.mem_ker] at h
      fin_cases i
      · exact h
      · exact (hker01 u).mp h
      · exact hKorth u (LinearMap.mem_ker.mpr h)
  have h1 := LinearMap.finrank_range_add_finrank_ker (colMap l)
  have h2 := LinearMap.finrank_range_add_finrank_ker (l 0)
  rw [hkerCol] at h1
  omega

end Sphere.Proofs.M864Work
