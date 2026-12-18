import SphereTasks.Part8C

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

/-- Symmetric 7x7 coefficient matrix attached to an edge vector, with zero diagonal. -/
def symCoeff (a : EdgeSpace 7) (i j : Fin 7) : ℝ :=
  if h : i < j then a ⟨(i, j), h⟩
  else if h' : j < i then a ⟨(j, i), h'⟩ else 0

@[simp] lemma symCoeff_self (a : EdgeSpace 7) (i : Fin 7) : symCoeff a i i = 0 := by
  simp [symCoeff]

lemma symCoeff_symm (a : EdgeSpace 7) (i j : Fin 7) : symCoeff a i j = symCoeff a j i := by
  unfold symCoeff
  by_cases h : i < j
  · have hji : ¬ j < i := by omega
    simp [h, hji]
  · by_cases h' : j < i
    · simp [h, h']
    · have hij : i = j := by omega
      subst hij
      simp

lemma symCoeff_eq_chord (a : EdgeSpace 7) {i j : Fin 7} (h : i < j) :
    symCoeff a i j = a ⟨(i, j), h⟩ := by
  simp [symCoeff, h]

/-- The i-th row vector sum of the stress matrix. -/
def rowVec (X : Points 7) (a : EdgeSpace 7) (i : Fin 7) : E :=
  ∑ j : Fin 7, symCoeff a i j • X j

/-- A vector whose row sums are parallel to the point coordinates. -/
def RowParallel (X : Points 7) (a : EdgeSpace 7) : Prop :=
  ∀ i : Fin 7, ∃ c : ℝ, rowVec X a i = c • X i

lemma sum_chord_eq_ite' {M : Type*} [AddCommMonoid M] (F : ChordIndex 7 → M) :
    (∑ e : ChordIndex 7, F e) =
      ∑ p : Fin 7 × Fin 7, if h : p.1 < p.2 then F ⟨p, h⟩ else 0 := by
  classical
  let P : Fin 7 × Fin 7 → Prop := fun p => p.1 < p.2
  have hbij : (∑ e : ChordIndex 7, F e) =
      ∑ p ∈ (Finset.univ.filter P), (fun p => if h : P p then F ⟨p,h⟩ else 0) p := by
    refine Finset.sum_bij (fun e _ => e.val) ?_ ?_ ?_ ?_
    · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact e.property
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro p hp; simp [P] at hp; exact ⟨⟨p,hp⟩, by simp, rfl⟩
    · intro e he; simp [P, e.property]
  rw [hbij]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : p.1 < p.2 <;> simp [P, h]

lemma sum_chord_eq_ite (F : ChordIndex 7 → ℝ) :
    (∑ e : ChordIndex 7, F e) =
      ∑ p : Fin 7 × Fin 7, if h : p.1 < p.2 then F ⟨p, h⟩ else 0 := by
  classical
  let P : Fin 7 × Fin 7 → Prop := fun p => p.1 < p.2
  have hbij : (∑ e : ChordIndex 7, F e) =
      ∑ p ∈ (Finset.univ.filter P), (fun p => if h : P p then F ⟨p,h⟩ else 0) p := by
    refine Finset.sum_bij (fun e _ => e.val) ?_ ?_ ?_ ?_
    · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact e.property
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro p hp; simp [P] at hp; exact ⟨⟨p,hp⟩, by simp, rfl⟩
    · intro e he; simp [P, e.property]
  rw [hbij]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : p.1 < p.2 <;> simp [P, h]

lemma edgeScalar_edgeVelocity_eq_sum (X v : Points 7) (a : EdgeSpace 7) :
    edgeScalar a (edgeVelocity X v) =
      ∑ i : Fin 7, ⟪v i, rowVec X a i⟫ := by
  -- expand both sides over ordered pairs
  have h1 : edgeScalar a (edgeVelocity X v) =
      ∑ e : ChordIndex 7, a e * (⟪v e.val.1, X e.val.2⟫ + ⟪X e.val.1, v e.val.2⟫) := rfl
  rw [h1, sum_chord_eq_ite, Fintype.sum_prod_type]
  simp [symCoeff, rowVec, Fin.sum_univ_succ, inner_add_right, inner_smul_right,
    real_inner_comm]
  ring_nf


/-- Edge vector induced by a symmetric 7x7 matrix with zero diagonal. -/
def edgeOfSym (M : Fin 7 → Fin 7 → ℝ) : EdgeSpace 7 :=
  fun e => M e.val.1 e.val.2

lemma symCoeff_edgeOfSym {M : Fin 7 → Fin 7 → ℝ}
    (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0) (i j : Fin 7) :
    symCoeff (edgeOfSym M) i j = M i j := by
  unfold symCoeff edgeOfSym
  by_cases h : i < j
  · simp [h]
  · by_cases h' : j < i
    · simp [h, h', hsym j i]
    · have hij : i = j := by omega
      subst hij
      simp [hdiag i]

/-- The normal stress space: edge vectors orthogonal to all infinitesimal Gram variations. -/
def NormalStress (X : Points 7) (a : EdgeSpace 7) : Prop :=
  ∀ b ∈ gramTangent X, edgeScalar a b = 0

lemma edgeScalar_zero_right (a : EdgeSpace 7) : edgeScalar a 0 = 0 := by
  simp [edgeScalar]

lemma edgeScalar_add_right (a b c : EdgeSpace 7) :
    edgeScalar a (b + c) = edgeScalar a b + edgeScalar a c := by
  simp [edgeScalar, mul_add, Finset.sum_add_distrib]

lemma edgeScalar_smul_right (a b : EdgeSpace 7) (r : ℝ) :
    edgeScalar a (r • b) = r * edgeScalar a b := by
  simp only [edgeScalar, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he
  ring

lemma normalStress_iff_velocity (X : Points 7) (a : EdgeSpace 7) :
    NormalStress X a ↔
      ∀ v : Points 7, Tangent X v → edgeScalar a (edgeVelocity X v) = 0 := by
  constructor
  · intro h v hv
    exact h (edgeVelocity X v) (Submodule.subset_span ⟨v, hv, rfl⟩)
  · intro h b hb
    refine Submodule.span_induction (p := fun b _ => edgeScalar a b = 0) ?_ ?_ ?_ ?_ hb
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact h v hv
    · simp [edgeScalar_zero_right]
    · intro x y _ _ hx hy
      rw [edgeScalar_add_right, hx, hy, add_zero]
    · intro r x _ hx
      rw [edgeScalar_smul_right, hx, mul_zero]

lemma rowParallel_of_normalStress (X : Points 7) (a : EdgeSpace 7)
    (hunit : ∀ i, ‖X i‖ = 1) (h : NormalStress X a) : RowParallel X a := by
  intro i
  let S := rowVec X a i
  let c : ℝ := ⟪X i, S⟫
  let w : E := S - c • X i
  have hw_orth : ⟪X i, w⟫ = 0 := by
    simp only [w, c, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [hunit i]
  let v : Points 7 := fun k => if k = i then w else 0
  have hv : Tangent X v := by
    intro k
    by_cases hk : k = i
    · subst hk
      simpa [v] using hw_orth
    · simp [v, hk]
  have hvel := normalStress_iff_velocity X a |>.1 h v hv
  rw [edgeScalar_edgeVelocity_eq_sum] at hvel
  have hsum : (∑ k : Fin 7, ⟪v k, rowVec X a k⟫) = ⟪w, S⟫ := by
    have := Finset.sum_eq_single i
      (s := Finset.univ) (f := fun k : Fin 7 => ⟪v k, rowVec X a k⟫)
      (by intro k hk hne; simp [v, hne])
      (by intro hi; simp at hi)
    simpa [v, S] using this
  rw [hsum] at hvel
  have hw_norm : ⟪w, S⟫ = ‖w‖ ^ 2 := by
    have hS : S = w + c • X i := by simp [w]
    rw [hS, inner_add_right, inner_smul_right]
    have hwx : ⟪w, X i⟫ = 0 := by
      rw [real_inner_comm]
      exact hw_orth
    rw [hwx]
    simp
  rw [hw_norm] at hvel
  have hw0 : w = 0 := by
    have : ‖w‖ = 0 := by
      have hsq : ‖w‖ ^ 2 = 0 := hvel
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
    exact norm_eq_zero.mp this
  have hS : S = c • X i := by
    have := sub_eq_zero.mp hw0
    simpa [w, c] using this
  exact ⟨c, hS⟩

lemma normalStress_of_rowParallel (X : Points 7) (a : EdgeSpace 7)
    (h : RowParallel X a) : NormalStress X a := by
  rw [normalStress_iff_velocity]
  intro v hv
  rw [edgeScalar_edgeVelocity_eq_sum]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨c, hc⟩ := h i
  rw [hc, inner_smul_right]
  have hxi : ⟪v i, X i⟫ = 0 := by
    rw [real_inner_comm]
    exact hv i
  simp [hxi]

lemma normalStress_iff_rowParallel (X : Points 7) (a : EdgeSpace 7)
    (hunit : ∀ i, ‖X i‖ = 1) :
    NormalStress X a ↔ RowParallel X a :=
  ⟨rowParallel_of_normalStress X a hunit, normalStress_of_rowParallel X a⟩

end Sphere.Proofs.M858Work
