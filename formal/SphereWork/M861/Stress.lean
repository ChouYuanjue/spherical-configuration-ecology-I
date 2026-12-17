import SphereWork.M861.Partner

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks

namespace SphereWork.M861

/-- Symmetric extension of an edge coefficient to all ordered pairs. -/
def aSym (a : EdgeSpace 7) (i j : Fin 7) : ℝ :=
  if h : i < j then a ⟨(i, j), h⟩
  else if h' : j < i then a ⟨(j, i), h'⟩
  else 0

lemma aSym_self (a : EdgeSpace 7) (i : Fin 7) : aSym a i i = 0 := by
  simp [aSym]

lemma aSym_comm (a : EdgeSpace 7) (i j : Fin 7) : aSym a i j = aSym a j i := by
  unfold aSym
  by_cases hij : i < j
  · have hji : ¬ j < i := by omega
    simp [hij, hji]
  · by_cases hji : j < i
    · simp [hij, hji]
    · have : i = j := by omega
      subst this
      simp [aSym]

lemma aSym_of_lt (a : EdgeSpace 7) {i j : Fin 7} (h : i < j) :
    aSym a i j = a ⟨(i, j), h⟩ := by
  simp [aSym, h]

lemma sum_chordIndex_add_swap (f : Fin 7 → Fin 7 → ℝ) (hdiag : ∀ i, f i i = 0) :
    (∑ e : ChordIndex 7, (f e.1.1 e.1.2 + f e.1.2 e.1.1)) = ∑ i, ∑ j, f i j := by
  classical
  let S : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun p => p.1 < p.2)
  let T : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let D : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun p => p.1 = p.2)
  have hS : (∑ e : {e : Fin 7 × Fin 7 // e.1 < e.2}, (f e.1.1 e.1.2 + f e.1.2 e.1.1)) =
      ∑ p ∈ S, (f p.1 p.2 + f p.2 p.1) :=
    (Finset.sum_subtype S (by intro x; simp [S])
      (fun p : Fin 7 × Fin 7 => f p.1 p.2 + f p.2 p.1)).symm
  have htotal : (∑ i, ∑ j, f i j) = ∑ p : Fin 7 × Fin 7, f p.1 p.2 := by
    rw [Fintype.sum_prod_type]
  have hTD : (∑ p : Fin 7 × Fin 7, f p.1 p.2) =
      (∑ p ∈ T, f p.1 p.2) + (∑ p ∈ D, f p.1 p.2) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 7 × Fin 7))
      (fun p : Fin 7 × Fin 7 => p.1 ≠ p.2) (fun p => f p.1 p.2)
    have hT' : (Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 ≠ p.2)) = T := rfl
    have hD' : (Finset.univ.filter (fun p : Fin 7 × Fin 7 => ¬ p.1 ≠ p.2)) = D := by
      ext p; simp [D, eq_comm]
    simpa [hT', hD'] using h.symm
  have hDzero : (∑ p ∈ D, f p.1 p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp, hdiag]
  have hTsplit : (∑ p ∈ T, f p.1 p.2) =
      (∑ p ∈ S, (f p.1 p.2 + f p.2 p.1)) := by
    have h := Finset.sum_filter_add_sum_filter_not T (fun p : Fin 7 × Fin 7 => p.1 < p.2)
      (fun p => f p.1 p.2)
    have h1 : (∑ p ∈ T with p.1 < p.2, f p.1 p.2) = ∑ p ∈ S, f p.1 p.2 := by
      apply Finset.sum_congr
      · ext p
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hlt⟩; exact hlt
        · intro hlt; exact ⟨ne_of_lt hlt, hlt⟩
      · intro x hx; rfl
    have h2 : (∑ p ∈ T with ¬ p.1 < p.2, f p.1 p.2) = ∑ p ∈ S, f p.2 p.1 := by
      apply Finset.sum_bij (fun p _ => (p.2, p.1))
      · intro p hp
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact lt_of_le_of_ne (le_of_not_gt hp.2) (Ne.symm hp.1)
      · intro p1 hp1 p2 hp2 heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, ?_⟩
        · simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          constructor
          · exact ne_of_gt hp
          · exact not_lt_of_gt hp
        · rcases p with ⟨a, b⟩; rfl
      · intro p hp; rfl
    rw [Finset.sum_add_distrib, ← h1, ← h2]
    exact h.symm
  rw [hS, htotal, hTD, hTsplit, hDzero, add_zero]

/-- Row sum of the symmetric stress matrix at vertex `i`. -/
def rowSum (X : Points 7) (a : EdgeSpace 7) (i : Fin 7) : E :=
  ∑ j : Fin 7, aSym a i j • X j

/-- Stress equilibrium: every row force is parallel to the point. -/
def equil (X : Points 7) (a : EdgeSpace 7) : Prop :=
  ∀ i : Fin 7, ∃ lam : ℝ, rowSum X a i = lam • X i

/-- The scalar pairing between an edge stress and a tangent velocity. -/
lemma edgeScalar_edgeVelocity_eq (X : Points 7) (a : EdgeSpace 7) (v : Points 7) :
    edgeScalar a (edgeVelocity X v) =
      ∑ i : Fin 7, ⟪v i, rowSum X a i⟫ := by
  let f : Fin 7 → Fin 7 → ℝ := fun i j => aSym a i j * ⟪v i, X j⟫
  have hdiag : ∀ i, f i i = 0 := by
    intro i; simp [f, aSym_self]
  have hsum := sum_chordIndex_add_swap f hdiag
  calc
    edgeScalar a (edgeVelocity X v)
        = ∑ e : ChordIndex 7, (f e.1.1 e.1.2 + f e.1.2 e.1.1) := by
          simp only [edgeScalar, edgeVelocity, edgeD]
          apply Finset.sum_congr rfl
          intro e he
          rcases e with ⟨⟨i, j⟩, hij⟩
          simp only [f]
          rw [aSym_of_lt a hij]
          have hsym : aSym a j i = a ⟨(i, j), hij⟩ := by
            rw [aSym_comm, aSym_of_lt a hij]
          rw [hsym, real_inner_comm (v j) (X i)]
          ring
    _ = ∑ i, ∑ j, f i j := hsum
    _ = ∑ i, ⟪v i, rowSum X a i⟫ := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [rowSum, f]
          rw [inner_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [inner_smul_right]

/-- The normal stress space is the orthogonal complement of `gramTangent`. -/
def normalStress (X : Points 7) (a : EdgeSpace 7) : Prop :=
  ∀ t ∈ gramTangent X, edgeScalar a t = 0

lemma normalStress_iff_equil (X : Points 7) (hX : Configuration X) (a : EdgeSpace 7) :
    normalStress X a ↔ equil X a := by
  classical
  constructor
  · intro hnorm
    have hvel : ∀ v : Points 7, Tangent X v → edgeScalar a (edgeVelocity X v) = 0 := by
      intro v hv
      exact hnorm (edgeVelocity X v) (Submodule.subset_span ⟨v, hv, rfl⟩)
    intro i
    let r := rowSum X a i
    let z := r - ⟪r, X i⟫ • X i
    have hzorth : ⟪X i, z⟫ = 0 := by
      simp only [z, inner_sub_right, inner_smul_right]
      have hnorm : ⟪X i, X i⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hX.2 i]
        norm_num
      rw [hnorm, real_inner_comm (X i) r]
      ring
    let v : Points 7 := fun j => if j = i then z else 0
    have hv : Tangent X v := by
      intro j
      simp only [v]
      by_cases hji : j = i
      · subst hji; simpa using hzorth
      · simp [hji]
    have hzero := hvel v hv
    rw [edgeScalar_edgeVelocity_eq] at hzero
    have hsingle : (∑ j : Fin 7, ⟪v j, rowSum X a j⟫) = ⟪z, r⟫ := by
      have h := Finset.sum_eq_single (s := Finset.univ)
        (f := fun j : Fin 7 => ⟪v j, rowSum X a j⟫) i
        (by intro j hj hji; simp [v, hji])
        (by intro hi; exact absurd (Finset.mem_univ i) hi)
      simpa [v, r] using h
    rw [hsingle] at hzero
    have hznorm : ⟪z, z⟫ = 0 := by
      have hr := hzero
      -- ⟪z, r⟫ = ⟪z, z⟫ since r = z + ⟪r,X i⟫•X i and ⟪z,X i⟫=0
      have hrdecomp : r = z + ⟪r, X i⟫ • X i := by
        simp [z]
      rw [hrdecomp, inner_add_right, inner_smul_right] at hr
      have hzX : ⟪z, X i⟫ = 0 := by
        rw [real_inner_comm]
        exact hzorth
      rw [hzX] at hr
      simpa [z] using hr
    have hz0 : z = 0 := by
      have hnormz : ‖z‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hznorm]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnormz)
    refine ⟨⟪r, X i⟫, ?_⟩
    have : r = z + ⟪r, X i⟫ • X i := by simp [z]
    simpa [hz0] using this
  · intro heq t ht
    -- reduce to velocities and then to zero row sums
    have hvel : ∀ v : Points 7, Tangent X v → edgeScalar a (edgeVelocity X v) = 0 := by
      intro v hv
      rw [edgeScalar_edgeVelocity_eq]
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨lam, hlam⟩ := heq i
      rw [hlam, inner_smul_right]
      have hvi : ⟪v i, X i⟫ = 0 := by
        rw [real_inner_comm]
        exact hv i
      rw [hvi, mul_zero]
    -- extend from generators to span
    have hadd : ∀ x y : EdgeSpace 7, edgeScalar a (x + y) = edgeScalar a x + edgeScalar a y := by
      intro x y
      simp only [edgeScalar, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hsmul : ∀ (c : ℝ) (x : EdgeSpace 7), edgeScalar a (c • x) = c * edgeScalar a x := by
      intro c x
      simp only [edgeScalar, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ring
    have hspan : ∀ t ∈ Submodule.span ℝ
        {b : EdgeSpace 7 | ∃ v, Tangent X v ∧ b = edgeVelocity X v},
        edgeScalar a t = 0 := by
      intro t ht
      refine Submodule.span_induction
        (p := fun t _ => edgeScalar a t = 0) ?_ ?_ ?_ ?_ ht
      · intro b hb
        rcases hb with ⟨v, hv, rfl⟩
        exact hvel v hv
      · simp [edgeScalar]
      · intro x y hx hy hx0 hy0
        rw [hadd, hx0, hy0, add_zero]
      · intro c x hx hx0
        rw [hsmul, hx0, mul_zero]
    exact hspan t ht

end SphereWork.M861
