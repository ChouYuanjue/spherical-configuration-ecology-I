import SphereTasks.Part1B
import Mathlib.Tactic.FinCases

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M140Work

private lemma inner_lt {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    ⟪a,b⟫ < 1 := by
  have h := sq_pos_of_pos (norm_sub_pos_iff.mpr hab)
  rw [norm_sub_sq_real, ha, hb] at h
  linarith

/-- In the projection identity the two distinct points must have opposite signs. -/
private lemma pair (hM132 : M132) (a b c d : E) (q : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (hq : 0 < q)
    (hc : ‖c‖ = 1) (hac : ⟪a,c⟫ = q) (hbc : ⟪b,c⟫ = q)
    (hd : ‖d‖ = 1) (had : ⟪a,d⟫ = q) (hbd : ⟪b,d⟫ = q) (hcd : c ≠ d) :
    c + d = (2*q / (1+⟪a,b⟫)) • (a+b) ∧ (1+⟪a,b⟫)*(1+⟪c,d⟫) = 4*q^2 := by
  have hn : a ≠ -b := by
    rintro rfl
    rw [inner_neg_left, hbc] at hac
    linarith
  have h₁ := inner_lt ha hb hab
  have h₂ : -1 < ⟪a,b⟫ := by
    have h := inner_lt ha ((norm_neg b).trans hb) hn
    rw [inner_neg_right] at h
    linarith
  have hD : 0 < 1 - ⟪a,b⟫^2 := by nlinarith
  let X : Points 2 := ![c,d]
  have hX : UnitPoints X := by
    intro i
    fin_cases i
    · exact hc
    · exact hd
  obtain ⟨s,hs,H⟩ := hM132 2 X a b hX ha hb (abs_lt.mpr ⟨h₂,h₁⟩)
  have h := H 0 1
  have hR := (hs 0).2
  let P := 2*q^2*(1-⟪a,b⟫)
  have hpc : twoProjection a b c c = P := by simp only [twoProjection,hac,hbc,P]; ring
  have hpd : twoProjection a b d d = P := by simp only [twoProjection,had,hbd,P]; ring
  have hpcd : twoProjection a b c d = P := by
    simp only [twoProjection,hac,hbc,had,hbd,P]
    ring
  change 0 ≤ 1-⟪a,b⟫^2-twoProjection a b c c at hR
  rw [hpc] at hR
  change (1-⟪a,b⟫^2)*⟪c,d⟫ = twoProjection a b c d + s 0 * s 1 *
    Real.sqrt ((1-⟪a,b⟫^2-twoProjection a b c c)*(1-⟪a,b⟫^2-twoProjection a b d d)) at h
  rw [hpc,hpd,hpcd,Real.sqrt_mul_self hR] at h
  have hneg : s 0 * s 1 = -1 := by
    have hne : s 0 * s 1 ≠ 1 := by
      intro e
      rw [e] at h
      linarith [mul_pos hD (sub_pos.mpr (inner_lt hc hd hcd))]
    have hi : Sign (s 0 * s 1) := by
      rcases (hs 0).1 with h0 | h0 <;> rcases (hs 1).1 with h1 | h1 <;>
        norm_num [Sign,h0,h1]
    exact Or.resolve_left hi hne
  rw [hneg] at h
  have eq : (1+⟪a,b⟫)*(1+⟪c,d⟫) = 4*q^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h₁.ne')
    dsimp only [P] at h
    linarith only [h]
  refine ⟨?_,eq⟩
  have hp : 0 < 1+⟪a,b⟫ := by linarith
  apply smul_right_injective E hp.ne'
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ hp.ne']
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, ha,hb,hc,hd,
    real_inner_comm a c, real_inner_comm a d, real_inner_comm b c, real_inner_comm b d,
    real_inner_comm a b, real_inner_comm c d, hac, hbc, had, hbd]
  linarith only [congrArg (fun t : ℝ => (1+⟪a,b⟫)*t) eq]

end M140Work

theorem verifiedM140 (hM132 : M132) : M140 := by
  intro a b q ha hb hab hq
  let N := {x : E | ‖x‖ = 1 ∧ ⟪a,x⟫ = q ∧ ⟪b,x⟫ = q}
  let z := (2*q / (1+⟪a,b⟫)) • (a+b)
  have step (c : E) (hc : c ∈ N) (d : E) (hd : d ∈ N) (h : c ≠ d) :
      c+d = z ∧ (1+⟪a,b⟫)*(1+⟪c,d⟫) = 4*q^2 :=
    M140Work.pair hM132 a b c d q ha hb hab hq hc.1 hc.2.1 hc.2.2 hd.1 hd.2.1 hd.2.2 h
  change N.Finite ∧ N.ncard ≤ 2 ∧ _
  by_cases h : N.Nonempty
  · obtain ⟨c,hc⟩ := h
    have sub : N ⊆ {c,z-c} := by
      intro d hd
      by_cases he : c = d
      · exact .inl he.symm
      · exact .inr (eq_sub_of_add_eq' (step c hc d hd he).1)
    have fin := (Set.finite_singleton (z-c)).insert c
    refine ⟨fin.subset sub, (Set.ncard_le_ncard sub fin).trans ?_, step⟩
    simpa using Set.ncard_insert_le c ({z-c} : Set E)
  · have emp := Set.not_nonempty_iff_eq_empty.mp h
    refine ⟨?_,?_,step⟩ <;> simp [emp]

end Sphere.Proofs
