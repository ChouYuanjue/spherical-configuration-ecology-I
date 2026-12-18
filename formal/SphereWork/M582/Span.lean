/- Adapted from SphereWork/M584/Span.lean by @inertia42 (PR #842),
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0. -/
import SphereWork.M582.Move
import Mathlib.Tactic.FinCases

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal


private lemma quad_zero {a r : ℝ} (ap : 0 < a) (rp : 0 < r) (x : E)
    (h₁ : ⟪xyz r r a,x⟫ = 0) (h₂ : ⟪xyz (-r) (-r) a,x⟫ = 0)
    (h₃ : ⟪xyz r (-r) (-a),x⟫ = 0) : x = 0 := by
  have ip (s t u : ℝ) : ⟪xyz s t u,x⟫ = x 0*s + x 1*t + x 2*u := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp only [RCLike.inner_apply,conj_trivial]
    rfl
  rw [ip] at h₁ h₂ h₃
  have h0 : x 0 = 0 := (mul_eq_zero.mp (show x 0 * r = 0 by linarith)).resolve_right rp.ne'
  have h1 : x 1 = 0 := (mul_eq_zero.mp (show x 1 * r = 0 by linarith)).resolve_right rp.ne'
  have h2 : x 2 = 0 := (mul_eq_zero.mp (show x 2 * a = 0 by linarith)).resolve_right ap.ne'
  ext i; fin_cases i <;> simp [h0,h1,h2]

lemma z_spans {Z : Points 8} {q : ℝ} (h : AsZ Z q) : FullRank Z := by
  obtain ⟨Q,a,b,ba,bp,_,sq,e⟩ := h
  let r := Real.sqrt ((1-a^2)/2)
  have ap : 0 < a := bp.trans_le ba
  have rp : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos bp,sq_nonneg q])
  unfold FullRank
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  have vanish (p : E) (hp : p ∈ signedGroup ![(1-a^2)/2,(1-a^2)/2,a^2] 1) :
      ⟪p,Q x⟫ = 0 := by
    have he : p ∈ range (fun i => Q (Z i)) := by rw [e]; exact Or.inl hp
    obtain ⟨i,rfl⟩ := he
    rw [Q.inner_map_map]
    exact hx _ (Submodule.subset_span ⟨i,rfl⟩)
  change x = 0
  apply Q.injective
  rw [map_zero]
  apply quad_zero ap rp
  · apply vanish
    refine ⟨![1,1,1],?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [Sign]
    · norm_num [Fin.prod_univ_three]
    · intro i; fin_cases i <;> simp [xyz,r,Real.sqrt_sq ap.le]
  · apply vanish
    refine ⟨![-1,-1,1],?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [Sign]
    · norm_num [Fin.prod_univ_three]
    · intro i; fin_cases i <;> simp [xyz,r,Real.sqrt_sq ap.le]
  · apply vanish
    refine ⟨![1,-1,-1],?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [Sign]
    · norm_num [Fin.prod_univ_three]
    · intro i; fin_cases i <;> simp [xyz,r,Real.sqrt_sq ap.le]

end Sphere.Proofs.M582Work
