import SphereWork.M580.Signs
import SphereWork.M580.Parameters
import Mathlib.Logic.Equiv.Fin.Basic

namespace Sphere.Proofs.M580Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

def topIndex (h : SignGroup) : Fin 8 :=
  finSumFinEquiv (Sum.inl h : Sum SignGroup SignGroup)

def botIndex (h : SignGroup) : Fin 8 :=
  finSumFinEquiv (Sum.inr h : Sum SignGroup SignGroup)

def physicalPoint (u : Fin 3 → ℝ) (h : SignGroup) : E :=
  WithLp.toLp 2 (fun i => coordSign h i*u i)

def canonicalPoints (u v : Fin 3 → ℝ) : Points 8 := fun i =>
  Sum.elim (physicalPoint u) (fun h => -(physicalPoint v h))
    ((finSumFinEquiv : Sum SignGroup SignGroup ≃ Fin 8).symm i)

@[simp] theorem physicalPoint_apply (u : Fin 3 → ℝ) (h : SignGroup) (i : Fin 3) :
    physicalPoint u h i = coordSign h i*u i := rfl

@[simp] theorem canonical_top (u v : Fin 3 → ℝ) (h : SignGroup) :
    canonicalPoints u v (topIndex h) = physicalPoint u h := by
  simp [canonicalPoints,topIndex]

@[simp] theorem canonical_bot (u v : Fin 3 → ℝ) (h : SignGroup) :
    canonicalPoints u v (botIndex h) = -(physicalPoint v h) := by
  simp [canonicalPoints,botIndex]

theorem top_lt_bot (h g : SignGroup) : topIndex h < botIndex g := by
  rw [topIndex,botIndex,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
  change h.val < 4+g.val
  omega

theorem index_dichotomy (i : Fin 8) :
    (∃ h, i = topIndex h) ∨ (∃ h, i = botIndex h) := by
  let e : Sum SignGroup SignGroup ≃ Fin 8 := finSumFinEquiv
  have he := e.apply_symm_apply i
  rcases h : e.symm i with k|k
  · left
    exact ⟨k, by simpa only [h,topIndex,e] using he.symm⟩
  · right
    exact ⟨k, by simpa only [h,botIndex,e] using he.symm⟩

theorem shift_eq_zero_iff (h g : SignGroup) : shift h g = 0 ↔ h = g := by
  fin_cases h <;> fin_cases g <;> norm_num [shift]

theorem coordSign_mul (i : Fin 3) (h g : SignGroup) :
    coordSign (shift h g) i = coordSign h i * coordSign g i :=
  chi_mul i.succ h g

theorem signSum (h : SignGroup) :
    (∑ i : Fin 3, coordSign h i) = if h = 0 then 3 else -1 := by
  fin_cases h <;> norm_num [coordSign,chi,Fin.sum_univ_three]

theorem innerCoords (x y : E) : ⟪x,y⟫ = ∑ i : Fin 3, x i*y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

theorem physicalInner (u v : Fin 3 → ℝ) (h g : SignGroup) :
    ⟪physicalPoint u h,physicalPoint v g⟫ =
      ∑ i : Fin 3, (u i*v i)*coordSign (shift h g) i := by
  rw [innerCoords]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [physicalPoint_apply,physicalPoint_apply,coordSign_mul]
  ring

theorem crossInner (u v : Fin 3 → ℝ) (h g : SignGroup) :
    ⟪canonicalPoints u v (topIndex h),canonicalPoints u v (botIndex g)⟫ =
      -(∑ i : Fin 3, (u i*v i)*coordSign (shift h g) i) := by
  rw [canonical_top,canonical_bot,inner_neg_right,physicalInner]

theorem crossContact {q : ℝ} {u v : Fin 3 → ℝ} (hq : 0 < q)
    (hprod : ∀ i, u i*v i = q) (h g : SignGroup) :
    ⟪canonicalPoints u v (topIndex h),canonicalPoints u v (botIndex g)⟫ = q ↔ h ≠ g := by
  rw [crossInner]
  simp_rw [hprod]
  rw [← Finset.mul_sum, signSum]
  by_cases he : h = g
  · rw [if_pos ((shift_eq_zero_iff h g).mpr he)]
    constructor
    · intro heq
      linarith
    · intro hf
      exact (hf he).elim
  · rw [if_neg (fun hs => he ((shift_eq_zero_iff h g).mp hs))]
    simp [he]

theorem physicalInner_lt {q : ℝ} {u : Fin 3 → ℝ} (hq : (8:ℝ)/25 < q)
    (hu : ∀ i, u i^2 < 3/5) (hnorm : u 0^2+u 1^2+u 2^2 = 1)
    {h g : SignGroup} (he : h ≠ g) : ⟪physicalPoint u h,physicalPoint u g⟫ < q := by
  rw [physicalInner]
  have bound (z : SignGroup) (hz : z ≠ 0) :
      (∑ i : Fin 3, (u i*u i)*coordSign z i) < q := by
    have h0 := hu 0
    have h1 := hu 1
    have h2 := hu 2
    fin_cases z
    · exact (hz rfl).elim
    all_goals
      norm_num [coordSign,chi,Fin.sum_univ_three] <;>
        nlinarith only [hq,h0,h1,h2,hnorm]
  exact bound _ (fun e => he ((shift_eq_zero_iff h g).mp e))

end

end Sphere.Proofs.M580Work
