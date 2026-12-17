import SphereWork.M814.Arc

noncomputable section
namespace Sphere.Work.M814
open Sphere Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private def flipY (u : E) : E := xyz (u 0) (-u 1) (u 2)

private lemma flipY_inner (p q : E) : ⟪flipY p,flipY q⟫ = ⟪p,q⟫ := by
  simp [flipY,xyz,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three]

private lemma flipY_pair (x y : ℝ) : pairPoint x (-y) = flipY (pairPoint x y) := by
  ext i; fin_cases i <;> simp [flipY,pairPoint,xyz]

private lemma flipY_refl (u : E) :
    reflection mirrorNormal (flipY u) = flipY (reflection mirrorNormal u) := by
  ext i; fin_cases i <;>
    simp [reflection,flipY,mirrorNormal,xyz,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three]

private lemma neg_coords (v : ℝ) :
    pCoords (-v) 0 = ((pCoords v 0).1,-(pCoords v 0).2) ∧
    pCoords (-v) 1 = ((pCoords v 2).1,-(pCoords v 2).2) ∧
    pCoords (-v) 2 = ((pCoords v 1).1,-(pCoords v 1).2) := by
  have ct : Real.cos (theta (-v)) = Real.cos (theta v) := by
    simp [theta,Real.cos_add,Real.arctan_neg,mul_neg]
  have st : Real.sin (theta (-v)) = -Real.sin (theta v) := by
    simp [theta,Real.sin_add,Real.arctan_neg,mul_neg]
  obtain ⟨c,s,d,e⟩ := shifted_angles (theta v)
  obtain ⟨c',s',d',e'⟩ := shifted_angles (theta (-v))
  simp only [pCoords,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,one_mul,add_zero]
  simp only [theta] at c s d e c' s' d' e' ct st
  rw [c',s',d',e',c,s,d,e,ct,st]
  constructor
  · congr 1 <;> ring
  constructor <;> congr 1 <;> ring

private def remap : Fin 7 → Fin 7 := ![0,1,2,5,6,3,4]

private lemma arc_symm (v : ℝ) (i : Fin 7) :
    designArc (-v) i = flipY (designArc v (remap i)) := by
  let p (w : ℝ) (j : ℕ) := pairPoint (pCoords w j).1 (pCoords w j).2
  have eqp (j k : ℕ) (h : pCoords (-v) j = ((pCoords v k).1,-(pCoords v k).2)) :
      p (-v) j = flipY (p v k) := by
    unfold p
    rw [h]
    exact flipY_pair _ _
  obtain ⟨h₀,h₁,h₂⟩ := neg_coords v
  have e₀ := eqp 0 0 h₀
  have e₁ := eqp 1 2 h₁
  have e₂ := eqp 2 1 h₂
  fin_cases i
  · change xyz 1 0 0 = flipY (xyz 1 0 0)
    ext j; fin_cases j <;> simp [xyz,flipY]
  · exact e₀
  · change reflection _ (p (-v) 0) = flipY (reflection _ (p v 0))
    rw [e₀,flipY_refl]
  · exact e₁
  · change reflection _ (p (-v) 1) = flipY (reflection _ (p v 2))
    rw [e₁,flipY_refl]
  · exact e₂
  · change reflection _ (p (-v) 2) = flipY (reflection _ (p v 1))
    rw [e₂,flipY_refl]

lemma arc_energy_even (F : ℝ → ℝ) (v : ℝ) :
    Energy (dot F) (designArc (-v)) = Energy (dot F) (designArc v) := by
  unfold Energy dot
  rw [sum_pairs_7,sum_pairs_7]
  simp only [arc_symm,flipY_inner]
  norm_num [remap,real_inner_comm] <;> ring

end Sphere.Work.M814
