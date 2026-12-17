import SphereWork.M571.Squares

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M571
open Sphere Sphere.Tasks

private def diagonalMap (x : E) : E := xyz ((x 0-x 1)/Real.sqrt 2) ((x 0+x 1)/Real.sqrt 2) (x 2)
private def diagonalLin : E →ₗ[ℝ] E where
  toFun := diagonalMap
  map_add' := by
    intro x y;ext i;fin_cases i <;> simp [diagonalMap,xyz,PiLp.add_apply] <;> ring
  map_smul' := by
    intro a x;ext i;fin_cases i <;> simp [diagonalMap,xyz,PiLp.smul_apply] <;> ring
private lemma general_inner (a b : E) : ⟪a,b⟫ = a 0*b 0+a 1*b 1+a 2*b 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three];simp only [RCLike.inner_apply,conj_trivial];ring

private def diagonalIso : O :=
  let m : E →ₗᵢ[ℝ] E := ⟨diagonalLin,by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,general_inner,general_inner]
    change (diagonalMap x) 0*(diagonalMap x) 0+(diagonalMap x) 1*(diagonalMap x) 1+
      (diagonalMap x) 2*(diagonalMap x) 2 = _
    simp only [diagonalMap,xyz,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    field_simp
    nlinarith only [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]⟩
  m.toLinearIsometryEquiv rfl

lemma cube_shape : shape (sqmodel 0)=shape cubeRep := by
  symm
  let σ : Fin 8 → Fin 8 := ![0,7,5,2,6,1,3,4]
  have hbij : Function.Bijective σ := by decide
  refine (shape_eq_iff _ _).mpr ⟨diagonalIso,Equiv.ofBijective σ hbij,?_⟩
  have hval : rad / Real.sqrt 2 = z0 := by
    unfold rad z0; rw [Real.sqrt_div (by norm_num)]
    field_simp
  intro i
  change cubeRep i = diagonalMap (sqmodel 0 (σ i))
  ext k;fin_cases i <;> fin_cases k <;> simp [cubeRep,cubeSigns,sqmodel,diagonalMap,xyz,σ,PiLp.smul_apply,z0] <;>
    first | exact hval.symm | simpa [z0,neg_div] using congrArg Neg.neg hval.symm | ring_nf at hval ⊢ <;> linarith

end Sphere.Work.M571
