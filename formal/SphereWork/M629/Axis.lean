import SphereWork.M629.Plane
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Sphere.Proofs.M629Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def coordBasis (j : Fin 3) : E := xyz
  (if j = 0 then 1 else 0) (if j = 1 then 1 else 0) (if j = 2 then 1 else 0)

lemma coordBasis_apply (j i : Fin 3) : coordBasis j i = if i = j then 1 else 0 := by
  fin_cases j <;> fin_cases i <;> rfl

lemma coord_expand (x : E) : (∑ j, x j • coordBasis j) = x := by
  ext i
  simp [coordBasis_apply]

def coordMatrix (f : O) : Mat3 := fun i j => f (coordBasis j) i

lemma coordMatrix_action (f : O) (x : E) : coordMatrix f *ᵥ (fun i => x i) =
    (fun i => f x i) := by
  ext i
  calc
    _ = ∑ j, x j * f (coordBasis j) i := by
      simp only [Matrix.mulVec, dotProduct, coordMatrix, mul_comm]
    _ = f (∑ j, x j • coordBasis j) i := by simp
    _ = _ := by rw [coord_expand]

lemma coordMatrix_orthogonal (f : O) : (coordMatrix f)ᵀ * coordMatrix f = 1 := by
  ext i j
  have hs : ∑ k, f (coordBasis i) k * f (coordBasis j) k = if i = j then 1 else 0 := by
    have h0 : ⟪coordBasis i, coordBasis j⟫ = if i = j then 1 else 0 := by
      rw [coord_inner]
      fin_cases i <;> fin_cases j <;> norm_num [coordBasis_apply]
    have hh := (LinearIsometry.inner_map_map f.toLinearIsometry (coordBasis i) (coordBasis j)).trans h0
    change ⟪f (coordBasis i),f (coordBasis j)⟫ = (if i = j then 1 else 0) at hh
    rw [coord_inner] at hh
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero,add_zero]
    change f (coordBasis i) 0 * f (coordBasis j) 0 +
      (f (coordBasis i) 1 * f (coordBasis j) 1 + f (coordBasis i) 2 * f (coordBasis j) 2) = _
    simpa only [add_assoc] using hh
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, coordMatrix, Matrix.one_apply] using hs

lemma coord_det_sign (f : O) : Sign (coordMatrix f).det := by
  have hs : (coordMatrix f).det ^ 2 = 1 := by
    have h := congrArg Matrix.det (coordMatrix_orthogonal f)
    simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,sq] using h
  unfold Sign
  have hz : ((coordMatrix f).det-1)*((coordMatrix f).det+1)=0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linarith only [h])

/-- Every real orthogonal 3-by-3 matrix has its determinant as an eigenvalue. -/
lemma det_signed_shift (A : Mat3) (ho : Aᵀ*A = 1) :
    (A-A.det • (1:Mat3)).det = 0 := by
  let s := A.det
  have hd : s * s = 1 := by
    have h := congrArg Matrix.det ho
    simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,s] using h
  have hl : ((1:Mat3) - s • Aᵀ) * A = A - s • (1:Mat3) := by
    rw [sub_mul,one_mul,Matrix.smul_mul,ho]
  have hr : ((1:Mat3) - s • Aᵀ) = (-s) • (Aᵀ - s • (1:Mat3)) := by
    rw [smul_sub,smul_smul]
    have hneg : -s*s = -1 := by rw [neg_mul,hd]
    rw [hneg,neg_one_smul,neg_smul,sub_neg_eq_add,add_comm,sub_eq_add_neg]
  have ht : (Aᵀ - s • (1:Mat3)).det = (A - s • (1:Mat3)).det := by
    rw [← Matrix.det_transpose (A-s • (1:Mat3)), Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one]
  have hf : (-s)^3 * s = -1 := by
    calc
      _ = -(s*s)^2 := by ring
      _ = _ := by rw [hd]; norm_num
  have hm := congrArg Matrix.det hl
  rw [Matrix.det_mul, hr, Matrix.det_smul, Fintype.card_fin, ht] at hm
  change (((-s)^3) * (A - s • (1:Mat3)).det) * s = (A - s • (1:Mat3)).det at hm
  have hneg : (((-s)^3) * (A - s • (1:Mat3)).det) * s =
      -(A - s • (1:Mat3)).det := by
    calc
      _ = ((-s)^3*s) * (A - s • (1:Mat3)).det := by ring
      _ = _ := by rw [hf,neg_one_mul]
  rw [hneg] at hm
  linarith only [hm]

lemma signed_axis (f : O) : ∃ u : E, ‖u‖ = 1 ∧ f u = (coordMatrix f).det • u := by
  let A := coordMatrix f
  let s := A.det
  obtain ⟨v,hv,hA⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr
    (det_signed_shift A (coordMatrix_orthogonal f))
  let x : E := xyz (v 0) (v 1) (v 2)
  have hx (i : Fin 3) : x i = v i := by fin_cases i <;> rfl
  have hx0 : x ≠ 0 := by
    intro hn
    apply hv
    funext i
    rw [← hx,hn]
    rfl
  have hAx : A *ᵥ v = s • v := by
    change (A - s • (1:Mat3)) *ᵥ v = 0 at hA
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at hA
    exact sub_eq_zero.mp hA
  have hfx : f x = s • x := by
    have hy := coordMatrix_action f x
    change A *ᵥ (fun i => x i) = (fun i => f x i) at hy
    simp only [hx] at hy
    rw [hAx] at hy
    ext i
    simpa [Pi.smul_apply, hx] using (congrFun hy i).symm
  refine ⟨‖x‖⁻¹ • x, unit_rescale x hx0, ?_⟩
  rw [map_smul,hfx,smul_comm]


lemma axis_to_north (u : E) (hu : ‖u‖ = 1) : ∃ Q : O, Q u = north := by
  obtain ⟨H,hH,hHu,hsub⟩ := align_axis u hu
  have hnorm (x : E) : ‖H x‖ = ‖x‖ := by
    have sq : ‖H x‖^2 = ‖x‖^2 := by rw [← real_inner_self_eq_norm_sq, hH, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg x,norm_nonneg (H x)]
  have hzero : H 0 = 0 := by simp [← norm_eq_zero,hnorm]
  have hadd (x y : E) : H (x+y) = H x + H y := by
    simpa [neg_smul,one_smul,sub_neg_eq_add] using hsub x y (-1)
  have hsmul (t : ℝ) (x : E) : H (t • x) = t • H x := by
    simpa [hzero,neg_smul,zero_sub] using hsub 0 x (-t)
  let lin : E →ₗ[ℝ] E := {toFun := H, map_add' := hadd, map_smul' := hsmul}
  let L : E →ₗᵢ[ℝ] E := ⟨lin,hnorm⟩
  exact ⟨L.toLinearIsometryEquiv rfl,by simpa [L,lin] using hHu⟩

lemma coordMatrix_mul (f g : O) : coordMatrix (f*g) = coordMatrix f * coordMatrix g := by
  ext i j
  have ha := congrFun (coordMatrix_action f (g (coordBasis j))) i
  change (coordMatrix f *ᵥ fun k => g (coordBasis j) k) i =
    f (g (coordBasis j)) i at ha
  simpa only [coordMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    LinearIsometryEquiv.coe_mul, Function.comp_apply] using ha.symm

lemma coordMatrix_one : coordMatrix (1 : O) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact coordBasis_apply j i

lemma coord_det_conj (R f : O) :
    (coordMatrix (R * f * R⁻¹)).det = (coordMatrix f).det := by
  have hi : (coordMatrix (R⁻¹)).det * (coordMatrix R).det = 1 := by
    rw [← Matrix.det_mul,← coordMatrix_mul,inv_mul_cancel,coordMatrix_one,Matrix.det_one]
  rw [coordMatrix_mul,coordMatrix_mul,Matrix.det_mul,Matrix.det_mul]
  calc
    _ = (coordMatrix f).det * ((coordMatrix (R⁻¹)).det * (coordMatrix R).det) := by ring
    _ = _ := by rw [hi,mul_one]

end Sphere.Proofs.M629Work
