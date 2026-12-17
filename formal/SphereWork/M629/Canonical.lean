import SphereWork.M629.Axis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace Sphere.Proofs.M629Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

def rotC (z : ℂ) (s : ℝ) (x : E) : E :=
  xyz (z * horizontal x).re (z * horizontal x).im (s * x 2)

lemma horizontal_rotC (z : ℂ) (s : ℝ) (x : E) :
    horizontal (rotC z s x) = z * horizontal x := by
  apply Complex.ext <;> rfl

lemma height_rotC (z : ℂ) (s : ℝ) (x : E) : rotC z s x 2 = s*x 2 := rfl

lemma rotC_mul (z w : ℂ) (s t : ℝ) (x : E) :
    rotC z s (rotC w t x) = rotC (z*w) (s*t) x := by
  unfold rotC
  change xyz (z * horizontal (rotC w t x)).re (z * horizontal (rotC w t x)).im
      (s * rotC w t x 2) = _
  rw [horizontal_rotC,height_rotC]
  simp only [mul_assoc]

lemma rotC_one (x : E) : rotC 1 1 x = x := by
  ext i
  fin_cases i <;> simp [rotC,horizontal,xyz]

lemma rotC_pow (F : O) (z : ℂ) (s : ℝ) (hs : ∀ x, F x = rotC z s x) (n : ℕ) (x : E) :
    (F^n) x = rotC (z^n) (s^n) x := by
  induction n with
  | zero => simpa using (rotC_one x).symm
  | succ n hn =>
    rw [pow_succ' F, pow_succ' z,pow_succ' s]
    change F ((F^n) x) = _
    rw [hn,hs,rotC_mul]

lemma axis_classification (f : O) : ∃ Q : O, ∃ z : ℂ, ∃ s : ℝ, ‖z‖ = 1 ∧ Sign s ∧
    ∀ x, (Q * f * Q⁻¹) x = rotC z s x := by
  classical
  obtain ⟨u,hu,huF⟩ := signed_axis f
  obtain ⟨Q,hQu⟩ := axis_to_north u hu
  let F := Q * f * Q⁻¹
  let A := coordMatrix F
  let s := (coordMatrix f).det
  have hs : Sign s := coord_det_sign f
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
  have hdet : A.det = s := coord_det_conj Q f
  have hn : F north = s • north := by
    change Q (f (Q.symm north)) = s • north
    rw [← hQu,Q.symm_apply_apply,huF,map_smul]
  have hn2 : coordBasis (2:Fin 3) = north := by
    ext i
    fin_cases i <;> rfl
  have hc (i : Fin 3) : A i 2 = if i = 2 then s else 0 := by
    change F (coordBasis 2) i = _
    rw [hn2,hn]
    fin_cases i <;> simp [north,xyz]
  have horth : Aᵀ * A = 1 := coordMatrix_orthogonal F
  have hr (j : Fin 3) (hj : j ≠ 2) : A 2 j = 0 := by
    have h := congrArg (fun a : Mat3 => a 2 j) horth
    have hz : s * A 2 j = 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        hc,hj.symm,Fin.sum_univ_succ] using h
    exact (mul_eq_zero.mp hz).resolve_left hs0
  let a := A 0 0
  let b := A 1 0
  let c := A 0 1
  let d := A 1 1
  have hn1 : a^2+b^2=1 := by
    have h := congrArg (fun a : Mat3 => a 0 0) horth
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_succ,hr,a,b,pow_two] using h
  have hdot : a*c+b*d=0 := by
    have h := congrArg (fun a : Mat3 => a 0 1) horth
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_succ,hr,a,b,c,d] using h
  have hds : s*(a*d-b*c) = s := by
    rw [Matrix.det_fin_three] at hdet
    simpa [hc,hr,a,b,c,d,mul_comm,mul_left_comm,mul_assoc,mul_sub] using hdet
  have hd : a*d-b*c=1 := mul_left_cancel₀ hs0 (hds.trans (mul_one s).symm)
  have hcb : c = -b := by linear_combination a*hdot - b*hd - c*hn1
  have hda : d = a := by linear_combination b*hdot + a*hd - d*hn1
  let z : ℂ := ⟨a,b⟩
  have hz : ‖z‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change a*a+b*b=1
    simpa [pow_two] using hn1
  refine ⟨Q,z,s,by nlinarith [norm_nonneg z],hs,?_⟩
  intro x
  change F x = rotC z s x
  have hh (i : Fin 3) := (congrFun (coordMatrix_action F x) i).symm
  have hf0 : F x 0 = a*x 0+c*x 1 := by
    have hi := hh 0
    change F x 0 = (A *ᵥ fun j => x j) 0 at hi
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hc,a,c] using hi
  have hf1 : F x 1 = b*x 0+d*x 1 := by
    have hi := hh 1
    change F x 1 = (A *ᵥ fun j => x j) 1 at hi
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hc,b,d] using hi
  have hf2 : F x 2 = s*x 2 := by
    have hi := hh 2
    change F x 2 = (A *ᵥ fun j => x j) 2 at hi
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hc,hr] using hi
  ext i
  fin_cases i
  · change F x 0 = a*x 0-b*x 1
    rw [hf0,hcb]
    ring
  · change F x 1 = a*x 1+b*x 0
    rw [hf1,hda]
    ring
  · exact hf2

lemma rotC_parameters_of_power_eq_one (F : O) (z : ℂ) (s : ℝ)
    (hf : ∀ x, F x = rotC z s x) (p : ℕ) (hpow : F^p = 1) :
    z^p = 1 ∧ s^p = 1 := by
  have hh (x : E) : x = rotC (z^p) (s^p) x := by
    simpa [hpow] using rotC_pow F z s hf p x
  constructor
  · have hx : horizontal (coordBasis (0:Fin 3)) = (1:ℂ) := Complex.ext rfl rfl
    have he := congrArg horizontal (hh (coordBasis 0))
    rw [horizontal_rotC,hx,mul_one] at he
    exact he.symm
  · have hn : north 2 = 1 := rfl
    have he := congrArg (fun x : E => x 2) (hh north)
    rw [height_rotC,hn,mul_one] at he
    exact he.symm

end Sphere.Proofs.M629Work
