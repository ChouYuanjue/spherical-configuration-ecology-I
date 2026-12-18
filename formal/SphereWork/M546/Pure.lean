import SphereWork.M546.EvalRawC

namespace Sphere.Work.M546

open Sphere Sphere.Tasks Sphere.Work.M546.Reused
open scoped BigOperators RealInnerProductSpace
noncomputable section

def factor (s : ℝ) : ℝ := Real.exp (s*codeQ)

lemma atom_affine (s t : ℝ) : softExp s t = factor s*scaledAtom s t - 1/s := by
  unfold softExp factor scaledAtom
  calc
    _ = Real.exp (s*t)/s - 1/s := by ring
    _ = _ := by
      rw [show s*t = s*codeQ+s*(t-codeQ) by ring, Real.exp_add]
      ring

lemma energy_affine (s : ℝ) (P : Points 8) :
    Energy (dot (softExp s)) P = factor s*Energy (dot (scaledAtom s)) P - 28/s := by
  unfold Energy dot
  simp only [atom_affine, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h : (∑ i : Fin 8, ∑ _j ∈ Finset.univ.filter (fun j => i < j), (1:ℝ)/s) = 28/s := by
    rw [sum_pairs_8]
    ring
  rw [h]

lemma soft_deriv2 (s cu cv b c : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => Energy (dot (softExp s))
      (inHalf codeQ (cu*t) (cv*t) (b*t+c*t^2))) 0 =
      factor s * (curveEnergyJet s cu cv b c).c2 := by
  obtain ⟨J,h2,_⟩ := curveEnergyJet_sound s cu cv b c
  let K := Jet4.congr (fun t => energy_affine s (inHalf codeQ (cu*t) (cv*t) (b*t+c*t^2)))
    ((J.smul (factor s)).sub (Jet4.const (28/s)))
  rw [K.eq_iteratedDeriv_two]
  simp only [K,Jet4.congr,Jet4.smul,Jet4.sub,Jet4.const,h2,sub_zero]

lemma soft_deriv4 (s cu cv b c : ℝ) :
    iteratedDeriv 4 (fun t : ℝ => Energy (dot (softExp s))
      (inHalf codeQ (cu*t) (cv*t) (b*t+c*t^2))) 0 =
      factor s * (curveEnergyJet s cu cv b c).c4 := by
  obtain ⟨J,_,h4⟩ := curveEnergyJet_sound s cu cv b c
  let K := Jet4.congr (fun t => energy_affine s (inHalf codeQ (cu*t) (cv*t) (b*t+c*t^2)))
    ((J.smul (factor s)).sub (Jet4.const (28/s)))
  rw [K.eq_iteratedDeriv_four]
  simp only [K,Jet4.congr,Jet4.smul,Jet4.sub,Jet4.const,h4,sub_zero]

lemma height_base (s : ℝ) (hs : s ≠ 0) :
    heightCoef (softExp s) codeQ = factor s*rawH2 s := by
  simp only [heightCoef,cfLine,id_eq,Pi.zero_apply,one_mul,zero_mul,zero_add,add_zero]
  have h := soft_deriv2 s 1 0 0 0
  simp only [one_mul,zero_mul,zero_add,add_zero] at h
  rw [h,eval_height_c2 s hs]
  norm_num [Nat.factorial]
  ring

private lemma u4 (s : ℝ) (hs : s ≠ 0) :
    cfLine 4 (softExp s) codeQ id (0 : ℝ → ℝ) (0 : ℝ → ℝ) = factor s*rawU s := by
  simp only [cfLine,id_eq,Pi.zero_apply,one_mul,zero_mul,zero_add,add_zero]
  have h := soft_deriv4 s 1 0 0 0
  simp only [one_mul,zero_mul,zero_add,add_zero] at h
  rw [h,eval_height_c4 s hs]
  norm_num [Nat.factorial]
  ring

private lemma p4 (s : ℝ) (hs : s ≠ 0) :
    cfLine 4 (softExp s) codeQ id id (0 : ℝ → ℝ) = factor s*rawP4 s := by
  simp only [cfLine,id_eq,Pi.zero_apply,one_mul,zero_mul,zero_add,add_zero]
  have h := soft_deriv4 s 1 1 0 0
  simp only [one_mul,zero_mul,zero_add,add_zero] at h
  rw [h,eval_p4_c4 s hs]
  norm_num [Nat.factorial]
  ring

private lemma d2 (s : ℝ) (hs : s ≠ 0) :
    cfLine 2 (softExp s) codeQ (0 : ℝ → ℝ) (0 : ℝ → ℝ) id = factor s*rawD s := by
  simp only [cfLine,id_eq,Pi.zero_apply,one_mul,zero_mul,zero_add,add_zero]
  have h := soft_deriv2 s 0 0 1 0
  simp only [one_mul,zero_mul,zero_add,add_zero] at h
  rw [h,eval_d2_c2 s hs]
  norm_num [Nat.factorial]
  ring

private lemma plus4 (s : ℝ) (hs : s ≠ 0) :
    cfLine 4 (softExp s) codeQ id id (fun t => t^2) = factor s*rawPlus4 s := by
  simp only [cfLine,id_eq,Pi.zero_apply,one_mul,zero_mul,zero_add,add_zero]
  have h := soft_deriv4 s 1 1 0 1
  simp only [one_mul,zero_mul,zero_add,add_zero] at h
  rw [h,eval_plus4_c4 s hs]
  norm_num [Nat.factorial]
  ring

private lemma minus4 (s : ℝ) (hs : s ≠ 0) :
    cfLine 4 (softExp s) codeQ id id (fun t => -t^2) = factor s*rawMinus4 s := by
  simp only [cfLine,id_eq,Pi.zero_apply,one_mul,zero_mul,zero_add,add_zero,neg_mul]
  have h := soft_deriv4 s 1 1 0 (-1)
  simp only [one_mul,zero_mul,zero_add,add_zero,neg_mul] at h
  rw [h,eval_minus4_c4 s hs]
  norm_num [Nat.factorial]
  ring

-- Same polynomial identity as formal/SphereWork/M547/MixC.lean (ChouYuanjue).
lemma c_eq (s : ℝ) : rawC s = (rawPlus4 s - rawMinus4 s) / 2 := by
  unfold rawC rawC_0 rawC_1 rawPlus4 rawPlus4_0 rawPlus4_1 rawPlus4_2
    rawMinus4 rawMinus4_0 rawMinus4_1 rawMinus4_2
  ring

def rQuartic (s : ℝ) : ℝ := rawP4 s-2*rawU s-(rawC s)^2/(4*rawD s)
def pureA (s : ℝ) : ℝ := factor s*(2*rawU s+rQuartic s)/16
def pureB (s : ℝ) : ℝ := factor s*(12*rawU s-2*rQuartic s)/16

lemma quartic_eq (s : ℝ) (hs : s ≠ 0) (hd : rawD s ≠ 0) :
    (quarticData (softExp s)).1 = pureA s ∧
      (quarticData (softExp s)).2 = pureB s := by
  have hf : factor s ≠ 0 := Real.exp_ne_zero _
  unfold quarticData pureA pureB rQuartic
  dsimp only
  rw [u4 s hs,p4 s hs,d2 s hs,plus4 s hs,minus4 s hs,c_eq]
  constructor <;> field_simp [hf, hd] <;> ring

end
end Sphere.Work.M546
