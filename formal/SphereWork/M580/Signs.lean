import SphereTasks.Part5
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Sphere.Proofs.M580Work

open scoped BigOperators Matrix

noncomputable section

abbrev SignGroup := Fin 4

/-- A group element numbered i+1 fixes coordinate i and flips the other two. -/
def shift (h g : SignGroup) : SignGroup :=
  (![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] :
    SignGroup → SignGroup → SignGroup) h g

/-- The trivial character, followed by the three coordinate signs. -/
def chi (k h : SignGroup) : ℝ :=
  (![![1,1,1,1],![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]] :
    SignGroup → SignGroup → ℝ) k h

def coordSign (h : SignGroup) (i : Fin 3) : ℝ :=
  chi i.succ h

theorem shift_comm (h g : SignGroup) : shift h g = shift g h := by
  fin_cases h <;> fin_cases g <;> rfl

theorem shift_cancel (h g : SignGroup) : shift (shift h g) g = h := by
  fin_cases h <;> fin_cases g <;> rfl

theorem chi_mul (k h g : SignGroup) : chi k (shift h g) = chi k h * chi k g := by
  fin_cases k <;> fin_cases h <;> fin_cases g <;> norm_num [chi,shift]

theorem coordSign_sq (h : SignGroup) (i : Fin 3) : coordSign h i ^ 2 = 1 := by
  fin_cases h <;> fin_cases i <;> norm_num [coordSign,chi]

theorem coordSign_prod (h : SignGroup) :
    coordSign h 0 * coordSign h 1 * coordSign h 2 = 1 := by
  fin_cases h <;> norm_num [coordSign,chi]

theorem coordSign_atShift (i j : Fin 3) :
    coordSign j.succ i = if i = j then 1 else -1 := by
  fin_cases i <;> fin_cases j <;> norm_num [coordSign,chi]

theorem chi_orth (k l : SignGroup) :
    (∑ h : SignGroup, chi k h * chi l h) = if k = l then 4 else 0 := by
  fin_cases k <;> fin_cases l <;> norm_num [chi,Fin.sum_univ_four]

def coeff (f : SignGroup → ℝ) (k : SignGroup) : ℝ :=
  (1/4) * ∑ h : SignGroup, chi k h * f h

def assemble (f : SignGroup → ℝ) (h : SignGroup) : ℝ :=
  ∑ k : SignGroup, chi k h * f k

theorem coeff_assemble (f : SignGroup → ℝ) : coeff (assemble f) = f := by
  funext k
  fin_cases k <;> simp [coeff,assemble,chi,Fin.sum_univ_four] <;> ring

theorem assemble_coeff (f : SignGroup → ℝ) : assemble (coeff f) = f := by
  funext h
  fin_cases h <;> simp [coeff,assemble,chi,Fin.sum_univ_four] <;> ring

theorem coeff_shift (f : SignGroup → ℝ) (k g : SignGroup) :
    coeff (fun h => f (shift h g)) k = chi k g * coeff f k := by
  fin_cases k <;> fin_cases g <;> simp [coeff,chi,shift,Fin.sum_univ_four] <;> ring

theorem centered_fourier (f : SignGroup → ℝ) (k : SignGroup) :
    (∑ h : SignGroup, chi k h * f h) = 4*coeff f k := by
  unfold coeff
  ring

def coeffLinear : (SignGroup → ℝ) →ₗ[ℝ] (SignGroup → ℝ) where
  toFun := coeff
  map_add' f g := by
    funext k
    fin_cases k <;> simp [coeff,chi,Fin.sum_univ_four] <;> ring
  map_smul' r f := by
    funext k
    fin_cases k <;> simp [coeff,chi,Fin.sum_univ_four] <;> ring

def coeffEquiv : (SignGroup → ℝ) ≃ₗ[ℝ] (SignGroup → ℝ) :=
  LinearEquiv.ofBijective coeffLinear ⟨
    fun f g e => by
      have h := congrArg assemble e
      exact (assemble_coeff f).symm.trans (h.trans (assemble_coeff g)),
    fun g => ⟨assemble g, coeff_assemble g⟩⟩

end

end Sphere.Proofs.M580Work
