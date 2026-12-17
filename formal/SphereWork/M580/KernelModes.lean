import SphereWork.M580.ModeAlgebra
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs.M580Work

open scoped BigOperators

noncomputable section

def modeKernel (A B : Profile) (k : SignGroup) (w : Profile × Profile) : Prop :=
  (∑ i : Fin 3, A i^2*w.1 i) = 0 ∧
  (∑ i : Fin 3, B i^2*w.2 i) = 0 ∧
  (∀ j : Fin 3, k = j.succ → A j*w.1 j = B j*w.2 j) ∧
  ∀ e : Fin 3, modeRows k w.1 w.2 e = 0

def trivialMode (x : ℝ) : Profile × Profile :=
  (![x,-x,0],![-x,x,0])

theorem trivial_mode_kernel {q a b p r : ℝ} (hd : ZData q a b p r) (w : Profile × Profile) :
    modeKernel ![p,p,a] ![r,r,b] 0 w ↔ ∃ x, w = trivialMode x := by
  constructor
  · rintro ⟨hu,hv,_,hr⟩
    have hu' : p^2*(w.1 0+w.1 1)+a^2*w.1 2 = 0 := by
      rw [Fin.sum_univ_three] at hu
      change p^2*w.1 0 + p^2*w.1 1 + a^2*w.1 2 = 0 at hu
      linear_combination hu
    have hv' : r^2*(w.2 0+w.2 1)+b^2*w.2 2 = 0 := by
      rw [Fin.sum_univ_three] at hv
      change r^2*w.2 0 + r^2*w.2 1 + b^2*w.2 2 = 0 at hv
      linear_combination hv
    obtain ⟨hz,hs,hv0⟩ := trivial_tangent_zero hd hu' hv' hr
    refine ⟨w.1 0,Prod.ext ?_ ?_⟩
    · funext i
      fin_cases i <;> simp [trivialMode,hz,hs]
    · funext i
      fin_cases i <;> simp [trivialMode,hv0,hz,hs]
  · rintro ⟨x,rfl⟩
    refine ⟨?_,?_,?_,(trivial_rows_iff _ _).mpr ?_⟩
    · simp [trivialMode,Fin.sum_univ_three] <;> ring
    · simp [trivialMode,Fin.sum_univ_three] <;> ring
    · intro j h
      exact (Fin.succ_ne_zero j h.symm).elim
    · intro i
      fin_cases i <;> simp [trivialMode]

private theorem coord_split (j i : Fin 3) :
    i = j ∨ i = nextCoord j ∨ i = prevCoord j := by
  fin_cases j <;> fin_cases i <;> norm_num [nextCoord,prevCoord]

private theorem next_ne (j : Fin 3) : nextCoord j ≠ j := by
  fin_cases j <;> norm_num [nextCoord]

private theorem prev_ne (j : Fin 3) : prevCoord j ≠ j := by
  fin_cases j <;> norm_num [prevCoord]

private theorem next_prev_ne (j : Fin 3) : nextCoord j ≠ prevCoord j := by
  fin_cases j <;> norm_num [nextCoord,prevCoord]

private theorem sum_relabel3 (f : Profile) (j : Fin 3) :
    (∑ i : Fin 3, f i) = f j+f (nextCoord j)+f (prevCoord j) := by
  fin_cases j <;> simp [Fin.sum_univ_three,nextCoord,prevCoord] <;> ring

/-- The single rotational parameter of a nontrivial character. -/
def rotationalMode (A : Profile) (j : Fin 3) (t : ℝ) : Profile × Profile :=
  (fun i =>
    if i = nextCoord j then A (prevCoord j)^2*t
    else if i = prevCoord j then -(A (nextCoord j)^2*t) else 0,
   fun i =>
    if i = nextCoord j then A (nextCoord j)^2*t
    else if i = prevCoord j then -(A (prevCoord j)^2*t) else 0)

theorem nontrivial_mode_kernel {A B : Profile} {q : ℝ}
    (hnonzero : ∀ i, A i ≠ 0) (hprod : ∀ i, A i*B i = q)
    (j : Fin 3) (hneq : A j ≠ B j) (w : Profile × Profile) :
    modeKernel A B j.succ w ↔ ∃ t, w = rotationalMode A j t := by
  let m := nextCoord j
  let n := prevCoord j
  have hmj : m ≠ j := next_ne j
  have hnj : n ≠ j := prev_ne j
  have hmn : m ≠ n := next_prev_ne j
  have hjm := hmj.symm
  have hjn := hnj.symm
  have hnm := hmn.symm
  constructor
  · rintro ⟨hu,_,hc,hr⟩
    obtain ⟨huj,hvj,hnv,hnu⟩ := nontrivial_centered_zero hneq (hc j rfl) hr
    let t := w.1 m/(A n)^2
    have hAn : (A n)^2 ≠ 0 := pow_ne_zero _ (hnonzero n)
    have hm : A n^2*t = w.1 m := by
      change A n^2*(w.1 m/(A n)^2) = w.1 m
      rw [mul_comm,div_mul_cancel₀ _ hAn]
    have hU : A m^2*w.1 m + A n^2*w.1 n = 0 := by
      rw [sum_relabel3 (fun i => A i^2*w.1 i) j] at hu
      simpa [huj,m,n] using hu
    have hN : A n^2*(w.1 n+A m^2*t) = 0 := by
      linear_combination hU + A m^2*hm
    have hn : w.1 n = -(A m^2*t) := by
      have hz := (mul_eq_zero.mp hN).resolve_left hAn
      linarith only [hz]
    have hvm : w.2 m = A m^2*t := by
      change w.1 n = -w.2 m at hnu
      linarith only [hnu,hn]
    have hvn : w.2 n = -(A n^2*t) := by
      change w.2 n = -w.1 m at hnv
      linarith only [hnv,hm]
    refine ⟨t,Prod.ext ?_ ?_⟩
    · funext i
      rcases coord_split j i with e|e|e <;> rw [e]
      · simp [rotationalMode,m,n,hjm,hjn,huj]
      · simp [rotationalMode,m,n,hm]
      · simp [rotationalMode,m,n,hnm,hn]
    · funext i
      rcases coord_split j i with e|e|e <;> rw [e]
      · simp [rotationalMode,m,n,hjm,hjn,hvj]
      · simp [rotationalMode,m,n,hvm]
      · simp [rotationalMode,m,n,hnm,hvn]
  · rintro ⟨t,rfl⟩
    have hPm : B m^2*A m^2 = q^2 := by rw [mul_comm,← mul_pow,hprod]
    have hPn : B n^2*A n^2 = q^2 := by rw [mul_comm,← mul_pow,hprod]
    refine ⟨?_,?_,?_,(nontrivial_rows_iff j _ _).mpr ?_⟩
    · rw [sum_relabel3 (fun i => A i^2*(rotationalMode A j t).1 i) j]
      simp [rotationalMode,m,n,hjm,hjn,hnm] <;> ring
    · rw [sum_relabel3 (fun i => B i^2*(rotationalMode A j t).2 i) j]
      simp [rotationalMode,m,n,hjm,hjn,hnm]
      linear_combination t*hPm-t*hPn
    · intro i hi
      have e : i=j := Fin.succ_inj.mp hi.symm
      subst i
      simp [rotationalMode,m,n,hjm,hjn]
    · simp [rotationalMode,m,n,hjm,hjn,hnm] <;> ring

end

end Sphere.Proofs.M580Work
