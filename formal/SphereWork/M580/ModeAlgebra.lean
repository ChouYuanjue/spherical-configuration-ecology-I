import SphereWork.M580.Signs
import SphereWork.M580.Parameters
import Mathlib.Tactic.LinearCombination

namespace Sphere.Proofs.M580Work

open scoped BigOperators

noncomputable section

abbrev Profile := Fin 3 → ℝ

def nextCoord (j : Fin 3) : Fin 3 := (![1,2,0] : Fin 3 → Fin 3) j
def prevCoord (j : Fin 3) : Fin 3 := (![2,0,1] : Fin 3 → Fin 3) j

/-- The edge derivative in one character, after division by the common product q. -/
def modeRows (k : SignGroup) (u v : Profile) (e : Fin 3) : ℝ :=
  ∑ i : Fin 3, (if i = e then (-1:ℝ) else 1) * (u i +chi k e.succ*v i)

theorem trivial_rows_iff (u v : Profile) :
    (∀ e, modeRows 0 u v e = 0) ↔ ∀ i, v i = -u i := by
  constructor
  · intro h i
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    fin_cases i <;> norm_num [modeRows,chi,Fin.sum_univ_three] at h0 h1 h2 ⊢ <;>
      linarith only [h0,h1,h2]
  · intro h e
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    fin_cases e <;> norm_num [modeRows,chi,Fin.sum_univ_three,h0,h1,h2]

/-- The three contact equations of character j are equivalent to these three pairings. -/
theorem nontrivial_rows_iff (j : Fin 3) (u v : Profile) :
    (∀ e, modeRows j.succ u v e = 0) ↔
      u j = v j ∧ u (nextCoord j) + v (prevCoord j) = u j ∧
        u (prevCoord j) + v (nextCoord j) = u j := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    fin_cases j <;> norm_num [modeRows,chi,nextCoord,prevCoord,Fin.sum_univ_three] at h0 h1 h2 ⊢
    all_goals
      exact ⟨by linarith only [h0,h1,h2], by linarith only [h0,h1,h2],
        by linarith only [h0,h1,h2]⟩
  · rintro ⟨h0,h1,h2⟩ e
    fin_cases j <;> fin_cases e <;>
      norm_num [modeRows,chi,nextCoord,prevCoord,Fin.sum_univ_three] at h0 h1 h2 ⊢ <;>
      linarith only [h0,h1,h2]

/-- Centering kills the longitudinal part of a nontrivial contact-kernel mode. -/
theorem nontrivial_centered_zero {j : Fin 3} {A B u v : Profile}
    (hne : A j ≠ B j) (hcenter : A j*u j = B j*v j)
    (hrow : ∀ e, modeRows j.succ u v e = 0) :
    u j = 0 ∧ v j = 0 ∧
      v (prevCoord j) = -u (nextCoord j) ∧
      u (prevCoord j) = -v (nextCoord j) := by
  obtain ⟨he,hf,hg⟩ := (nontrivial_rows_iff j u v).mp hrow
  rw [← he] at hcenter
  have hprod : (A j-B j)*u j = 0 := by linear_combination hcenter
  have hz : u j = 0 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨hz, he.symm.trans hz, by linarith only [hf,hz], by linarith only [hg,hz]⟩

/-- The trivial centered contact-kernel mode is the azimuthal coordinate. -/
theorem trivial_tangent_zero {q a b p r : ℝ} (hd : ZData q a b p r)
    {u v : Profile} (hu : p^2*(u 0+u 1)+a^2*u 2 = 0)
    (hv : r^2*(v 0+v 1)+b^2*v 2 = 0)
    (hrow : ∀ e, modeRows 0 u v e = 0) :
    u 2 = 0 ∧ u 1 = -u 0 ∧ ∀ i, v i = -u i := by
  have hsg := (trivial_rows_iff u v).mp hrow
  have hV : r^2*(u 0+u 1)+b^2*u 2 = 0 := by
    rw [hsg 0,hsg 1,hsg 2] at hv
    linear_combination -hv
  have hdet : p^2*b^2-r^2*a^2 = (b^2-a^2)/2 := by
    rw [hd.psq,hd.rsq]
    ring
  have hnonzero : p^2*b^2-r^2*a^2 ≠ 0 := by
    rw [hdet]
    intro he
    have he' : b^2 = a^2 := by linarith
    exact hd.anu (((sq_eq_sq₀ hd.bpos.le hd.apos.le).mp he').symm)
  have hprod : (p^2*b^2-r^2*a^2)*u 2 = 0 := by
    linear_combination p^2*hV - r^2*hu
  have h2 : u 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hnonzero
  have hlin : p^2*(u 0+u 1) = 0 := by simpa only [h2,mul_zero,add_zero] using hu
  have h01 : u 0+u 1 = 0 := (mul_eq_zero.mp hlin).resolve_left (pow_ne_zero _ hd.ppos.ne')
  exact ⟨h2,by linarith only [h01],hsg⟩

end

end Sphere.Proofs.M580Work
