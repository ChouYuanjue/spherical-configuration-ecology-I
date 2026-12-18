import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! An odd-dimensional determinant shortcut for the second compression branch.
On a subspace of real 3×3 matrices containing only invertible nonzero members,
two independent matrices would yield a nonzero singular matrix by continuity. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open scoped Matrix

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

private lemma det_neg3 (A : Mat3) : Matrix.det (-A) = -Matrix.det A := by
  rw [show -A = (-1:ℝ) • A by simp,Matrix.det_smul]
  norm_num

private lemma span_of_opposite_determinants {U : Submodule ℝ Mat3}
    (hU : ∀ A ∈ U, A ≠ 0 → Matrix.det A ≠ 0)
    {A B : Mat3} (hA : A ∈ U) (hB : B ∈ U)
    (hAn : Matrix.det A < 0) (hBp : 0 < Matrix.det B) :
    B ∈ Submodule.span ℝ ({A} : Set Mat3) := by
  let T (t : ℝ) : Mat3 := (1-t) • A + t • B
  have T0 : T 0=A := by simp [T]
  have T1 : T 1=B := by simp [T]
  have hc : Continuous (fun t : ℝ => Matrix.det (T t)) := by
    simp only [T,Matrix.det_fin_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (Matrix.det (T 0)) (Matrix.det (T 1)) by
      rw [T0,T1]
      exact ⟨hAn.le,hBp.le⟩)
  have hm : T t ∈ U := U.add_mem (U.smul_mem _ hA) (U.smul_mem _ hB)
  have hT : T t=0 := by
    by_contra hne
    exact hU _ hm hne ht
  have htn : t≠0 := by
    intro h
    rw [h] at ht
    change Matrix.det (T 0)=0 at ht
    rw [T0] at ht
    exact hAn.ne ht
  have he : (1-t) • A + t • B = 0 := hT
  have hb : t • B = (-(1-t)) • A := by
    calc
      t • B = (1-t) • A + t • B - (1-t) • A := by abel
      _ = (-(1-t)) • A := by rw [he,zero_sub,neg_smul]
  let S := Submodule.span ℝ ({A} : Set Mat3)
  have haS : A ∈ S := Submodule.subset_span (Set.mem_singleton A)
  have hbS : t • B ∈ S := hb.symm ▸ S.smul_mem _ haS
  have hb' := S.smul_mem t⁻¹ hbS
  rwa [smul_smul, inv_mul_cancel₀ htn, one_smul] at hb'

lemma invertible_subspace_dim_le_one (U : Submodule ℝ Mat3)
    (hU : ∀ A ∈ U, A ≠ 0 → Matrix.det A ≠ 0) : Module.finrank ℝ U ≤ 1 := by
  by_cases hbot : U=⊥
  · subst U
    rw [finrank_bot] <;> decide
  have hn : ∃ A ∈ U, A ≠ 0 := by
    by_contra! h
    exact hbot ((Submodule.eq_bot_iff U).mpr (fun a ha => h a ha))
  obtain ⟨A,hA,hA0⟩ := hn
  have hAd := hU A hA hA0
  have Hex : ∃ C ∈ U, Matrix.det C < 0 := by
    rcases lt_or_gt_of_ne hAd with h | h
    · exact ⟨A,hA,h⟩
    · exact ⟨-A,U.neg_mem hA,by rw [det_neg3]; exact neg_neg_of_pos h⟩
  obtain ⟨C,hC,hCn⟩ := Hex
  let S := Submodule.span ℝ ({C} : Set Mat3)
  have hUS : U ≤ S := by
    intro B hB
    by_cases hB0 : B=0
    · rw [hB0]; exact S.zero_mem
    have hBd := hU B hB hB0
    rcases lt_or_gt_of_ne hBd with h | h
    · have hbpos : 0 < Matrix.det (-B) := by rw [det_neg3]; exact neg_pos.mpr h
      have hb := span_of_opposite_determinants hU hC (U.neg_mem hB) hCn hbpos
      simpa only [neg_neg] using S.neg_mem hb
    · exact span_of_opposite_determinants hU hC hB hCn h
  have hs : Module.finrank ℝ S ≤ 1 := by
    have hh := finrank_span_finset_le_card (R := ℝ) ({C} : Finset Mat3)
    change Module.finrank ℝ (Submodule.span ℝ (↑({C} : Finset Mat3) : Set Mat3)) ≤
      ({C} : Finset Mat3).card at hh
    have he : (↑({C} : Finset Mat3) : Set Mat3) = ({C} : Set Mat3) := by
      ext x
      simp
    rw [he,Finset.card_singleton] at hh
    exact hh
  exact (Submodule.finrank_mono hUS).trans hs

end Sphere.Proofs.M864Work
