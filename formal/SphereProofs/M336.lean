import SphereTasks.Part3
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Proofs
open Sphere.Tasks

namespace M336Aux

lemma sort_three (f : Fin 3 → ℝ) : ∃ π : Equiv.Perm (Fin 3), Antitone (f ∘ π) := by
  have step : ∃ π : Equiv.Perm (Fin 3), f (π 1) ≤ f (π 0) := by
    rcases le_total (f 1) (f 0) with h|h
    · exact ⟨Equiv.refl _,h⟩
    · exact ⟨Equiv.swap 0 1,by simpa using h⟩
  obtain ⟨π,hπ⟩ := step
  rcases le_total (f (π 2)) (f (π 1)) with h|h
  · refine ⟨π,Fin.antitone_iff_succ_le.mpr ?_⟩
    intro i
    fin_cases i
    · exact hπ
    · exact h
  rcases le_total (f (π 2)) (f (π 0)) with k|k
  · refine ⟨(Equiv.swap 1 2).trans π,Fin.antitone_iff_succ_le.mpr ?_⟩
    intro i
    fin_cases i
    · exact k
    · exact h
  · refine ⟨((Equiv.swap 1 2).trans (Equiv.swap 0 2)).trans π,
      Fin.antitone_iff_succ_le.mpr ?_⟩
    intro i
    fin_cases i
    · exact k
    · exact hπ

lemma relabel (Y : Points 4) (σ : Equiv.Perm (Fin 4)) :
    center4 (Y ∘ σ) = center4 Y := by
  simp only [center4,Function.comp_apply,Equiv.sum_comp]

lemma column (Y : Points 4) (σ : Equiv.Perm (Fin 4)) (a b : Fin 3) (s : ℝ)
    (h : ∀ j, signs4 (σ j) a = s * signs4 j b) :
    axis4 (Y ∘ σ.symm) a = s • axis4 Y b := by
  unfold axis4
  rw [← Equiv.sum_comp σ (fun j => signs4 j a • (Y ∘ σ.symm) j),
    smul_comm s,Finset.smul_sum]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,h,mul_smul,Finset.smul_sum]

-- Every permutation of the axes fixes the all-plus row and permutes the
-- three remaining rows according to their unique positive coordinate.
lemma reorder (Y : Points 4) : ∃ σ : Equiv.Perm (Fin 4), Antitone (aLen (Y ∘ σ)) := by
  obtain ⟨π,hπ⟩ := sort_three (aLen Y)
  let σ : Equiv.Perm (Fin 4) := Equiv.Perm.decomposeFin.symm (0,π.symm)
  have he (j : Fin 3) (a : Fin 3) : signs4 j.succ a = if j = a then 1 else -1 := by
    fin_cases j <;> fin_cases a <;> norm_num [signs4]
  have h0 (a : Fin 3) : signs4 0 a = 1 := by fin_cases a <;> rfl
  have hs (a : Fin 3) (j : Fin 4) : signs4 (σ j) a = 1 * signs4 j (π a) := by
    cases j using Fin.cases with
    | zero => simp [σ,h0]
    | succ j => simp [σ,he,Equiv.symm_apply_eq]
  have eq : aLen (Y ∘ σ.symm) = aLen Y ∘ π := by
    funext a
    rw [aLen,column Y σ a (π a) 1 (hs a),one_smul]
    rfl
  exact ⟨σ.symm,eq.symm ▸ hπ⟩

-- The four even sign changes are precisely the translations of the sign rows.
lemma change_signs (Y : Points 4) (ha : Antitone (aLen Y)) :
    ∃ σ : Equiv.Perm (Fin 4), sorted4 (Y ∘ σ) := by
  have hf (σ : Equiv.Perm (Fin 4)) (l : Fin 4)
      (hs : ∀ a j, signs4 (σ j) a = signs4 l a * signs4 j a)
      (h0 : 0 ≤ signs4 l 0 * beta4 Y 0) (h2 : 0 ≤ signs4 l 2 * beta4 Y 2) :
      sorted4 (Y ∘ σ.symm) := by
    have hu (a : Fin 3) : ‖signs4 l a‖ = 1 := by
      fin_cases l <;> fin_cases a <;> norm_num [signs4]
    have hn : aLen (Y ∘ σ.symm) = aLen Y := by
      funext a
      rw [aLen,column Y σ a a _ (hs a),norm_smul,hu,one_mul]
      rfl
    refine ⟨hn.symm ▸ ha,?_,?_⟩
    · rw [beta4,relabel,column Y σ 0 0 _ (hs 0),real_inner_smul_right]
      exact h0
    · rw [beta4,relabel,column Y σ 2 2 _ (hs 2),real_inner_smul_right]
      exact h2
  rcases le_total 0 (beta4 Y 0) with h0|h0 <;> rcases le_total 0 (beta4 Y 2) with h2|h2
  · exact ⟨(Equiv.refl _).symm,hf (Equiv.refl _) 0 (by
      intro a j; fin_cases a <;> simp [signs4]) (by simpa [signs4]) (by simpa [signs4])⟩
  · let σ := (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3)
    exact ⟨σ.symm,hf σ 1 (by
      intro a j; fin_cases a <;> fin_cases j <;> norm_num [σ,Equiv.swap_apply_def,signs4])
      (by simpa [signs4]) (by simpa [signs4])⟩
  · let σ := (Equiv.swap (0 : Fin 4) 3).trans (Equiv.swap 1 2)
    exact ⟨σ.symm,hf σ 3 (by
      intro a j; fin_cases a <;> fin_cases j <;> norm_num [σ,Equiv.swap_apply_def,signs4])
      (by simpa [signs4]) (by simpa [signs4])⟩
  · let σ := (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)
    exact ⟨σ.symm,hf σ 2 (by
      intro a j; fin_cases a <;> fin_cases j <;> norm_num [σ,Equiv.swap_apply_def,signs4])
      (by simpa [signs4]) (by simpa [signs4])⟩

lemma arrange (Y : Points 4) : ∃ σ : Equiv.Perm (Fin 4), sorted4 (Y ∘ σ) := by
  obtain ⟨π,ha⟩ := reorder Y
  obtain ⟨τ,hs⟩ := change_signs (Y ∘ π) ha
  exact ⟨τ.trans π,hs⟩

lemma choose_layer (I : Finset (Fin 8)) (hi : I.card = 4) (X : Points 8) :
    ∃ e : Fin 4 ≃ ↥I, ∃ Y : Points 4,
      (∀ i, Y i = Real.sqrt 3 • X (e i)) ∧ sorted4 Y ∧
      center4 Y = (1/4 : ℝ) • Real.sqrt 3 • ∑ i ∈ I, X i := by
  let e : Fin 4 ≃ ↥I := Fintype.equivOfCardEq (by simp [hi])
  let W : Points 4 := fun i => Real.sqrt 3 • X (e i)
  obtain ⟨σ,hs⟩ := arrange W
  refine ⟨σ.trans e,W ∘ σ,fun _ => rfl,hs,?_⟩
  rw [relabel,center4]
  simp only [W,← Finset.smul_sum]
  rw [Equiv.sum_comp e (fun i : ↥I => X i),Finset.sum_coe_sort]

lemma join (I : Finset (Fin 8)) (e : Fin 4 ≃ ↥I) (f : Fin 4 ≃ ↥(Iᶜ)) :
    ∃ σ : Equiv.Perm (Fin 8), (∀ i, σ (Fin.castAdd 4 i) = (e i).val) ∧
      ∀ i, σ (Fin.natAdd 4 i) = (f i).val := by
  let j : ↥(Iᶜ) ≃ {i // i ∉ I} :=
    Equiv.subtypeEquivRight fun i => Finset.mem_compl
  let σ := finSumFinEquiv.symm.trans ((Equiv.sumCongr e (f.trans j)).trans
    (Equiv.sumCompl fun i => i ∈ I))
  refine ⟨σ,?_,?_⟩
  · intro i
    dsimp only [σ,Equiv.trans_apply]
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  · intro i
    dsimp only [σ,Equiv.trans_apply]
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl

lemma exchange {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hl : normalizedFour X Y Z h) : normalizedFour X Z Y h := by
  obtain ⟨⟨σ,hy,hz⟩,hh,hc⟩ := hl
  let ρ : Equiv.Perm (Fin 8) :=
    (finSumFinEquiv (m := 4) (n := 4)).symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  refine ⟨⟨ρ.trans σ,?_,?_⟩,by rwa [hc,norm_neg],by rw [hc,neg_neg]⟩
  · intro i
    dsimp only [ρ,Equiv.trans_apply]
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact hz i
  · intro i
    dsimp only [ρ,Equiv.trans_apply]
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact hy i

end M336Aux

open M336Aux in
theorem verifiedM336 (hM307 : M307) (hM335 : M335) : M336 := by
  intro X h hx hb
  obtain ⟨I,hI,hi⟩ := hb.1
  have hc := (Finset.mem_powersetCard.mp hI).2
  obtain ⟨e,Y,hy,sy,cy⟩ := choose_layer I hc X
  obtain ⟨f,Z,hz,sz,cz⟩ := choose_layer (Iᶜ) (by simp [Finset.card_compl,hc]) X
  obtain ⟨σ,he,hf⟩ := join I e f
  have hl : normalizedFour X Y Z h := by
    refine ⟨⟨σ,fun i => by rw [hy,he],fun i => by rw [hz,hf]⟩,?_,?_⟩
    · rw [cy,norm_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),mul_pow,mul_pow,
        Real.sq_sqrt (by norm_num),← hi,fourHeight]
      ring
    · have hh : ∑ i ∈ Iᶜ, X i = - ∑ i ∈ I, X i :=
        eq_neg_of_add_eq_zero_left ((Finset.sum_compl_add_sum I X).trans hx.1.2.1)
      rw [cy,cz,hh,smul_neg,smul_neg]
  rcases le_total (betaSum Y) (betaSum Z) with hle|hle
  · exact ⟨Y,Z,⟨hx,hb,hl,sy,sz⟩,hle⟩
  · exact ⟨Z,Y,⟨hx,hb,exchange hl,sz,sy⟩,hle⟩

end Sphere.Proofs
