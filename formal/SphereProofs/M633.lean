import SphereTasks.Part6
import SphereWork.M633.Tree

namespace Sphere.Proofs

open Sphere Sphere.Tasks Sphere.Work.M633
open scoped RealInnerProductSpace BigOperators

noncomputable def aLinInv (t : ℝ) : ℝ :=
  (t - (-391 / 500 : ℝ)) / (1004001 / 1000000 : ℝ)

private lemma aLin_aLinInv (t : ℝ) : aLin (aLinInv t) = t := by
  unfold aLin aLinInv; ring

private lemma aLinInv_mem {t : ℝ} (hlo : -391 / 500 ≤ t) (hhi : t ≤ sevenCut) :
    ((0 : ℕ) : ℝ) / (1 : ℕ) ≤ aLinInv t ∧ aLinInv t ≤ ((0 + 1 : ℕ) : ℝ) / (1 : ℕ) := by
  unfold aLinInv sevenCut at *
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, div_one]
  constructor <;> linarith

private lemma certPoly_swap01 (u v t : ℝ) : certPoly (u, v, t) = certPoly (v, u, t) := by
  unfold certPoly
  simp only [triKernel_swap01]

private lemma certPoly_swap12 (u v t : ℝ) : certPoly (u, v, t) = certPoly (u, t, v) := by
  unfold certPoly
  simp only [triKernel_swap12]

private lemma certPoly_neg_of_sorted {a b c : ℝ}
    (ha : -391 / 500 ≤ a ∧ a ≤ sevenCut) (hb : -391 / 500 ≤ b ∧ b ≤ sevenCut)
    (hc : -391 / 500 ≤ c ∧ c ≤ sevenCut) (hab : a ≤ b) (hbc : b ≤ c)
    (hg : 0 ≤ 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) :
    certPoly (aLinInv a, aLinInv b, aLinInv c) < 0 := by
  let x : ℝ × ℝ × ℝ := (aLinInv a, aLinInv b, aLinInv c)
  have hx : InUBox 0 1 0 1 0 1 x := ⟨aLinInv_mem ha.1 ha.2, aLinInv_mem hb.1 hb.2, aLinInv_mem hc.1 hc.2⟩
  have ho01 : x.1 ≤ x.2.1 := by unfold x aLinInv; linarith
  have ho12 : x.2.1 ≤ x.2.2 := by unfold x aLinInv; linarith
  have hgram : 0 ≤ gramJ2R.v x := by
    rw [gramJ2R_v_eq, gram_symm_eq]
    dsimp only [x]
    rw [aLin_aLinInv, aLin_aLinInv, aLin_aLinInv]
    exact hg
  have hF := m633_tree_sound hx ho01 ho12 hgram
  rw [F_j2r_v_eq] at hF
  exact hF

section
attribute [local irreducible] certPoly gramJ2R F_j2r aLinInv

private lemma certPoly_neg_of_bounds {a b c : ℝ}
    (ha : -391 / 500 ≤ a ∧ a ≤ sevenCut) (hb : -391 / 500 ≤ b ∧ b ≤ sevenCut)
    (hc : -391 / 500 ≤ c ∧ c ≤ sevenCut)
    (hg : 0 ≤ 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) :
    certPoly (aLinInv a, aLinInv b, aLinInv c) < 0 := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact certPoly_neg_of_sorted ha hb hc hab hbc hg
    · rcases le_total a c with hac | hca
      · rw [certPoly_swap12]; exact certPoly_neg_of_sorted ha hc hb hac hcb (by convert hg using 1; ring)
      · rw [certPoly_swap12, certPoly_swap01]; exact certPoly_neg_of_sorted hc ha hb hca hab (by convert hg using 1; ring)
  · rcases le_total a c with hac | hca
    · rw [certPoly_swap01]; exact certPoly_neg_of_sorted hb ha hc hba hac (by convert hg using 1; ring)
    · rcases le_total b c with hbc | hcb
      · rw [certPoly_swap01, certPoly_swap12]; exact certPoly_neg_of_sorted hb hc ha hbc hca (by convert hg using 1; ring)
      · rw [certPoly_swap01, certPoly_swap12, certPoly_swap01]; exact certPoly_neg_of_sorted hc hb ha hcb hba (by convert hg using 1; ring)

end

private noncomputable def triSum (X : Points 7) (F : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    ∑ l ∈ Finset.univ.filter (fun l => j < l), F ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫

private lemma triSum_m602 (hM602 : M602) (X : Points 7) (hu : UnitPoints X)
    (k : ℕ) (p : ℝ → ℝ) (C : ℝ) (hk : 0 < k → C = 0) (w : ℝ) (hw : 0 ≤ w) :
    0 ≤ w * triSum X (triKernel 7 k p C) :=
  mul_nonneg hw (hM602 7 k X p C (by decide) hu hk)

private lemma triSum_add (X : Points 7) (F G : ℝ → ℝ → ℝ → ℝ) :
    triSum X (fun a b c => F a b c + G a b c) = triSum X F + triSum X G := by
  unfold triSum
  simp only [Finset.sum_add_distrib]

private lemma triSum_smul (X : Points 7) (w : ℝ) (F : ℝ → ℝ → ℝ → ℝ) :
    triSum X (fun a b c => w * F a b c) = w * triSum X F := by
  unfold triSum
  simp only [← Finset.mul_sum]

section
attribute [local irreducible] triSum triKernel pTerm hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv10 hv11 hv12 hv13 hv14

private lemma add_triSum_m602 {S : ℝ → ℝ → ℝ → ℝ} (hM602 : M602) (X : Points 7) (hu : UnitPoints X)
    (hS : 0 ≤ triSum X S) (k : ℕ) (p : ℝ → ℝ) (C : ℝ) (hk : 0 < k → C = 0) (w : ℝ) (hw : 0 ≤ w) :
    0 ≤ triSum X (fun a b c => S a b c + w * triKernel 7 k p C a b c) := by
  rw [triSum_add, triSum_smul]
  exact add_nonneg hS (triSum_m602 hM602 X hu k p C hk w hw)

private lemma certPoly_nonneg_of_m602 (hM602 : M602) (X : Points 7) (hu : UnitPoints X) :
    0 ≤ triSum X (fun a b c => certPoly (aLinInv a, aLinInv b, aLinInv c)) := by
  have heq : (fun a b c => certPoly (aLinInv a, aLinInv b, aLinInv c)) =
      fun a b c =>
        (((39792903 : ℚ) / 500000000) : ℝ) * triKernel 7 6 (pTerm hv0) ((0 : ℚ) : ℝ) a b c +
        (((20242407 : ℚ) / 1000000000) : ℝ) * triKernel 7 4 (pTerm hv1) ((0 : ℚ) : ℝ) a b c +
        (((3252431 : ℚ) / 1000000000) : ℝ) * triKernel 7 5 (pTerm hv2) ((0 : ℚ) : ℝ) a b c +
        (((83391 : ℚ) / 200000000) : ℝ) * triKernel 7 0 (pTerm hv3) (((3797737 : ℚ) / 125000000) : ℝ) a b c +
        (((54844083 : ℚ) / 500000000) : ℝ) * triKernel 7 1 (pTerm hv4) ((0 : ℚ) : ℝ) a b c +
        (((147609 : ℚ) / 500000000) : ℝ) * triKernel 7 1 (pTerm hv5) ((0 : ℚ) : ℝ) a b c +
        (((37298363 : ℚ) / 500000000) : ℝ) * triKernel 7 2 (pTerm hv6) ((0 : ℚ) : ℝ) a b c +
        (((68328371 : ℚ) / 500000000) : ℝ) * triKernel 7 3 (pTerm hv7) ((0 : ℚ) : ℝ) a b c +
        (((6409741 : ℚ) / 100000000) : ℝ) * triKernel 7 5 (pTerm hv8) ((0 : ℚ) : ℝ) a b c +
        (((12903219 : ℚ) / 200000000) : ℝ) * triKernel 7 1 (pTerm hv9) ((0 : ℚ) : ℝ) a b c +
        (((64676041 : ℚ) / 1000000000) : ℝ) * triKernel 7 2 (pTerm hv10) ((0 : ℚ) : ℝ) a b c +
        (((2320989 : ℚ) / 500000000) : ℝ) * triKernel 7 3 (pTerm hv11) ((0 : ℚ) : ℝ) a b c +
        (((303728649 : ℚ) / 1000000000) : ℝ) * triKernel 7 4 (pTerm hv12) ((0 : ℚ) : ℝ) a b c +
        (((49803731 : ℚ) / 1000000000) : ℝ) * triKernel 7 5 (pTerm hv13) ((0 : ℚ) : ℝ) a b c +
        (((23801647 : ℚ) / 1000000000) : ℝ) * triKernel 7 6 (pTerm hv14) ((0 : ℚ) : ℝ) a b c := by
    ext a b c; simp only [certPoly, aLin_aLinInv]
  rw [heq]
  have s0 : 0 ≤ triSum X (fun a b c => (((39792903 : ℚ) / 500000000) : ℝ) * triKernel 7 6 (pTerm hv0) ((0 : ℚ) : ℝ) a b c) := by
    rw [triSum_smul]; exact triSum_m602 hM602 X hu 6 _ _ (fun _ => Rat.cast_zero) _ (by norm_num)
  have s1 := add_triSum_m602 hM602 X hu s0 4 (pTerm hv1) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((20242407 : ℚ) / 1000000000) : ℝ) (by norm_num)
  have s2 := add_triSum_m602 hM602 X hu s1 5 (pTerm hv2) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((3252431 : ℚ) / 1000000000) : ℝ) (by norm_num)
  have s3 := add_triSum_m602 hM602 X hu s2 0 (pTerm hv3) (((3797737 : ℚ) / 125000000) : ℝ) (fun h => absurd h (by omega)) (((83391 : ℚ) / 200000000) : ℝ) (by norm_num)
  have s4 := add_triSum_m602 hM602 X hu s3 1 (pTerm hv4) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((54844083 : ℚ) / 500000000) : ℝ) (by norm_num)
  have s5 := add_triSum_m602 hM602 X hu s4 1 (pTerm hv5) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((147609 : ℚ) / 500000000) : ℝ) (by norm_num)
  have s6 := add_triSum_m602 hM602 X hu s5 2 (pTerm hv6) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((37298363 : ℚ) / 500000000) : ℝ) (by norm_num)
  have s7 := add_triSum_m602 hM602 X hu s6 3 (pTerm hv7) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((68328371 : ℚ) / 500000000) : ℝ) (by norm_num)
  have s8 := add_triSum_m602 hM602 X hu s7 5 (pTerm hv8) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((6409741 : ℚ) / 100000000) : ℝ) (by norm_num)
  have s9 := add_triSum_m602 hM602 X hu s8 1 (pTerm hv9) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((12903219 : ℚ) / 200000000) : ℝ) (by norm_num)
  have s10 := add_triSum_m602 hM602 X hu s9 2 (pTerm hv10) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((64676041 : ℚ) / 1000000000) : ℝ) (by norm_num)
  have s11 := add_triSum_m602 hM602 X hu s10 3 (pTerm hv11) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((2320989 : ℚ) / 500000000) : ℝ) (by norm_num)
  have s12 := add_triSum_m602 hM602 X hu s11 4 (pTerm hv12) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((303728649 : ℚ) / 1000000000) : ℝ) (by norm_num)
  have s13 := add_triSum_m602 hM602 X hu s12 5 (pTerm hv13) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((49803731 : ℚ) / 1000000000) : ℝ) (by norm_num)
  exact add_triSum_m602 hM602 X hu s13 6 (pTerm hv14) ((0 : ℚ) : ℝ) (fun _ => Rat.cast_zero) (((23801647 : ℚ) / 1000000000) : ℝ) (by norm_num)

end

private noncomputable def F_cert (a b c : ℝ) : ℝ := certPoly (aLinInv a, aLinInv b, aLinInv c)

private lemma F_cert_nonneg_of_m602 (hM602 : M602) (X : Points 7) (hu : UnitPoints X) :
    0 ≤ triSum X F_cert := certPoly_nonneg_of_m602 hM602 X hu

private lemma F_cert_neg_of_bounds {a b c : ℝ}
    (ha : -391 / 500 ≤ a ∧ a ≤ sevenCut) (hb : -391 / 500 ≤ b ∧ b ≤ sevenCut)
    (hc : -391 / 500 ≤ c ∧ c ≤ sevenCut)
    (hg : 0 ≤ 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) :
    F_cert a b c < 0 := certPoly_neg_of_bounds ha hb hc hg

section
attribute [local irreducible] F_cert certPoly gramJ2R F_j2r aLinInv triKernel pTerm hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv10 hv11 hv12 hv13 hv14

theorem verifiedM633 : M602 → M633 := by
  intro hM602 X hcfg hmax
  by_contra hnone
  push Not at hnone
  have hF_nonneg : 0 ≤ triSum X F_cert := F_cert_nonneg_of_m602 hM602 X hcfg.2
  have h_pt_neg : ∀ i j l : Fin 7, i < j → j < l →
      F_cert ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ < 0 := by
    intro i j l hij hjl
    have hil : i < l := hij.trans hjl
    have hg : 0 ≤ 1 - ⟪X i, X j⟫ ^ 2 - ⟪X i, X l⟫ ^ 2 - ⟪X j, X l⟫ ^ 2 +
        2 * ⟪X i, X j⟫ * ⟪X i, X l⟫ * ⟪X j, X l⟫ := by
      rw [← gram_symm_eq]
      exact gram_nonneg (X i) (X j) (X l) (hcfg.2 i) (hcfg.2 j) (hcfg.2 l)
    exact F_cert_neg_of_bounds ⟨hnone i j hij, hmax i j hij⟩
      ⟨hnone i l hil, hmax i l hil⟩ ⟨hnone j l hjl, hmax j l hjl⟩ hg
  have hF_neg : 0 < -triSum X F_cert := by
    unfold triSum
    have hneg_eq : -(∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ∑ l ∈ Finset.univ.filter (fun l => j < l), F_cert ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫) =
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ∑ l ∈ Finset.univ.filter (fun l => j < l), -F_cert ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ := by
      simp only [Finset.sum_neg_distrib]
    rw [hneg_eq]
    have hnn_term : ∀ i j l : Fin 7, i < j → j < l → 0 ≤ -F_cert ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ :=
      fun i j l hij hjl => neg_nonneg.mpr (h_pt_neg i j l hij hjl).le
    have h01 : (0 : Fin 7) < 1 := by decide
    have h12 : (1 : Fin 7) < 2 := by decide
    have h012 : 0 < -F_cert ⟪X 0, X 1⟫ ⟪X 0, X 2⟫ ⟪X 1, X 2⟫ := neg_pos.mpr (h_pt_neg 0 1 2 h01 h12)
    have hle1 : -F_cert ⟪X 0, X 1⟫ ⟪X 0, X 2⟫ ⟪X 1, X 2⟫ ≤
        ∑ l ∈ Finset.univ.filter (fun l => (1 : Fin 7) < l), -F_cert ⟪X 0, X 1⟫ ⟪X 0, X l⟫ ⟪X 1, X l⟫ :=
      Finset.single_le_sum (fun l hl => hnn_term 0 1 l h01 (Finset.mem_filter.mp hl).2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩)
    have hle2 : ∑ l ∈ Finset.univ.filter (fun l => (1 : Fin 7) < l), -F_cert ⟪X 0, X 1⟫ ⟪X 0, X l⟫ ⟪X 1, X l⟫ ≤
        ∑ j ∈ Finset.univ.filter (fun j => (0 : Fin 7) < j),
        ∑ l ∈ Finset.univ.filter (fun l => j < l), -F_cert ⟪X 0, X j⟫ ⟪X 0, X l⟫ ⟪X j, X l⟫ :=
      Finset.single_le_sum (fun j hj => Finset.sum_nonneg fun l hl =>
          hnn_term 0 j l (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩)
    have hle3 : ∑ j ∈ Finset.univ.filter (fun j => (0 : Fin 7) < j),
        ∑ l ∈ Finset.univ.filter (fun l => j < l), -F_cert ⟪X 0, X j⟫ ⟪X 0, X l⟫ ⟪X j, X l⟫ ≤
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ∑ l ∈ Finset.univ.filter (fun l => j < l), -F_cert ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun l hl =>
          hnn_term i j l (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2)
        (Finset.mem_univ _)
    linarith
  linarith

end

end Sphere.Proofs
