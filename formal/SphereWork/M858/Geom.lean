import SphereWork.M858.CircleCap
import SphereWork.M858.Stress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Small-cap geometry consequences needed for M858. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

open Sphere.Proofs.M858Work.Cap

lemma inner_abs_lt_one (hM855 : M855) {X : Points 7} (hsmall : smallSeven X)
    {p q : Fin 7} (hpq : p ≠ q) : |⟪X p, X q⟫| < 1 := by
  have hge : (-499/500 : ℝ) < ⟪X p, X q⟫ := by
    apply (hM855 X hsmall).1
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact ⟨p, q, hlt, rfl⟩
    · exact ⟨q, p, hgt, (real_inner_comm _ _).symm⟩
  have hle : ⟪X p, X q⟫ ≤ sevenCut := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact hsmall.2.1 p q hlt
    · simpa [real_inner_comm] using hsmall.2.1 q p hgt
  have hseven : sevenCut < 1 := by unfold sevenCut; norm_num
  rw [abs_lt]
  constructor <;> linarith

lemma inner_sq_lt_one (hM855 : M855) {X : Points 7} (hsmall : smallSeven X)
    {p q : Fin 7} (hpq : p ≠ q) : ⟪X p, X q⟫ ^ 2 < 1 := by
  have h := inner_abs_lt_one hM855 hsmall hpq
  nlinarith [abs_nonneg ⟪X p, X q⟫, sq_abs ⟪X p, X q⟫]

/-- Six points distinct from a pole cannot all have the same absolute height
(with respect to that pole) under the seven-point cap. -/
lemma six_abs_height_impossible (hM855 : M855) {X : Points 7} (hsmall : smallSeven X)
    (i : Fin 7) {a : ℝ}
    (ha : ∀ p : Fin 7, p ≠ i → |⟪X p, X i⟫| = a) : False := by
  classical
  let e : Fin 6 ≃ {p : Fin 7 // p ≠ i} :=
    (Fintype.equivFinOfCardEq (α := {p : Fin 7 // p ≠ i}) (n := 6) (by
      rw [Fintype.card_subtype_compl (fun x : Fin 7 => x = i)]
      simp)).symm
  -- align the pole to the north pole
  obtain ⟨H, hH, hHi, hHlin⟩ := align_axis (X i) (hsmall.1.2 i)
  have hHinj : Function.Injective H := by
    intro x y hxy
    have hz : H (x - y) = 0 := by
      have hh := hHlin x y 1
      simp only [one_smul] at hh
      rw [hh, hxy, sub_self]
    have hn : ‖x - y‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← hH, hz]
      simp
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)]))
  let P : Points 6 := fun k => H (X (e k).val)
  have hPconf : Configuration P := by
    refine ⟨?_, ?_⟩
    · intro k l hkl
      apply e.injective
      apply Subtype.ext
      apply hsmall.1.1
      apply hHinj
      exact hkl
    · intro k
      have hn : ‖P k‖ ^ 2 = 1 := by
        change ‖H (X (e k).val)‖ ^ 2 = 1
        rw [← real_inner_self_eq_norm_sq, hH, real_inner_self_eq_norm_sq, hsmall.1.2]
        norm_num
      nlinarith [norm_nonneg (P k)]
  have hPmax : MaxLe P sevenCut := by
    intro k l hkl
    have hne : (e k).val ≠ (e l).val := by
      intro h
      apply ne_of_lt hkl
      apply e.injective
      exact Subtype.ext h
    change ⟪H (X (e k).val), H (X (e l).val)⟫ ≤ sevenCut
    rw [hH]
    exact (maxLe_ne hsmall.2.1 (e k).val (e l).val hne)
  -- height of P k is the inner product with the pole
  have hheight (k : Fin 6) : P k 2 = ⟪X (e k).val, X i⟫ := by
    change H (X (e k).val) 2 = _
    rw [← inner_north, ← hHi, hH]
  have habs (k : Fin 6) : |P k 2| = a := by
    rw [hheight]
    exact ha (e k).val (e k).property
  have ha_nonneg : 0 ≤ a := by
    rw [← habs 0]
    exact abs_nonneg _
  have ha_abs_lt : |a| < 1 := by
    have h0 : |P 0 2| < 1 := by
      rw [hheight]
      exact inner_abs_lt_one hM855 hsmall (e 0).property
    rw [← habs 0]
    simpa using h0
  have ha_sq : a ^ 2 < 1 := by
    nlinarith [abs_nonneg a, sq_abs a]
  -- horizontal complex coordinates and cyclic gaps
  let Z (k : Fin 6) : ℂ := horizontal (P k)
  have hZnorm (k : Fin 6) : ‖Z k‖ = Real.sqrt (1 - (P k 2) ^ 2) := by
    have hn : ‖P k‖ ^ 2 = 1 := by rw [hPconf.2 k]; norm_num
    exact horizontal_norm hn rfl
  have hZsq (k : Fin 6) : (P k 2) ^ 2 = a ^ 2 := by
    rw [← sq_abs, habs k]
  obtain ⟨σ, g, hg, hgs, hcos⟩ := cyclic_gaps (n := 5) (fun k => (Z k).arg)
    (fun _ => (Complex.neg_pi_lt_arg _).le) (fun _ => Complex.arg_le_pi _)
  -- some cyclic gap is at most 1/3
  have hsmallgap : ∃ k : Fin 6, g k ≤ 1/3 := by
    by_contra! hgt
    have hsum_lt : (∑ _ : Fin 6, (1/3 : ℝ)) < ∑ k, g k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hgt k)
    have hsum6 : (∑ _ : Fin 6, (1/3 : ℝ)) = 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [hsum6, hgs] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨k0, hk0⟩ := hsmallgap
  let k1 : Fin 6 := finRotate 6 k0
  have hkne : k0 ≠ k1 := by
    intro h
    have h' : finRotate 6 k0 = k0 := h.symm
    rw [finRotate_apply] at h'
    have hz := congrArg Fin.val h'
    rw [Fin.val_add] at hz
    simp at hz
    omega
  have hΔ : Real.cos (Real.pi * g k0) = Real.cos ((Z (σ k1)).arg - (Z (σ k0)).arg) := by
    simpa only [k1] using hcos k0
  have hcosge : (1/2 : ℝ) ≤ Real.cos (Real.pi * g k0) := by
    rw [hΔ]
    rw [← hΔ]
    have hg0 := hg k0
    have hpg : Real.pi * g k0 ≤ Real.pi / 3 := by nlinarith [Real.pi_pos]
    have hpg0 : 0 ≤ Real.pi * g k0 := mul_nonneg Real.pi_pos.le hg0
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi hpg0 (by linarith [Real.pi_pos]) hpg
    have hcos3 : Real.cos (Real.pi / 3) = 1/2 := by
      rw [show Real.pi / 3 = Real.pi / 2 - Real.pi / 6 by ring, Real.cos_pi_div_two_sub]
      norm_num [Real.sin_pi_div_six]
    rwa [hcos3] at hc
  -- inner product of the two selected points
  let p := (e (σ k0)).val
  let q := (e (σ k1)).val
  have hpqneq : p ≠ q := by
    intro h
    have h' : (e (σ k0)) = (e (σ k1)) := Subtype.ext h
    have h'' := e.injective h'
    exact hkne (σ.injective h'')
  have hinner_eq : ⟪P (σ k0), P (σ k1)⟫ =
      (P (σ k0) 2) * (P (σ k1) 2) +
        ‖Z (σ k0)‖ * ‖Z (σ k1)‖ * Real.cos ((Z (σ k1)).arg - (Z (σ k0)).arg) := by
    have hcoord : ⟪P (σ k0), P (σ k1)⟫ =
        P (σ k0) 0 * P (σ k1) 0 + P (σ k0) 1 * P (σ k1) 1 +
          P (σ k0) 2 * P (σ k1) 2 := coord_inner _ _
    rw [hcoord]
    have hzz : P (σ k0) 0 * P (σ k1) 0 + P (σ k0) 1 * P (σ k1) 1 =
        (Z (σ k0)).re * (Z (σ k1)).re + (Z (σ k0)).im * (Z (σ k1)).im := rfl
    rw [hzz, complex_dot]
    ring
  have hhor (k : Fin 6) : ‖Z k‖ ^ 2 = 1 - a ^ 2 := by
    rw [hZnorm, Real.sq_sqrt]
    · rw [← hZsq k]
    · have hn2 : ‖P k‖ ^ 2 = 1 := by rw [hPconf.2 k]; norm_num
      have hcoord := coord_inner (P k) (P k)
      rw [← real_inner_self_eq_norm_sq, hcoord] at hn2
      norm_num at hn2
      nlinarith [sq_nonneg (P k 0), sq_nonneg (P k 1), sq_nonneg (P k 2)]
  have hprod_norm : ‖Z (σ k0)‖ * ‖Z (σ k1)‖ = 1 - a ^ 2 := by
    have h1 : ‖Z (σ k0)‖ = Real.sqrt (1 - a ^ 2) := by
      rw [hZnorm, hZsq]
    have h2 : ‖Z (σ k1)‖ = Real.sqrt (1 - a ^ 2) := by
      rw [hZnorm, hZsq]
    rw [h1, h2, Real.mul_self_sqrt (by nlinarith)]
  have hprod_height : (P (σ k0) 2) * (P (σ k1) 2) ≥ -a ^ 2 := by
    have h1 : |P (σ k0) 2| = a := habs _
    have h2 : |P (σ k1) 2| = a := habs _
    nlinarith [abs_le.mp (le_of_eq h1), abs_le.mp (le_of_eq h2),
      neg_abs_le (P (σ k0) 2), neg_abs_le (P (σ k1) 2)]
  have hinner_ge : ⟪P (σ k0), P (σ k1)⟫ ≥ 1/2 - 3 * a ^ 2 / 2 := by
    rw [hinner_eq, hprod_norm]
    rw [show Real.cos ((Z (σ k1)).arg - (Z (σ k0)).arg) = Real.cos (Real.pi * g k0) from hΔ.symm]
    have hnonneg : 0 ≤ 1 - a ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcosge hnonneg
    nlinarith [hprod_height]
  have hle := maxLe_ne hPmax (σ k0) (σ k1) (fun h => hkne (σ.injective h))
  -- split on a ≤ sevenCut
  by_cases haq : a ≤ sevenCut
  · have hqpos : 0 < sevenCut := by unfold sevenCut; norm_num
    have hbound : (1/2 : ℝ) - 3 * sevenCut ^ 2 / 2 > sevenCut := by
      unfold sevenCut; norm_num
    have hsq : a ^ 2 ≤ sevenCut ^ 2 := by nlinarith [sq_nonneg a]
    nlinarith
  · have haq' : sevenCut < a := lt_of_not_ge haq
    -- then all heights are negative
    have hneg (k : Fin 6) : P k 2 = -a := by
      have h1 : |P k 2| = a := habs k
      by_cases hk : 0 ≤ P k 2
      · exfalso
        have hpos : P k 2 = a := by rwa [abs_of_nonneg hk] at h1
        have hgt : sevenCut < P k 2 := by rw [hpos]; exact haq'
        have hne : (e k).val ≠ i := (e k).property
        have hmax := maxLe_ne hsmall.2.1 (e k).val i hne
        have hh : P k 2 = ⟪X (e k).val, X i⟫ := hheight k
        linarith
      · have hneg' : P k 2 = -a := by
          rw [abs_of_neg (lt_of_not_ge hk)] at h1
          linarith
        exact hneg'
    have hprod : (P (σ k0) 2) * (P (σ k1) 2) = a ^ 2 := by
      rw [hneg, hneg]; ring
    have hinner_ge' : ⟪P (σ k0), P (σ k1)⟫ ≥ 1/2 := by
      rw [hinner_eq, hprod, hprod_norm]
      rw [show Real.cos ((Z (σ k1)).arg - (Z (σ k0)).arg) = Real.cos (Real.pi * g k0) from hΔ.symm]
      have hnonneg : 0 ≤ 1 - a ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hcosge hnonneg
      nlinarith
    have hqhalf : sevenCut < 1/2 := by unfold sevenCut; norm_num
    linarith

end Sphere.Proofs.M858Work
