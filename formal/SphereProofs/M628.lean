import SphereTasks.Part6

namespace Sphere.Proofs
open Sphere Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M628Work

private def expSumZ : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 1
  | n + 1, num, den => (n + 1 : ℤ) * den * expSumZ n num den + num ^ (n + 1)

private def expUpperZ (n : ℕ) (num den : ℤ) : ℤ :=
  expSumZ n num den * ((n + 1 : ℤ) * (n + 1) * den) + num ^ (n + 1) * (n + 2)

private lemma expSumZ_div_eq :
    ∀ (n : ℕ) (num : ℤ) {den : ℤ}, 0 < den →
      ((expSumZ n num den : ℤ) : ℝ) / ((Nat.factorial n : ℝ) * (den : ℝ) ^ n) =
        ∑ j ∈ Finset.range (n + 1), ((num : ℝ) / (den : ℝ)) ^ j / (Nat.factorial j : ℝ)
  | 0, num, den, _ => by simp [expSumZ]
  | n + 1, num, den, hden => by
      have ih := expSumZ_div_eq n num hden
      have hden' : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
      rw [Finset.sum_range_succ, ← ih, div_pow]
      simp only [expSumZ, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp

private lemma exp_le_of_expUpperZ (n : ℕ) {num den cNum cDen : ℤ}
    (hnum : 0 ≤ num) (hlen : num ≤ den) (hden : 0 < den) (hcDen : 0 < cDen)
    (hle : expUpperZ n num den * cDen ≤
      cNum * ((Nat.factorial (n + 1) : ℤ) * (n + 1 : ℤ) * den ^ (n + 1))) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ (cNum : ℝ) / (cDen : ℝ) := by
  have hy0 : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) :=
    div_nonneg (by exact_mod_cast hnum) (by exact_mod_cast hden.le)
  have hy1 : (num : ℝ) / (den : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hden)]
    exact_mod_cast hlen
  have hub := Real.exp_bound' hy0 hy1 (n := n + 1) (Nat.succ_pos n)
  have hsum := expSumZ_div_eq n num hden
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  have hcDen_r : (0 : ℝ) < cDen := by exact_mod_cast hcDen
  have hD_pos : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (den : ℝ) ^ (n + 1) := by
    positivity
  have hrhs_eq :
      (∑ j ∈ Finset.range (n + 1), ((num : ℝ) / (den : ℝ)) ^ j / (Nat.factorial j : ℝ)) +
        ((num : ℝ) / (den : ℝ)) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) + 1) /
          (((Nat.factorial (n + 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        (expUpperZ n num den : ℝ) /
          ((Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (den : ℝ) ^ (n + 1)) := by
    have hden_ne : (den : ℝ) ≠ 0 := hden_r.ne'
    rw [← hsum, div_pow]
    simp only [expUpperZ, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    field_simp
    ring
  have hle_r : (expUpperZ n num den : ℝ) * (cDen : ℝ) ≤
      (cNum : ℝ) * ((Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (den : ℝ) ^ (n + 1)) := by
    exact_mod_cast hle
  have hdiv_le : (expUpperZ n num den : ℝ) /
        ((Nat.factorial (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) * (den : ℝ) ^ (n + 1)) ≤
      (cNum : ℝ) / (cDen : ℝ) :=
    (div_le_div_iff₀ hD_pos hcDen_r).mpr hle_r
  linarith only [hub, hrhs_eq, hdiv_le]

private lemma exp_neg_le_of_expSumZ (n : ℕ) {num den cNum cDen : ℤ}
    (hnum : 0 ≤ num) (hden : 0 < den) (hcNum : 0 < cNum) (hcDen : 0 < cDen)
    (hle : (Nat.factorial n : ℤ) * den ^ n * cDen ≤ cNum * expSumZ n num den) :
    Real.exp (-((num : ℝ) / (den : ℝ))) ≤ (cNum : ℝ) / (cDen : ℝ) := by
  have hy0 : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) :=
    div_nonneg (by exact_mod_cast hnum) (by exact_mod_cast hden.le)
  have hsum := Real.sum_le_exp_of_nonneg hy0 (n + 1)
  rw [← expSumZ_div_eq n num hden] at hsum
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  have hcNum_r : (0 : ℝ) < cNum := by exact_mod_cast hcNum
  have hcDen_r : (0 : ℝ) < cDen := by exact_mod_cast hcDen
  have hD0_pos : (0 : ℝ) < (Nat.factorial n : ℝ) * (den : ℝ) ^ n := by positivity
  have hle_r : (Nat.factorial n : ℝ) * (den : ℝ) ^ n * (cDen : ℝ) ≤
      (cNum : ℝ) * (expSumZ n num den : ℝ) := by
    exact_mod_cast hle
  have hmul : (1 : ℝ) ≤ ((cNum : ℝ) / (cDen : ℝ)) *
      ((expSumZ n num den : ℝ) / ((Nat.factorial n : ℝ) * (den : ℝ) ^ n)) := by
    calc (1 : ℝ) = ((Nat.factorial n : ℝ) * (den : ℝ) ^ n * (cDen : ℝ)) /
          ((Nat.factorial n : ℝ) * (den : ℝ) ^ n * (cDen : ℝ)) :=
          (div_self (mul_pos hD0_pos hcDen_r).ne').symm
      _ ≤ ((cNum : ℝ) * (expSumZ n num den : ℝ)) /
          ((Nat.factorial n : ℝ) * (den : ℝ) ^ n * (cDen : ℝ)) :=
          div_le_div_of_nonneg_right hle_r (mul_pos hD0_pos hcDen_r).le
      _ = ((cNum : ℝ) / (cDen : ℝ)) *
          ((expSumZ n num den : ℝ) / ((Nat.factorial n : ℝ) * (den : ℝ) ^ n)) := by
          have hd : (den : ℝ) ≠ 0 := hden_r.ne'
          have hc : (cDen : ℝ) ≠ 0 := hcDen_r.ne'
          field_simp
  have hmul2 : (1 : ℝ) ≤ ((cNum : ℝ) / (cDen : ℝ)) * Real.exp ((num : ℝ) / (den : ℝ)) :=
    hmul.trans (mul_le_mul_of_nonneg_left hsum (div_nonneg hcNum_r.le hcDen_r.le))
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hmul2]

private def ptsZ : Fin 7 → Fin 3 → ℤ
  | 0 => ![0, 0, 1]
  | 1 => ![73290922756380000000000000, 0, -86571101603795850657923239]
  | 2 => ![-6675639477338000000000000, 216858988206000000000000, -8884720243696017603433383]
  | 3 => ![-5247493938956000000000000, 6010817732462000000000000, 1816693877387021216852431]
  | 4 => ![49574867093050000000000000, -62521554666630000000000000, 18166938773870123561030703]
  | 5 => ![49574867093050000000000000, 62521554666630000000000000, 18166938773870123561030703]
  | 6 => ![-108112453408660000000000000, -125640468958200000000000000, 31315424944809757384224411]

private def denZ : Fin 7 → ℤ
  | 0 => 1
  | 1 => 113428898396204149342076761
  | 2 => 11115279756303982396566617
  | 3 => 8183306122612978783147569
  | 4 => 81833061226129876438969297
  | 5 => 81833061226129876438969297
  | 6 => 168684575055190242615775589

private def dotZ (i j : Fin 7) : ℤ :=
  ptsZ i 0 * ptsZ j 0 + ptsZ i 1 * ptsZ j 1 + ptsZ i 2 * ptsZ j 2

private def ubNum : Fin 7 → Fin 7 → ℤ
  | 0, 1 => -7632190987
  | 0, 2 => -7993249327
  | 0, 3 => 2219999901
  | 0, 4 => 2219999900
  | 0, 5 => 2219999900
  | 0, 6 => 1856448638
  | 1, 2 => 2219999900
  | 1, 3 => -5837677265
  | 1, 4 => 2219999901
  | 1, 5 => 2219999901
  | 1, 6 => -5558082982
  | 2, 3 => 2219999900
  | 2, 4 => -5561916590
  | 2, 5 => -5263798729
  | 2, 6 => 2219999901
  | 3, 4 => -9003691782
  | 3, 5 => 2219999900
  | 3, 6 => -948943854
  | 4, 5 => -1674329256
  | 4, 6 => 2219999900
  | 5, 6 => -9161123809
  | _, _ => 0

private def cNum : Fin 7 → Fin 7 → ℤ
  | 0, 1 => 68276158588
  | 0, 2 => 67054633980
  | 0, 3 => 111739490133
  | 0, 4 => 111739490127
  | 0, 5 => 111739490127
  | 0, 6 => 109726687838
  | 1, 2 => 111739490127
  | 1, 3 => 74685526829
  | 1, 4 => 111739490133
  | 1, 5 => 111739490133
  | 1, 6 => 75736941258
  | 2, 3 => 111739490127
  | 2, 4 => 75722425362
  | 2, 5 => 76859589907
  | 2, 6 => 111739490133
  | 3, 4 => 63751046328
  | 3, 5 => 111739490127
  | 3, 6 => 95366083206
  | 4, 5 => 91969198603
  | 4, 6 => 111739490127
  | 5, 6 => 63251193408
  | _, _ => 0

private def duZ : ℤ := 10000000000
private def dvZ : ℤ := 100000000000

private lemma ptsZ_norms : ∀ i : Fin 7, 0 < denZ i ∧ dotZ i i = denZ i ^ 2 := by decide

private lemma ptsZ_dots_lt :
    ∀ i j : Fin 7, i < j →
      dotZ i j * duZ ≤ ubNum i j * (denZ i * denZ j) ∧ ubNum i j < 2220000000 := by decide

private lemma ptsZ_exp_pos :
    ∀ i j : Fin 7, i < j → 0 ≤ ubNum i j →
      ubNum i j ≤ 2 * duZ ∧
      expUpperZ 10 (ubNum i j) (2 * duZ) * dvZ ≤
        cNum i j * ((Nat.factorial 11 : ℤ) * 11 * (2 * duZ) ^ 11) := by decide

private lemma ptsZ_exp_neg :
    ∀ i j : Fin 7, i < j → ubNum i j < 0 →
      0 < cNum i j ∧
      (Nat.factorial 11 : ℤ) * (2 * duZ) ^ 11 * dvZ ≤
        cNum i j * expSumZ 11 (-ubNum i j) (2 * duZ) := by decide

private lemma ptsZ_sum_lt :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), (2 * cNum i j + 1000)) <
      3959588800000 := by decide

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private noncomputable def witPt (i : Fin 7) : E :=
  xyz ((ptsZ i 0 : ℝ) / (denZ i : ℝ))
      ((ptsZ i 1 : ℝ) / (denZ i : ℝ))
      ((ptsZ i 2 : ℝ) / (denZ i : ℝ))

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma witPt_inner (i j : Fin 7) :
    ⟪witPt i, witPt j⟫ = (dotZ i j : ℝ) / ((denZ i : ℝ) * (denZ j : ℝ)) := by
  rw [inner_fin3]
  simp only [witPt, xyz0, xyz1, xyz2, dotZ, Int.cast_add, Int.cast_mul]
  ring

private lemma witPt_norm (i : Fin 7) : ‖witPt i‖ = 1 := by
  have hdn : (denZ i : ℝ) ≠ 0 := by
    have hp : (0 : ℝ) < denZ i := by exact_mod_cast (ptsZ_norms i).1
    exact hp.ne'
  have h1 : ⟪witPt i, witPt i⟫ = 1 := by
    rw [witPt_inner]
    have hq : (dotZ i i : ℝ) = (denZ i : ℝ) ^ 2 := by exact_mod_cast (ptsZ_norms i).2
    rw [hq, sq, div_self (mul_ne_zero hdn hdn)]
  rw [real_inner_self_eq_norm_sq] at h1
  nlinarith only [h1, norm_nonneg (witPt i)]

private lemma ne_of_inner_lt_one {X : Points 7} (hUnit : UnitPoints X)
    (hMax : ∀ i j : Fin 7, i < j → ⟪X i, X j⟫ < 1) :
    Function.Injective X := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt1 := hMax i j hlt
    rw [hij, real_inner_self_eq_norm_sq, hUnit j, one_pow] at hlt1
    linarith only [hlt1]
  · have hlt1 := hMax j i hgt
    rw [← hij, real_inner_self_eq_norm_sq, hUnit i, one_pow] at hlt1
    linarith only [hlt1]

private lemma exp_lower_of_sevenCut {t : ℝ} (ht : sevenCut ≤ t) :
    sevenBudget < explicitSeven t := by
  have hy : (100 : ℝ) ≤ (10 : ℝ) ^ 8 * (t - 111 / 500) := by
    dsimp [sevenCut] at ht
    linarith only [ht]
  have hy0 : (0 : ℝ) ≤ (10 : ℝ) ^ 8 * (t - 111 / 500) := by linarith only [hy]
  have hsum := Real.sum_le_exp_of_nonneg hy0 8
  have hterm : ((10 : ℝ) ^ 8 * (t - 111 / 500)) ^ 7 / (Nat.factorial 7 : ℝ) ≤
      ∑ j ∈ Finset.range 8, ((10 : ℝ) ^ 8 * (t - 111 / 500)) ^ j / (Nat.factorial j : ℝ) :=
    Finset.single_le_sum (f := fun j => ((10 : ℝ) ^ 8 * (t - 111 / 500)) ^ j / (Nat.factorial j : ℝ))
      (fun j _ => div_nonneg (pow_nonneg hy0 j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by decide))
  have hpow : (100 : ℝ) ^ 7 ≤ ((10 : ℝ) ^ 8 * (t - 111 / 500)) ^ 7 :=
    pow_le_pow_left₀ (by norm_num) hy 7
  have hexp_ge : (100 : ℝ) ^ 7 / (Nat.factorial 7 : ℝ) ≤
      Real.exp ((10 : ℝ) ^ 8 * (t - 111 / 500)) :=
    (div_le_div_of_nonneg_right hpow (by positivity)).trans (hterm.trans hsum)
  have hsoft_pos : 0 < 2 * Real.exp (t / 2) := mul_pos (by norm_num) (Real.exp_pos _)
  have hcoeff_pos : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 8 := by positivity
  have hnum : sevenBudget < (1 / (10 : ℝ) ^ 8) * ((100 : ℝ) ^ 7 / (Nat.factorial 7 : ℝ)) := by
    dsimp [sevenBudget]
    norm_num [Nat.factorial]
  have hmul := mul_le_mul_of_nonneg_left hexp_ge hcoeff_pos
  dsimp [explicitSeven]
  linarith only [hsoft_pos, hmul, hnum]

end M628Work
open M628Work

theorem verifiedM628 : M628 := by
  constructor
  · have hmax_ub : ∀ i j : Fin 7, i < j →
        ⟪witPt i, witPt j⟫ ≤ (ubNum i j : ℝ) / (duZ : ℝ) := by
      intro i j hij
      rw [witPt_inner]
      have hdi : (0 : ℝ) < denZ i := by exact_mod_cast (ptsZ_norms i).1
      have hdj : (0 : ℝ) < denZ j := by exact_mod_cast (ptsZ_norms j).1
      have hdu : (0 : ℝ) < duZ := by dsimp [duZ]; norm_num
      rw [div_le_div_iff₀ (mul_pos hdi hdj) hdu]
      exact_mod_cast (ptsZ_dots_lt i j hij).1
    have hmax111 : ∀ i j : Fin 7, i < j → ⟪witPt i, witPt j⟫ < 111 / 500 := by
      intro i j hij
      have h1 := hmax_ub i j hij
      have h2 : (ubNum i j : ℝ) < 2220000000 := by exact_mod_cast (ptsZ_dots_lt i j hij).2
      have hdu : (duZ : ℝ) = 10000000000 := by dsimp [duZ]; norm_num
      rw [hdu] at h1
      linarith only [h1, h2]
    refine ⟨witPt, ?_, hmax111, ?_⟩
    · refine ⟨ne_of_inner_lt_one witPt_norm fun i j hij => lt_trans (hmax111 i j hij) (by norm_num),
        witPt_norm⟩
    · have hedge : ∀ i j : Fin 7, i < j →
          dot explicitSeven (witPt i) (witPt j) ≤
            (2 * (cNum i j : ℝ) + 1000) / (dvZ : ℝ) := by
        intro i j hij
        dsimp [dot, explicitSeven]
        have hlt := hmax111 i j hij
        have hhi : (1 / (10 : ℝ) ^ 8) * Real.exp ((10 : ℝ) ^ 8 * (⟪witPt i, witPt j⟫ - 111 / 500)) ≤
            1 / (10 : ℝ) ^ 8 := by
          have hexp1 : Real.exp ((10 : ℝ) ^ 8 * (⟪witPt i, witPt j⟫ - 111 / 500)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
              (by linarith only [hlt]))
          nlinarith only [hexp1, show (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 8 by positivity]
        have hdv : (1 / (10 : ℝ) ^ 8 : ℝ) = 1000 / (dvZ : ℝ) := by dsimp [dvZ]; norm_num
        have hub := hmax_ub i j hij
        have hdv_pos : (0 : ℤ) < dvZ := by decide
        have h2du_pos : (0 : ℤ) < 2 * duZ := by decide
        have hsoft : Real.exp (⟪witPt i, witPt j⟫ / 2) ≤ (cNum i j : ℝ) / (dvZ : ℝ) := by
          have h1 : Real.exp (⟪witPt i, witPt j⟫ / 2) ≤
              Real.exp ((ubNum i j : ℝ) / ((2 * duZ : ℤ) : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hdiv2 : (ubNum i j : ℝ) / ((2 * duZ : ℤ) : ℝ) =
                ((ubNum i j : ℝ) / (duZ : ℝ)) / 2 := by
              push_cast; ring
            rw [hdiv2]
            linarith only [hub]
          refine h1.trans ?_
          rcases le_or_gt 0 (ubNum i j) with hnn | hneg
          · have hp := ptsZ_exp_pos i j hij hnn
            exact exp_le_of_expUpperZ 10 hnn hp.1 h2du_pos hdv_pos hp.2
          · have hn := ptsZ_exp_neg i j hij hneg
            have hneg_r : -(((-ubNum i j : ℤ) : ℝ) / ((2 * duZ : ℤ) : ℝ)) =
                (ubNum i j : ℝ) / ((2 * duZ : ℤ) : ℝ) := by push_cast; ring
            rw [← hneg_r]
            exact exp_neg_le_of_expSumZ 11 (by linarith only [hneg]) h2du_pos hn.1 hdv_pos hn.2
        have heq_rhs : 2 * ((cNum i j : ℝ) / (dvZ : ℝ)) + 1000 / (dvZ : ℝ) =
            (2 * (cNum i j : ℝ) + 1000) / (dvZ : ℝ) := by ring
        linarith only [hsoft, hhi, hdv, heq_rhs]
      have hsum : Energy (dot explicitSeven) witPt ≤
          ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (2 * cNum i j + 1000) : ℤ) : ℝ) / (dvZ : ℝ) := by
        simp only [Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Finset.sum_div]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        exact hedge i j (Finset.mem_filter.mp hj).2
      have hq : ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (2 * cNum i j + 1000) : ℤ) : ℝ) < (3959588800000 : ℝ) := by
        exact_mod_cast ptsZ_sum_lt
      have hdv_pos : (0 : ℝ) < (dvZ : ℝ) := by dsimp [dvZ]; norm_num
      have hfinal : ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (2 * cNum i j + 1000) : ℤ) : ℝ) / (dvZ : ℝ) < 39.595888 := by
        have hdec : (3959588800000 : ℝ) / (dvZ : ℝ) = 39.595888 := by dsimp [dvZ]; norm_num
        rw [← hdec]
        exact div_lt_div_of_pos_right hq hdv_pos
      exact lt_of_le_of_lt hsum hfinal
  · intro X hUnit hE
    have hlt : ∀ i j : Fin 7, i < j → ⟪X i, X j⟫ < sevenCut := by
      intro i j hij
      by_contra hge
      push Not at hge
      have hnonneg : ∀ a b : Fin 7, 0 ≤ explicitSeven ⟪X a, X b⟫ := fun a b => by
        dsimp [explicitSeven]
        have ha : 0 < 2 * Real.exp (⟪X a, X b⟫ / 2) := mul_pos (by norm_num) (Real.exp_pos _)
        have hb : 0 < (1 / (10 : ℝ) ^ 8) * Real.exp ((10 : ℝ) ^ 8 * (⟪X a, X b⟫ - 111 / 500)) :=
          mul_pos (by positivity) (Real.exp_pos _)
        linarith only [ha, hb]
      have hrow : explicitSeven ⟪X i, X j⟫ ≤
          ∑ b ∈ Finset.univ.filter (fun b => i < b), explicitSeven ⟪X i, X b⟫ :=
        Finset.single_le_sum (f := fun b => explicitSeven ⟪X i, X b⟫)
          (fun b _ => hnonneg i b) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
      have hall : (∑ b ∈ Finset.univ.filter (fun b => i < b), explicitSeven ⟪X i, X b⟫) ≤
          Energy (dot explicitSeven) X :=
        Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.univ.filter (fun b => a < b),
            dot explicitSeven (X a) (X b))
          (fun a _ => Finset.sum_nonneg fun b _ => hnonneg a b) (Finset.mem_univ i)
      have hbad := exp_lower_of_sevenCut hge
      linarith only [hbad, hrow, hall, hE]
    refine ⟨⟨ne_of_inner_lt_one hUnit ?_, hUnit⟩, hlt⟩
    intro i j hij
    have h1 := hlt i j hij
    have hcut1 : sevenCut < 1 := by dsimp [sevenCut]; norm_num
    linarith only [h1, hcut1]

end Sphere.Proofs
