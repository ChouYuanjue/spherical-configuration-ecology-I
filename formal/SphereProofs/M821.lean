import SphereTasks.Part7
import SphereTasks.Part8AB

noncomputable section

open scoped RealInnerProductSpace BigOperators Topology

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M821Work

private lemma rimRadius_neg (h : ℝ) : rimRadius (-h) = rimRadius h := by
  simp only [rimRadius, neg_sq]

private lemma rimRadius_sq {h : ℝ} (hh : h ^ 2 ≤ 1) : rimRadius h ^ 2 = 1 - h ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr hh)

private lemma rimRadius_pos {h : ℝ} (hh : h ^ 2 < 1) : 0 < rimRadius h :=
  Real.sqrt_pos.mpr (sub_pos.mpr hh)

private lemma rimRadius_antitone {x y : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) (_hy : y ≤ 1) :
    rimRadius y ≤ rimRadius x :=
  Real.sqrt_le_sqrt (by nlinarith only [hxy, hx])

private lemma pairDot_antitone {u u' v v' : ℝ}
    (hu0 : 0 ≤ u) (huu' : u ≤ u') (hu'1 : u' ≤ 1)
    (hv0 : 0 ≤ v) (hvv' : v ≤ v') (hv'1 : v' ≤ 1) :
    rimRadius u' * rimRadius v' - u' * v' ≤ rimRadius u * rimRadius v - u * v := by
  have hru : rimRadius u' ≤ rimRadius u := rimRadius_antitone huu' hu0 hu'1
  have hrv : rimRadius v' ≤ rimRadius v := rimRadius_antitone hvv' hv0 hv'1
  have hr_prod : rimRadius u' * rimRadius v' ≤ rimRadius u * rimRadius v :=
    mul_le_mul hru hrv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have huv_prod : u * v ≤ u' * v' := mul_le_mul huu' hvv' hv0 (hu0.trans huu')
  linarith only [hr_prod, huv_prod]

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (xyz x₁ y₁ z₁) (xyz x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [xyz, mul_comm]

private lemma norm_xyz_sq (x y z : ℝ) : ‖xyz x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]
  ring

private lemma norm_rim_eq_one {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖xyz x y z‖ = 1 := by
  have hsq : ‖xyz x y z‖ ^ 2 = 1 := by rw [norm_xyz_sq, h]
  nlinarith only [norm_nonneg (xyz x y z), hsq]

private lemma config_signedHeights {a b c d : ℝ} (hb : heightBox a b c d) :
    Configuration (signedHeights a b c d) := by
  rcases hb with ⟨ha0, hb0, hc0, hd0, ha1, hb1, hc1, hd1⟩
  have hasq : a ^ 2 < 1 := by nlinarith only [ha0, ha1]
  have hbsq : b ^ 2 < 1 := by nlinarith only [hb0, hb1]
  have hcsq : c ^ 2 < 1 := by nlinarith only [hc0, hc1]
  have hdsq : d ^ 2 < 1 := by nlinarith only [hd0, hd1]
  have hra : 0 < rimRadius a := rimRadius_pos hasq
  have hrb : 0 < rimRadius b := rimRadius_pos hbsq
  have hrc : 0 < rimRadius c := rimRadius_pos hcsq
  have hrd : 0 < rimRadius d := rimRadius_pos hdsq
  constructor
  · intro i j hij
    have h0 := congr_arg (fun v => inner ℝ v (xyz 1 0 0)) hij
    have h1 := congr_arg (fun v => inner ℝ v (xyz 0 1 0)) hij
    have h2 := congr_arg (fun v => inner ℝ v (xyz 0 0 1)) hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; dsimp [signedHeights, fourHeights] at h0 h1 h2;
         simp only [inner_xyz, rimRadius_neg, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2;
         linarith only [h0, h1, h2, ha0, hb0, hc0, hd0, hra, hrb, hrc, hrd])
  · intro i
    fin_cases i <;>
      (dsimp [signedHeights, fourHeights]; apply norm_rim_eq_one; try simp only [rimRadius_neg])
    · linear_combination rimRadius_sq hasq.le
    · linear_combination rimRadius_sq hasq.le
    · linear_combination rimRadius_sq hbsq.le
    · linear_combination rimRadius_sq hbsq.le
    · linear_combination rimRadius_sq hcsq.le
    · linear_combination rimRadius_sq hcsq.le
    · linear_combination rimRadius_sq hdsq.le
    · linear_combination rimRadius_sq hdsq.le

private lemma centered_movingFour (A B u : ℝ) : Centered (movingFour A B u u) := by
  dsimp [Centered, movingFour]
  ext k
  change ∑ i : Fin 8, (signedHeights (A + u) (B + u) (B - u) (A - u) i).ofLp k = 0
  rw [Fin.sum_univ_eight]
  have hc3 : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases hc3 k with rfl | rfl | rfl <;>
    (dsimp [signedHeights, fourHeights, xyz]; (try simp only [rimRadius_neg]); ring)

private lemma centerRange_x_lt {A B x : ℝ} (hcr : centerRange A B x) : x < (A - B) / 2 := by
  rcases hcr with ⟨hx_pos, hBA, ⟨_, _, hc0, hd0, _, _, _, hd1⟩, hmax⟩
  by_contra hnx
  have hle : A - x ≤ B + x := by linarith only [hnx]
  have h46 : ⟪movingFour A B x x 4, movingFour A B x x 6⟫ ≤ 1 / 3 := hmax 4 6 (by decide)
  have h26 : ⟪movingFour A B x x 2, movingFour A B x x 6⟫ ≤ 1 / 3 := hmax 2 6 (by decide)
  dsimp [movingFour, signedHeights, fourHeights] at h46 h26
  rw [inner_xyz] at h46 h26
  simp only [rimRadius_neg, mul_zero, zero_add, mul_neg, neg_mul, neg_neg] at h46 h26
  set c := B - x
  set d := A - x
  have hcd : c < d := by dsimp [c, d]; linarith only [hBA]
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith only [hc0, hcd, hd1]
  have hd_sq : d ^ 2 ≤ 1 := by nlinarith only [hd0, hd1]
  have hprod_le : rimRadius c * rimRadius d ≤ 1 / 3 + c * d := by linarith only [h46]
  have hsq_ineq : (rimRadius c * rimRadius d) ^ 2 ≤ (1 / 3 + c * d) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hprod_le 2
  have hr_sq : (rimRadius c * rimRadius d) ^ 2 = (1 - c ^ 2) * (1 - d ^ 2) := by
    calc (rimRadius c * rimRadius d) ^ 2 = rimRadius c ^ 2 * rimRadius d ^ 2 := by ring
      _ = (1 - c ^ 2) * (1 - d ^ 2) := by rw [rimRadius_sq hc_sq, rimRadius_sq hd_sq]
  rw [hr_sq] at hsq_ineq
  have hquad : 8 / 9 ≤ c ^ 2 + d ^ 2 + (2 / 3) * (c * d) := by linarith only [hsq_ineq]
  have hlt_83 : c ^ 2 + d ^ 2 + (2 / 3) * (c * d) < (8 / 3) * d ^ 2 := by
    nlinarith only [hc0, hcd]
  have hd2_gt : 1 / 3 < d ^ 2 := by linarith only [hquad, hlt_83]
  have hd2_le : d ^ 2 ≤ 1 / 3 := by
    nlinarith only [hle, hd0, h26]
  linarith only [hd2_gt, hd2_le]

private lemma heightBox_movingFour_of_mem {A B x u : ℝ} (hcr : centerRange A B x)
    (hu : u ∈ Set.Icc 0 x) : heightBox (A + u) (B + u) (B - u) (A - u) := by
  rcases hcr with ⟨hx0, _, ⟨_, _, hc0, hd0, ha1, hb1, _, _⟩, _⟩
  rcases hu with ⟨hu0, hux⟩
  refine ⟨by linarith only [hd0, hx0, hu0], by linarith only [hc0, hx0, hu0],
    by linarith only [hc0, hux], by linarith only [hd0, hux],
    by linarith only [ha1, hux], by linarith only [hb1, hux],
    by linarith only [hb1, hx0, hu0], by linarith only [ha1, hx0, hu0]⟩

private lemma maxLe_movingFour_of_mem {A B x u : ℝ} (hcr : centerRange A B x)
    (hxlt : x < (A - B) / 2) (hu : u ∈ Set.Icc 0 x) :
    MaxLe (movingFour A B u u) (1 / 3) := by
  have hbox_x := hcr.2.2.1
  have hbox_u := heightBox_movingFour_of_mem hcr hu
  have hmax := hcr.2.2.2
  have he01x : ⟪movingFour A B x x 0, movingFour A B x x 1⟫ ≤ 1 / 3 := hmax 0 1 (by decide)
  have he46x : ⟪movingFour A B x x 4, movingFour A B x x 6⟫ ≤ 1 / 3 := hmax 4 6 (by decide)
  have he26x : ⟪movingFour A B x x 2, movingFour A B x x 6⟫ ≤ 1 / 3 := hmax 2 6 (by decide)
  dsimp [movingFour, signedHeights, fourHeights] at he01x he46x he26x
  rw [inner_xyz] at he01x he46x he26x
  simp only [rimRadius_neg, mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_neg] at he01x he46x he26x
  set ax := A + x; set bx := B + x; set cx := B - x; set dx := A - x
  set a := A + u; set b := B + u; set c := B - u; set d := A - u
  have hax_sq : 2 * ax ^ 2 - 1 ≤ 1 / 3 := by
    have hr := rimRadius_sq (by nlinarith only [hbox_x.1, hbox_x.2.2.2.2.1] : ax ^ 2 ≤ 1)
    linarith only [he01x, hr]
  rcases hu with ⟨hu0, hux⟩
  have hBA := hcr.2.1
  have hpair_bd : ∀ t : ℝ, 0 ≤ t → t ≤ ax → -(rimRadius t * rimRadius t) + t * t ≤ 1 / 3 := by
    intro t ht0 htax
    have htsq : t ^ 2 ≤ 1 := by nlinarith only [ht0, htax, hbox_x.2.2.2.2.1]
    have hr := rimRadius_sq htsq
    have h2 : 2 * t ^ 2 - 1 ≤ 2 * ax ^ 2 - 1 := by nlinarith only [ht0, htax]
    linarith only [hr, h2, hax_sq]
  have h01 : -(rimRadius a * rimRadius a) + a * a ≤ 1 / 3 :=
    hpair_bd a hbox_u.1.le (by dsimp [a, ax]; linarith only [hux])
  have h23 : -(rimRadius b * rimRadius b) + b * b ≤ 1 / 3 :=
    hpair_bd b hbox_u.2.1.le (by dsimp [b, ax]; linarith only [hux, hBA])
  have h45 : -(rimRadius c * rimRadius c) + c * c ≤ 1 / 3 :=
    hpair_bd c hbox_u.2.2.1.le (by dsimp [c, ax]; linarith only [hu0, hBA, hcr.1])
  have h67 : -(rimRadius d * rimRadius d) + d * d ≤ 1 / 3 :=
    hpair_bd d hbox_u.2.2.2.1.le (by dsimp [d, ax]; linarith only [hu0, hcr.1])
  have h02 : rimRadius a * rimRadius b - a * b ≤ 1 / 3 := by
    have hanti := pairDot_antitone hbox_x.2.2.1.le (by dsimp [cx, b]; linarith only [hu0, hux, hcr.1])
      hbox_u.2.2.2.2.2.1.le hbox_x.2.2.2.1.le (by dsimp [dx, a]; linarith only [hu0, hcr.1])
      hbox_u.2.2.2.2.1.le
    rw [mul_comm (rimRadius a) (rimRadius b), mul_comm a b]
    linarith only [hanti, he46x]
  have h03 : -(rimRadius a * rimRadius b) - a * b ≤ 1 / 3 := by
    nlinarith only [(show 0 ≤ rimRadius a from Real.sqrt_nonneg _),
      (show 0 ≤ rimRadius b from Real.sqrt_nonneg _), hbox_u.1, hbox_u.2.1]
  have h46 : rimRadius c * rimRadius d - c * d ≤ 1 / 3 := by
    have hanti := pairDot_antitone hbox_x.2.2.1.le (by dsimp [cx, c]; linarith only [hux])
      hbox_u.2.2.2.2.2.2.1.le hbox_x.2.2.2.1.le (by dsimp [dx, d]; linarith only [hux])
      hbox_u.2.2.2.2.2.2.2.le
    exact hanti.trans he46x
  have h47 : -(rimRadius c * rimRadius d) - c * d ≤ 1 / 3 := by
    nlinarith only [(show 0 ≤ rimRadius c from Real.sqrt_nonneg _),
      (show 0 ≤ rimRadius d from Real.sqrt_nonneg _), hbox_u.2.2.1, hbox_u.2.2.2.1]
  have h04 : a * c ≤ 1 / 3 := by
    have hdiff : bx * dx - a * c = x * (A - B - x) + u * (A - B + u) := by
      dsimp [bx, dx, a, c]; ring
    have h1 : 0 ≤ x * (A - B - x) := mul_nonneg hcr.1.le (by linarith only [hxlt, hcr.1])
    have h2 : 0 ≤ u * (A - B + u) := mul_nonneg hu0 (by linarith only [hBA, hu0])
    linarith only [hdiff, h1, h2, he26x]
  have h06 : -(a * d) ≤ 1 / 3 := by nlinarith only [hbox_u.1, hbox_u.2.2.2.1]
  have h24 : -(b * c) ≤ 1 / 3 := by nlinarith only [hbox_u.2.1, hbox_u.2.2.1]
  have h26 : b * d ≤ 1 / 3 := by
    have hdiff : bx * dx - b * d = (x - u) * (A - B - (x + u)) := by
      dsimp [bx, dx, b, d]; ring
    have hnn : 0 ≤ (x - u) * (A - B - (x + u)) :=
      mul_nonneg (by linarith only [hux]) (by linarith only [hux, hxlt])
    linarith only [hdiff, hnn, he26x]
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    (first
      | exact absurd hij (by decide)
      | (dsimp [movingFour, signedHeights, fourHeights]; rw [inner_xyz];
         simp only [rimRadius_neg, mul_zero, add_zero, zero_add, zero_mul, neg_mul, mul_neg, neg_neg];
         linarith only [h01, h23, h45, h67, h02, h03, h46, h47, h04, h06, h24, h26]))

private lemma moment2_movingFour (hM701 : M701) {A B u : ℝ}
    (ha : |A + u| ≤ 1) (hb : |B + u| ≤ 1) (hc : |B - u| ≤ 1) (hd : |A - u| ≤ 1) :
    moment (movingFour A B u u) 2 =
      20 / 3 + 3 * (2 * (A ^ 2 + B ^ 2) - 4 / 3) ^ 2 +
        16 * (3 * (A ^ 2 + B ^ 2) - 2 + (A + B) ^ 2) * u ^ 2 + 48 * u ^ 4 := by
  have hb' : |-(B + u)| ≤ 1 := by simpa only [abs_neg] using hb
  have hd' : |-(A - u)| ≤ 1 := by simpa only [abs_neg] using hd
  have hm := (hM701.1 (A + u) (-(B + u)) (B - u) (-(A - u)) ha hb' hc hd').2
  change moment (movingFour A B u u) 2 = _ at hm
  rw [hm]
  ring

end M821Work
open M821Work

theorem verifiedM821 (hM701 : M701) : M821 := by
  intro A B x hcr
  have hxlt : x < (A - B) / 2 := centerRange_x_lt hcr
  have hbox_x := hcr.2.2.1
  have hA_pos : 0 < A := by linarith only [hbox_x.1, hbox_x.2.2.2.1]
  have hB_pos : 0 < B := by linarith only [hbox_x.2.1, hbox_x.2.2.1]
  have hA_lt : A < 1 := by linarith only [hbox_x.2.2.2.2.1, hcr.1]
  have hB_lt : B < 1 := by linarith only [hbox_x.2.2.2.2.2.1, hcr.1]
  refine ⟨fun u hu => ?_, ?_, ?_⟩
  · refine ⟨config_signedHeights (heightBox_movingFour_of_mem hcr hu),
      centered_movingFour A B u, maxLe_movingFour_of_mem hcr hxlt hu⟩
  · have hx_mom := moment2_movingFour hM701
      (abs_le.mpr ⟨by linarith only [hbox_x.1], hbox_x.2.2.2.2.1.le⟩)
      (abs_le.mpr ⟨by linarith only [hbox_x.2.1], hbox_x.2.2.2.2.2.1.le⟩)
      (abs_le.mpr ⟨by linarith only [hbox_x.2.2.1], hbox_x.2.2.2.2.2.2.1.le⟩)
      (abs_le.mpr ⟨by linarith only [hbox_x.2.2.2.1], hbox_x.2.2.2.2.2.2.2.le⟩)
    have h0_mom := moment2_movingFour hM701 (A := A) (B := B) (u := 0)
      (by rw [add_zero]; exact abs_le.mpr ⟨by linarith only [hA_pos], hA_lt.le⟩)
      (by rw [add_zero]; exact abs_le.mpr ⟨by linarith only [hB_pos], hB_lt.le⟩)
      (by rw [sub_zero]; exact abs_le.mpr ⟨by linarith only [hB_pos], hB_lt.le⟩)
      (by rw [sub_zero]; exact abs_le.mpr ⟨by linarith only [hA_pos], hA_lt.le⟩)
    rw [hx_mom, h0_mom]
    ring
  · set δ := min (min (1 - (A + x)) (1 - (B + x))) (min (B - x) (A - x))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact lt_min (lt_min (sub_pos.mpr hbox_x.2.2.2.2.1) (sub_pos.mpr hbox_x.2.2.2.2.2.1))
        (lt_min hbox_x.2.2.1 hbox_x.2.2.2.1)
    have hev : ∀ᶠ u in 𝓝 x, moment (movingFour A B u u) 2 =
        20 / 3 + 3 * (2 * (A ^ 2 + B ^ 2) - 4 / 3) ^ 2 +
          16 * (3 * (A ^ 2 + B ^ 2) - 2 + (A + B) ^ 2) * u ^ 2 + 48 * u ^ 4 := by
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun u hu => ?_⟩
      rw [Real.dist_eq] at hu
      have hu' := abs_lt.mp hu
      have hd1 : δ ≤ 1 - (A + x) := le_trans (min_le_left _ _) (min_le_left _ _)
      have hd2 : δ ≤ 1 - (B + x) := le_trans (min_le_left _ _) (min_le_right _ _)
      have hd3 : δ ≤ B - x := le_trans (min_le_right _ _) (min_le_left _ _)
      have hd4 : δ ≤ A - x := le_trans (min_le_right _ _) (min_le_right _ _)
      have hx0 := hcr.1
      exact moment2_movingFour hM701
        (abs_le.mpr ⟨by linarith only [hbox_x.2.2.2.1, hx0, hu'.1, hd4], by linarith only [hu'.2, hd1]⟩)
        (abs_le.mpr ⟨by linarith only [hbox_x.2.2.1, hx0, hu'.1, hd3], by linarith only [hu'.2, hd2]⟩)
        (abs_le.mpr ⟨by linarith only [hu'.2, hd3], by linarith only [hbox_x.2.2.2.2.2.1, hx0, hu'.1, hd2]⟩)
        (abs_le.mpr ⟨by linarith only [hu'.2, hd4], by linarith only [hbox_x.2.2.2.2.1, hx0, hu'.1, hd1]⟩)
    let M₀ := 20 / 3 + 3 * (2 * (A ^ 2 + B ^ 2) - 4 / 3) ^ 2
    let K := 16 * (3 * (A ^ 2 + B ^ 2) - 2 + (A + B) ^ 2)
    have hid := hasDerivAt_id x
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
      convert hid.mul hid using 1
      · funext u; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    have h4 : HasDerivAt (fun u : ℝ => u ^ 4) (4 * x ^ 3) x := by
      have hq := hsq.mul hsq
      convert hq using 1
      · funext u; simp only [Pi.mul_apply]; ring
      · ring
    have hpoly : HasDerivAt (fun u : ℝ => M₀ + K * u ^ 2 + 48 * u ^ 4)
        (K * (2 * x) + 48 * (4 * x ^ 3)) x :=
      ((hsq.const_mul K).const_add M₀).add (h4.const_mul 48)
    have hderiv_eq : deriv (fun u => moment (movingFour A B u u) 2) x =
        K * (2 * x) + 48 * (4 * x ^ 3) :=
      (hpoly.congr_of_eventuallyEq hev).deriv
    rw [hderiv_eq]
    have h46 : ⟪movingFour A B x x 4, movingFour A B x x 6⟫ ≤ 1 / 3 := hcr.2.2.2 4 6 (by decide)
    dsimp [movingFour, signedHeights, fourHeights] at h46
    rw [inner_xyz] at h46
    simp only [rimRadius_neg, mul_zero, zero_add, mul_neg] at h46
    have hlat := hM701.2 (B - x) (A - x) (1 / 3)
      hbox_x.2.2.1.le hbox_x.2.2.2.2.2.2.1.le hbox_x.2.2.2.1.le hbox_x.2.2.2.2.2.2.2.le
      (by norm_num) (by norm_num) h46
    have hlat_lb : 2 / 3 ≤ (B - x) ^ 2 + (A - x) ^ 2 := by
      have hq_nn : 0 ≤ (1 / 3 : ℝ) / (1 + 1 / 3) * ((B - x) - (A - x)) ^ 2 := by positivity
      linarith only [hlat, hq_nn]
    have hpos_inner : 0 < 3 * (A ^ 2 + B ^ 2 + 2 * x ^ 2) - 2 + (A + B) ^ 2 := by
      have hid_ab : A ^ 2 + B ^ 2 + 2 * x ^ 2 = (B - x) ^ 2 + (A - x) ^ 2 + 2 * (A + B) * x := by ring
      have hxAB : 0 < 2 * (A + B) * x := by nlinarith only [hA_pos, hB_pos, hcr.1]
      have hsqAB : 0 ≤ (A + B) ^ 2 := sq_nonneg _
      linarith only [hlat_lb, hid_ab, hxAB, hsqAB]
    have hfac : K * (2 * x) + 48 * (4 * x ^ 3) =
        32 * x * (3 * (A ^ 2 + B ^ 2 + 2 * x ^ 2) - 2 + (A + B) ^ 2) := by
      dsimp [K]; ring
    rw [hfac]
    exact mul_pos (mul_pos (by norm_num) hcr.1) hpos_inner

end Sphere.Proofs
