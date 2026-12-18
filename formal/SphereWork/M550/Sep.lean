import SphereWork.M550.Contacts
import SphereWork.M550.Probe

/-!
# M550：曲线点处内积组的分离

曲线点 `ring8 a b h e c s` 满足 `ah = be = M`，两条近端边 `Qp h e c = Qp h b s = M`。
远端弦与 `M` 比较：平方后高度和相消，
`(hw)²((M + ay)²R(h)²R(w)² - R(a)²R(y)²(M + hw)²) = (M + hw)²(M² - (hw)²)(1 - M²)`，
故 `Qp a b c < M ⟺ he < M`，`Qp a e s < M ⟺ hb < M`，右端 `hb = M` 时取等。
两条远端弦之差为 `(e - b)` 乘正数。负号跨环组中 `Qm h e c` 最大：它与 `Qm h b s` 差
`2h(b - e)`，与另两组之差分别是 `ab - he` 与 `ae - hb` 乘编码点附近为正的因子，
该因子在编码点等于 `2q(1 - q)(1 - 3q)`。其余各组由数值界 `Good` 分开。
由此得到左端、中点、右端各探针边集对内积饱和。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M550
open Sphere Sphere.Tasks

/-- 曲线点的关系。 -/
structure Rel (a b h e c s M : ℝ) : Prop where
  good : Good a b h e c s
  ah : a * h = M
  be : b * e = M
  hec : Qp h e c = M
  hbs : Qp h b s = M

/-- 负号跨环组的两个因子。 -/
def B4 (a b h e M : ℝ) : ℝ :=
  h * e * (R h * R e) * (R a * R b + R h * R e) -
    (M + h * e) * ((h ^ 2 + e ^ 2) - h * e * (a * b + h * e))

def B5 (a b h e M : ℝ) : ℝ :=
  h * b * (R h * R b) * (R a * R e + R h * R b) -
    (M + h * b) * ((h ^ 2 + b ^ 2) - h * b * (a * e + h * b))

/-! ## 远端弦与 `M` -/

section far
variable {a h y w z M : ℝ}

theorem far_sq (ha2 : a ^ 2 ≤ 1) (hh2 : h ^ 2 ≤ 1) (hy2 : y ^ 2 ≤ 1) (hw2 : w ^ 2 ≤ 1)
    (hah : a * h = M) (hyw : y * w = M) :
    (h * w) ^ 2 * (((M + a * y) * (R h * R w)) ^ 2 - (R a * R y * (M + h * w)) ^ 2) =
      (M + h * w) ^ 2 * (M ^ 2 - (h * w) ^ 2) * (1 - M ^ 2) := by
  have e1 : ((M + a * y) * (R h * R w)) ^ 2 = (M + a * y) ^ 2 * (R h ^ 2 * R w ^ 2) := by ring
  have e2 : (R a * R y * (M + h * w)) ^ 2 = R a ^ 2 * R y ^ 2 * (M + h * w) ^ 2 := by ring
  rw [e1, e2, R_sq ha2, R_sq hh2, R_sq hy2, R_sq hw2]
  linear_combination
    (-w ^ 2 * (M ^ 3 * y ^ 2 - M ^ 3 + M ^ 2 * a * h * y ^ 2 - M ^ 2 * a * h +
      2 * M ^ 2 * h * w * y ^ 2 - 2 * M ^ 2 * h * w + 2 * M * a * h ^ 2 * w * y ^ 2 -
      2 * M * a * h ^ 2 * w - 2 * M * h ^ 3 * w ^ 2 * y + 2 * M * h ^ 3 * y - M * h ^ 2 * w ^ 2 +
      M * h ^ 2 * y ^ 2 + 2 * M * h * w ^ 2 * y - 2 * M * h * y + M * w ^ 2 * y ^ 2 -
      M * y ^ 2 - a * h ^ 3 * w ^ 2 + a * h ^ 3 * y ^ 2 + a * h * w ^ 2 * y ^ 2 -
      a * h * y ^ 2)) * hah +
    (-M ^ 5 - 2 * M ^ 4 * h * w - M ^ 4 * w * y - 2 * M ^ 3 * h * w ^ 2 * y - M ^ 3 * w ^ 2 +
      M ^ 3 + 2 * M ^ 2 * h ^ 3 * w ^ 3 - 2 * M ^ 2 * h * w ^ 3 + 2 * M ^ 2 * h * w -
      M ^ 2 * w ^ 3 * y + M ^ 2 * w * y + M * h ^ 4 * w ^ 2 + 2 * M * h ^ 3 * w ^ 2 * y +
      h ^ 4 * w ^ 3 * y) * hyw

variable (ha : 0 < a) (hh : 0 < h) (hy : 0 < y) (hw : 0 < w)
  (ha2 : a ^ 2 < 1) (hh2 : h ^ 2 < 1) (hy2 : y ^ 2 < 1) (hw2 : w ^ 2 < 1)
  (hah : a * h = M) (hyw : y * w = M) (hz : Qp h w z = M)
include ha hh hy hw ha2 hh2 hy2 hw2 hah hyw hz

theorem far_lt (hlt : h * w < M) : Qp a y z < M := by
  have hRh := R_pos hh2; have hRw := R_pos hw2; have hRa := R_pos ha2; have hRy := R_pos hy2
  have hz' : R h * R w * z = M + h * w := by unfold Qp at hz; linarith
  have hsq := far_sq ha2.le hh2.le hy2.le hw2.le hah hyw
  have hM : 0 < M := by rw [← hah]; exact mul_pos ha hh
  have hM1 : M < 1 := by nlinarith [mul_pos ha hh]
  have hhw : 0 < h * w := mul_pos hh hw
  have hpos : 0 < (M + h * w) ^ 2 * (M ^ 2 - (h * w) ^ 2) * (1 - M ^ 2) := by
    have h1 : 0 < M ^ 2 - (h * w) ^ 2 := by nlinarith
    have h2 : 0 < 1 - M ^ 2 := by nlinarith
    exact mul_pos (mul_pos (by positivity) h1) h2
  have hX0 : 0 ≤ R a * R y * (M + h * w) := by positivity
  have hY0 : 0 < (M + a * y) * (R h * R w) := by positivity
  have hlt2 : (R a * R y * (M + h * w)) ^ 2 < ((M + a * y) * (R h * R w)) ^ 2 := by
    have : 0 < (h * w) ^ 2 := by positivity
    nlinarith
  have key : R a * R y * (M + h * w) < (M + a * y) * (R h * R w) := by
    nlinarith [sq_nonneg (R a * R y * (M + h * w) - (M + a * y) * (R h * R w))]
  have hRhw : 0 < R h * R w := mul_pos hRh hRw
  have : R a * R y * z < M + a * y := by
    by_contra hc
    have h1 := mul_le_mul_of_nonneg_left (not_lt.mp hc) hRhw.le
    have h2 : R h * R w * (R a * R y * z) = R a * R y * (M + h * w) := by rw [← hz']; ring
    nlinarith
  unfold Qp
  linarith

theorem far_eq (heq : h * w = M) : Qp a y z = M := by
  have hRh := R_pos hh2; have hRw := R_pos hw2; have hRa := R_pos ha2; have hRy := R_pos hy2
  have hz' : R h * R w * z = M + h * w := by unfold Qp at hz; linarith
  have hsq := far_sq ha2.le hh2.le hy2.le hw2.le hah hyw
  have hzero : (M + h * w) ^ 2 * (M ^ 2 - (h * w) ^ 2) * (1 - M ^ 2) = 0 := by rw [heq]; ring
  rw [hzero] at hsq
  have hM : 0 < M := by rw [← hah]; exact mul_pos ha hh
  have hhw : 0 < h * w := mul_pos hh hw
  have hsq2 : (R a * R y * (M + h * w)) ^ 2 = ((M + a * y) * (R h * R w)) ^ 2 := by
    have : (h * w) ^ 2 ≠ 0 := by positivity
    have := (mul_eq_zero.mp hsq).resolve_left this
    linarith
  have hX0 : 0 ≤ R a * R y * (M + h * w) := by positivity
  have hY0 : 0 ≤ (M + a * y) * (R h * R w) := by positivity
  have key : R a * R y * (M + h * w) = (M + a * y) * (R h * R w) :=
    (pow_left_inj₀ hX0 hY0 two_ne_zero).mp hsq2
  have hRhw : 0 < R h * R w := mul_pos hRh hRw
  have h2 : R h * R w * (R a * R y * z) = R h * R w * (M + a * y) := by
    rw [show R h * R w * (R a * R y * z) = R a * R y * (R h * R w * z) by ring, hz', key]
    ring
  have : R a * R y * z = M + a * y := mul_left_cancel₀ hRhw.ne' h2
  unfold Qp
  linarith

end far

/-! ## 其余比较 -/

section cmp
variable {a b h e c s M : ℝ}

theorem Rel.hc (hR : Rel a b h e c s M) : R h * R e * c = M + h * e := by
  have := hR.hec; unfold Qp at this; linarith

theorem Rel.hs (hR : Rel a b h e c s M) : R h * R b * s = M + h * b := by
  have := hR.hbs; unfold Qp at this; linarith

/-- 两条远端弦之差。 -/
theorem far_diff (hR : Rel a b h e c s M) (heb : e < b) : Qp a b c < Qp a e s := by
  have hG := hR.good
  have hc := hR.hc; have hs := hR.hs
  have rb := R_sq hG.sb; have re := R_sq hG.se
  have key : R h * R b * R e * (Qp a b c - Qp a e s) =
      (e - b) * (R a * (h + M * (b + e) + h * b * e) + a * (R h * R b * R e)) := by
    unfold Qp
    linear_combination (R a * R b ^ 2) * hc - (R a * R e ^ 2) * hs +
      (R a * (M + e * h)) * rb - (R a * (M + b * h)) * re
  have hpos : 0 < R h * R b * R e := mul_pos (mul_pos hG.Rh hG.Rb) hG.Re
  have hM : 0 < M := hG.M_pos hR.ah
  have hb2 : 0 < R a * (h + M * (b + e) + h * b * e) + a * (R h * R b * R e) := by
    have := hG.Ra; have := hG.pa; have := hG.pb; have := hG.ph; have := hG.pe
    positivity
  have hneg : R h * R b * R e * (Qp a b c - Qp a e s) < 0 := by
    rw [key]; exact mul_neg_of_neg_of_pos (by linarith) hb2
  by_contra hc
  have := mul_nonneg hpos.le (sub_nonneg.mpr (not_lt.mp hc))
  linarith

theorem qm_hbs (hR : Rel a b h e c s M) : Qm h e c - Qm h b s = 2 * h * (b - e) := by
  have hc := hR.hc; have hs := hR.hs
  unfold Qm
  linear_combination (-1 : ℝ) * hc + hs

/-- `Qm a b c < Qm h e c`。 -/
theorem qm_abc (hR : Rel a b h e c s M) (hD : h * e < a * b) (hB : 0 < B4 a b h e M) :
    Qm a b c < Qm h e c := by
  have hG := hR.good
  have hc := hR.hc
  have ra := R_sq hG.sa; have rb := R_sq hG.sb; have rh := R_sq hG.sh; have re := R_sq hG.se
  have hah := hR.ah; have hbe := hR.be
  have l1 : R h * R e * (Qm h e c - Qm a b c) =
      (a * b - M - 2 * (h * e)) * (R h * R e) + R a * R b * (M + h * e) := by
    unfold Qm
    linear_combination (R a * R b - R e * R h) * hc
  have l2 : h * e * (R a * R b + R h * R e) *
      ((a * b - M - 2 * (h * e)) * (R h * R e) + R a * R b * (M + h * e)) =
      (a * b - h * e) * B4 a b h e M := by
    unfold B4
    linear_combination (R b ^ 2 * e * h * (M + e * h)) * ra +
      (-(e * h) * (M + e * h) * (a - 1) * (a + 1)) * rb +
      (-(R e ^ 2) * e * h * (M + e * h)) * rh + (e * h * (M + e * h) * (h - 1) * (h + 1)) * re +
      (-M * a * e + M * b * h - M * e ^ 2 - a * e ^ 2 * h + b * e ^ 3 + b * e * h ^ 2) * hah +
      (M * a * e - M * b * h + M * e ^ 2 - b * e * h ^ 2) * hbe
  have hhe : 0 < h * e := mul_pos hG.ph hG.pe
  have hsum : 0 < R a * R b + R h * R e := by
    have := mul_pos hG.Ra hG.Rb; have := mul_pos hG.Rh hG.Re; linarith
  have h3 : 0 < (a * b - M - 2 * (h * e)) * (R h * R e) + R a * R b * (M + h * e) := by
    have h4 : 0 < (a * b - h * e) * B4 a b h e M := mul_pos (by linarith) hB
    rw [← l2] at h4
    exact pos_of_mul_pos_right h4 (by positivity)
  rw [← l1] at h3
  have := pos_of_mul_pos_right h3 (mul_pos hG.Rh hG.Re).le
  linarith

/-- `Qm a e s < Qm h e c`。 -/
theorem qm_aes (hR : Rel a b h e c s M) (hD : h * b ≤ a * e) (heb : e < b)
    (hB : 0 < B5 a b h e M) : Qm a e s < Qm h e c := by
  have hG := hR.good
  have hc := hR.hc; have hs := hR.hs
  have ra := R_sq hG.sa; have rb := R_sq hG.sb; have rh := R_sq hG.sh; have re := R_sq hG.se
  have hah := hR.ah; have hbe := hR.be
  have l1 : R h * R b * (Qm h e c - Qm a e s) =
      (a * e - M - 2 * (h * e)) * (R h * R b) + R a * R e * (M + h * b) := by
    unfold Qm
    linear_combination (-(R b * R h)) * hc + (R a * R e) * hs
  have l2 : h * b * (R a * R e + R h * R b) *
      ((a * e - M - 2 * (h * e)) * (R h * R b) + R a * R e * (M + h * b)) =
      (a * e - h * b) * B5 a b h e M +
        2 * h * (b - e) * (h * b * (R h * R b) * (R a * R e + R h * R b)) := by
    unfold B5
    linear_combination (R e ^ 2 * b * h * (M + b * h)) * ra +
      (-(b * h) * (M + b * h) * (a - 1) * (a + 1)) * re +
      (-(R b ^ 2) * b * h * (M + b * h)) * rh + (b * h * (M + b * h) * (h - 1) * (h + 1)) * rb +
      (-M * a * b - M * b ^ 2 + M * e * h - a * b ^ 2 * h + b ^ 3 * e + b * e * h ^ 2) * hah +
      (M * a * b + M * b ^ 2 - M * e * h - b * e * h ^ 2) * hbe
  have hhb : 0 < h * b := mul_pos hG.ph hG.pb
  have hRhb : 0 < R h * R b := mul_pos hG.Rh hG.Rb
  have hsum : 0 < R a * R e + R h * R b := by
    have := mul_pos hG.Ra hG.Re; linarith
  have h3 : 0 < (a * e - M - 2 * (h * e)) * (R h * R b) + R a * R e * (M + h * b) := by
    have h4 : 0 < (a * e - h * b) * B5 a b h e M +
        2 * h * (b - e) * (h * b * (R h * R b) * (R a * R e + R h * R b)) := by
      have h5 : 0 ≤ (a * e - h * b) * B5 a b h e M := mul_nonneg (by linarith) hB.le
      have h6 : 0 < 2 * h * (b - e) * (h * b * (R h * R b) * (R a * R e + R h * R b)) := by
        have := hG.ph
        have : 0 < b - e := by linarith
        positivity
      linarith
    rw [← l2] at h4
    exact pos_of_mul_pos_right h4 (by positivity)
  rw [← l1] at h3
  have := pos_of_mul_pos_right h3 hRhb.le
  linarith

end cmp

/-! ## 因子在编码点附近为正 -/

def B4P (p : P4) : ℝ := B4 (hA p) (hB p) (hH p) (hE p) p.1
def B5P (p : P4) : ℝ := B5 (hA p) (hB p) (hH p) (hE p) p.1

theorem cont_B4P : Continuous B4P := by
  unfold B4P B4
  have := cont_R
  have := cont_hA; have := cont_hB; have := cont_hH; have := cont_hE
  fun_prop

theorem cont_B5P : Continuous B5P := by
  unfold B5P B5
  have := cont_R
  have := cont_hA; have := cont_hB; have := cont_hH; have := cont_hE
  fun_prop

theorem B4_base_eq (r : ℝ) (hr : r ^ 2 = codeQ) (hR : R r * R r = 1 - codeQ) :
    B4 r r r r codeQ = 2 * codeQ * (1 - codeQ) * (1 - 3 * codeQ) := by
  unfold B4
  rw [hR]
  have : r * r = codeQ := by rw [← hr]; ring
  have h4 : r * r * (r * r + r * r) = 2 * codeQ ^ 2 := by rw [this]; ring
  nlinarith [h4]

theorem B_near : ∀ᶠ p in 𝓝 base, 0 < B4P p ∧ 0 < B5P p := by
  obtain ⟨e1, e2, e3, e4, -, -⟩ := base_vals
  have hR : R (Real.sqrt codeQ) * R (Real.sqrt codeQ) = 1 - codeQ := by
    rw [← sq, Rq_sq]
  have hq := q_bounds
  have hval : 0 < 2 * codeQ * (1 - codeQ) * (1 - 3 * codeQ) := by
    have : 0 < 1 - 3 * codeQ := by linarith
    have : 0 < 1 - codeQ := by linarith
    have := q_pos
    positivity
  have h4 : B4P base = 2 * codeQ * (1 - codeQ) * (1 - 3 * codeQ) := by
    unfold B4P; rw [e1, e2, e3, e4]; exact B4_base_eq _ sq_sqrt_q hR
  have h5 : B5P base = 2 * codeQ * (1 - codeQ) * (1 - 3 * codeQ) := by
    unfold B5P B5; rw [e1, e2, e3, e4]; exact B4_base_eq _ sq_sqrt_q hR
  have a1 := ev_lt continuous_const cont_B4P (show (fun _ => (0 : ℝ)) base < B4P base by
    rw [h4]; exact hval)
  have a2 := ev_lt continuous_const cont_B5P (show (fun _ => (0 : ℝ)) base < B5P base by
    rw [h5]; exact hval)
  filter_upwards [a1, a2] with p h1 h2
  exact ⟨h1, h2⟩

end Sphere.Work.M550
