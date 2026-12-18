import SphereWork.M722.Edges
import SphereWork.M722.Weight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Sphere.Work.M722
open Sphere.Tasks
open scoped BigOperators
noncomputable section

def radiusBox (a : ℝ) : Prop := 0.549 ≤ a ∧ a ≤ 0.606

structure RadiusData (a b u v : ℝ) : Prop where
  ab : b ≤ a
  aBox : radiusBox a
  bBox : radiusBox b
  uBox : radiusBox u
  vBox : radiusBox v
  abDiff : |a-b| ≤ 0.056
  uvDiff : |v-u| ≤ 0.056
  auDiff : |a-u| ≤ 0.056
  bvDiff : |b-v| ≤ 0.056

lemma radius_pos {t : ℝ} (ht : radiusBox t) : 0 < t := by
  obtain ⟨h,_⟩ := ht
  linarith

lemma radius_sq {t : ℝ} (ht : radiusBox t) : t^2 ≤ (0.606:ℝ)^2 := by
  exact pow_le_pow_left₀ (radius_pos ht).le ht.2 2

lemma radius_unit {t : ℝ} (ht : radiusBox t) : t^2 ≤ 1 := by
  linarith [radius_sq ht]

lemma to_radiusData {a b u v x y z : ℝ} (h : cubeNeighborhood a b u v x y z) :
    RadiusData a b u v := by
  obtain ⟨hab,_,_,_,ht⟩ := h
  have hs : (1.7320:ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7321 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc₀ : (0.577:ℝ) ≤ 1 / Real.sqrt 3 := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    linarith [hs.2]
  have hc₁ : 1 / Real.sqrt 3 ≤ (0.578:ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    linarith [hs.1]
  have box (t : ℝ) (ht' : |t-1/Real.sqrt 3| ≤ (0.028:ℝ)) : radiusBox t := by
    obtain ⟨h₀,h₁⟩ := abs_le.mp ht'
    exact ⟨by linarith, by linarith⟩
  have ha := ht a (by simp)
  have hb := ht b (by simp)
  have hu := ht u (by simp)
  have hv := ht v (by simp)
  refine ⟨hab,box a ha,box b hb,box u hu,box v hv, ?_,?_,?_,?_⟩
  all_goals
    apply abs_le.mpr
    obtain ⟨ha₀,ha₁⟩ := abs_le.mp ha
    obtain ⟨hb₀,hb₁⟩ := abs_le.mp hb
    obtain ⟨hu₀,hu₁⟩ := abs_le.mp hu
    obtain ⟨hv₀,hv₁⟩ := abs_le.mp hv
    exact ⟨by linarith, by linarith⟩

lemma radius_prod {s t : ℝ} (hs : radiusBox s) (ht : radiusBox t) :
    (0.549:ℝ)^2 ≤ s*t ∧ s*t ≤ (0.606:ℝ)^2 := by
  rw [sq,sq]
  exact ⟨mul_le_mul hs.1 ht.1 (by norm_num) (radius_pos hs).le,
    mul_le_mul hs.2 ht.2 (radius_pos ht).le (by norm_num)⟩

lemma rim_box {t : ℝ} (ht : radiusBox t) : 0.795 ≤ rimRadius t ∧ rimRadius t ≤ 0.836 := by
  unfold rimRadius
  have hs : 0 ≤ 1-t^2 := sub_nonneg.mpr (radius_unit ht)
  constructor
  · exact (Real.le_sqrt (by norm_num) hs).mpr (by linarith [radius_sq ht])
  · apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by linarith [(radius_prod ht ht).1]⟩

lemma product_box {s t : ℝ} (hs : radiusBox s) (ht : radiusBox t) :
    0 ≤ s*t ∧ s*t ≤ 0.368 := by
  exact ⟨mul_nonneg (radius_pos hs).le (radius_pos ht).le, by linarith [(radius_prod hs ht).2]⟩

lemma L0_box {a b : ℝ} (ha : radiusBox a) (hb : radiusBox b) :
    0.26 ≤ L0 a b ∧ L0 a b ≤ 0.398 := by
  have h₁ := mul_le_mul (rim_box ha).1 (rim_box hb).1 (by norm_num : (0:ℝ) ≤ 0.795)
    (by linarith [(rim_box ha).1] : 0 ≤ rimRadius a)
  have h₂ := mul_le_mul (rim_box ha).2 (rim_box hb).2
    (by linarith [(rim_box hb).1] : 0 ≤ rimRadius b) (by norm_num : (0:ℝ) ≤ 0.836)
  unfold L0
  exact ⟨by linarith [(radius_prod ha hb).2], by linarith [(radius_prod ha hb).1]⟩

lemma sq_cap {s A B : ℝ} (hA : |s| ≤ A) (hB : |s| ≤ B) : s^2 ≤ A*B := by
  rw [← sq_abs, sq]
  exact mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)

lemma abs_sub_of_bounds {s t lo hi : ℝ}
    (hs : lo ≤ s ∧ s ≤ hi) (ht : lo ≤ t ∧ t ≤ hi) : |s-t| ≤ hi-lo := by
  exact abs_le.mpr ⟨by linarith [hs.1,ht.2], by linarith [hs.2,ht.1]⟩

private lemma sin_add_bound (s t : ℝ) : |Real.sin (s+t)| ≤ |Real.sin s|+|Real.sin t| := by
  rw [Real.sin_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

lemma cos_small {t : ℝ} (ht : |t| ≤ 0.056) :
    0 ≤ 1-Real.cos t ∧ 1-Real.cos t ≤ 0.501*Real.sin t^2 := by
  have hcu : Real.cos t ≤ 1 := Real.cos_le_one _
  have hsq := Real.sin_sq_add_cos_sq t
  have hc : (0.998:ℝ) ≤ Real.cos t := by
    have hq := sq_cap ht ht
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hm := mul_le_mul_of_nonneg_left (show (1.998:ℝ) ≤ 1+Real.cos t by linarith)
    (show 0 ≤ 1-Real.cos t by linarith)
  have he : (1-Real.cos t)*(1+Real.cos t) = Real.sin t^2 := by nlinarith
  rw [he] at hm
  exact ⟨by linarith, by linarith⟩

private lemma from_split {c s u lo hi K : ℝ}
    (hm : lo ≤ u-c*s ∧ u-c*s ≤ hi) (hp : lo ≤ u+c*s ∧ u+c*s ≤ hi)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hk : 1 ≤ K*(2*c)) :
    |s| ≤ K*(hi-lo) := by
  have hh := abs_sub_of_bounds hp hm
  have he : (u+c*s)-(u-c*s) = (2*c)*s := by ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*c)] at hh
  have h₁ := mul_le_mul_of_nonneg_left hh hK
  have h₂ := mul_le_mul_of_nonneg_right hk (abs_nonneg s)
  nlinarith

structure AngleData (a b u v x y z low high : ℝ) : Prop where
  spread : 0 ≤ high-low
  xBound : |x| ≤ 0.028
  yBound : |y| ≤ 0.028
  zBound : |z| ≤ 0.028
  dBound : |y-x| ≤ 0.056
  wBound : |z-y| ≤ 0.056
  sx : |Real.sin x| ≤ 1.15*(high-low)
  sy : |Real.sin y| ≤ 1.73*(high-low)
  sz : |Real.sin z| ≤ 2.88*(high-low)
  sd : |Real.sin (y-x)| ≤ 0.575*(high-low)
  sw : |Real.sin (z-y)| ≤ 1.15*(high-low)
  lBox : low ≤ L a b z ∧ L a b z ≤ high
  rBox : low ≤ R u v x y ∧ R u v x y ≤ high
  pBox : low ≤ P a u x ∧ P a u x ≤ high
  qBox : low ≤ Q b v y z ∧ Q b v y z ≤ high

set_option maxHeartbeats 1500000 in
theorem angle_data {a b u v x y z low high : ℝ} (hr : RadiusData a b u v)
    (hx : |x| ≤ 0.028) (hy : |y| ≤ 0.028) (hz : |z| ≤ 0.028)
    (hbox : ∀ i, low ≤ edgeVals a b u v x y z i ∧ edgeVals a b u v x y z i ≤ high) :
    AngleData a b u v x y z low high := by
  have hl : low ≤ L a b z ∧ L a b z ≤ high := by simpa [edgeVals] using hbox 0
  have hn : 0 ≤ high-low := by linarith [hl.1,hl.2]
  have dd : |y-x| ≤ 0.056 := by
    have ht := abs_sub y x
    linarith
  have ww : |z-y| ≤ 0.056 := by
    have ht := abs_sub z y
    linarith
  have hr₁ : low ≤ R u v x y-Rdev u v x y ∧ R u v x y-Rdev u v x y ≤ high := by
    simpa [edgeVals] using hbox 2
  have hr₂ : low ≤ R u v x y+Rdev u v x y ∧ R u v x y+Rdev u v x y ≤ high := by
    simpa [edgeVals] using hbox 3
  have hp₁ : low ≤ P a u x-Pdev a u x ∧ P a u x-Pdev a u x ≤ high := by
    simpa [edgeVals] using hbox 4
  have hp₂ : low ≤ P a u x+Pdev a u x ∧ P a u x+Pdev a u x ≤ high := by
    simpa [edgeVals] using hbox 6
  have hq₁ : low ≤ Q b v y z-Qdev b v y z ∧ Q b v y z-Qdev b v y z ≤ high := by
    simpa [edgeVals] using hbox 8
  have hq₂ : low ≤ Q b v y z+Qdev b v y z ∧ Q b v y z+Qdev b v y z ≤ high := by
    simpa [edgeVals] using hbox 10
  have hc {s t : ℝ} (hs : radiusBox s) (ht : radiusBox t) :
      (0.549*0.795:ℝ) ≤ s*rimRadius t :=
    mul_le_mul hs.1 (rim_box ht).1 (by norm_num) (radius_pos hs).le
  have hX : |Real.sin x| ≤ 1.15*(high-low) := by
    unfold Pdev at hp₁ hp₂
    exact from_split hp₁ hp₂ (by linarith [hc hr.aBox hr.uBox]) (by norm_num)
      (by linarith [hc hr.aBox hr.uBox])
  have hW : |Real.sin (z-y)| ≤ 1.15*(high-low) := by
    unfold Qdev at hq₁ hq₂
    exact from_split hq₁ hq₂ (by linarith [hc hr.bBox hr.vBox]) (by norm_num)
      (by linarith [hc hr.bBox hr.vBox])
  have hD : |Real.sin (y-x)| ≤ 0.575*(high-low) := by
    unfold Rdev at hr₁ hr₂
    exact from_split hr₁ hr₂ (by linarith [hc hr.uBox hr.vBox,hc hr.vBox hr.uBox])
      (by norm_num) (by linarith [hc hr.uBox hr.vBox,hc hr.vBox hr.uBox])
  have hY : |Real.sin y| ≤ 1.73*(high-low) := by
    have ht := sin_add_bound x (y-x)
    rw [show x+(y-x)=y by ring] at ht
    linarith
  have hZ : |Real.sin z| ≤ 2.88*(high-low) := by
    have ht := sin_add_bound y (z-y)
    rw [show y+(z-y)=z by ring] at ht
    linarith
  exact ⟨hn,hx,hy,hz,dd,ww,hX,hY,hZ,hD,hW,hl,⟨by linarith [hr₁.1,hr₂.1],by linarith [hr₁.2,hr₂.2]⟩,
    ⟨by linarith [hp₁.1,hp₂.1],by linarith [hp₁.2,hp₂.2]⟩,
    ⟨by linarith [hq₁.1,hq₂.1],by linarith [hq₁.2,hq₂.2]⟩⟩


lemma abs_shift_pair {s t s₀ t₀ lo hi : ℝ} (hs : lo ≤ s ∧ s ≤ hi)
    (ht : lo ≤ t ∧ t ≤ hi) : |s₀-t₀| ≤ |s-s₀|+|t-t₀|+(hi-lo) := by
  have h₁ := abs_add_le (s₀-s) (s-t+(t-t₀))
  have h₂ := abs_add_le (s-t) (t-t₀)
  rw [show s₀-s+(s-t+(t-t₀)) = s₀-t₀ by ring, abs_sub_comm s₀ s] at h₁
  linarith [abs_sub_of_bounds hs ht]

lemma trig_err {c t C A B : ℝ} (hc : 0 ≤ c) (hc' : c ≤ C)
    (ht : |t| ≤ 0.056) (ha : |Real.sin t| ≤ A) (hb : |Real.sin t| ≤ B) :
    c*(1-Real.cos t) ≤ C*0.501*A*B := by
  have h₁ := mul_le_mul_of_nonneg_right hc' (cos_small ht).1
  have h₂ := mul_le_mul_of_nonneg_left (cos_small ht).2 (hc.trans hc')
  have h₃ := mul_le_mul_of_nonneg_left (sq_cap ha hb) (mul_nonneg (hc.trans hc') (by norm_num : (0:ℝ) ≤ 0.501))
  nlinarith

structure ShiftData (a b u v x y z Δ : ℝ) : Prop where
  errLR : |L a b z - L0 a b| + |R u v x y - R0 u v| ≤ 0.022*Δ
  errR : |R u v x y - R0 u v| ≤ 0.0065*Δ
  errPQ : |P a u x - P0 a u| + |Q b v y z - Q0 b v| ≤ 0.018*Δ
  lr : |L0 a b-R0 u v| ≤ 1.022*Δ
  pq : |P0 a u-Q0 b v| ≤ 1.018*Δ
  lm : |(P0 a u+Q0 b v)/2-L0 a b| ≤ 1.04*Δ
  rm : |(P0 a u+Q0 b v)/2-R0 u v| ≤ 1.04*Δ

set_option maxHeartbeats 1500000 in
theorem shifts {a b u v x y z low high : ℝ} (h : RadiusData a b u v)
    (g : AngleData a b u v x y z low high) : ShiftData a b u v x y z (high-low) := by
  have hL₀ := product_box h.aBox h.bBox
  have hR₀ := L0_box h.uBox h.vBox
  change 0.26 ≤ R0 u v ∧ R0 u v ≤ 0.398 at hR₀
  have hP₀ := product_box h.aBox h.uBox
  have hQ₀ := product_box h.bBox h.vBox
  have hcx : |x| ≤ (0.056:ℝ) := by linarith [g.xBound]
  have hcz : |z| ≤ (0.056:ℝ) := by linarith [g.zBound]
  have hL : |L a b z-L0 a b| ≤ 0.368*0.501*0.028*(2.88*(high-low)) := by
    rw [show L a b z-L0 a b = a*b*(1-Real.cos z) by unfold L L0; ring,
      abs_of_nonneg (mul_nonneg hL₀.1 (cos_small hcz).1)]
    exact trig_err hL₀.1 hL₀.2 hcz ((Real.abs_sin_le_abs (x := _)).trans g.zBound) g.sz
  have hR : |R u v x y-R0 u v| ≤ 0.398*0.501*0.056*(0.575*(high-low)) := by
    rw [show R u v x y-R0 u v = -(R0 u v*(1-Real.cos (y-x))) by unfold R; ring,
      abs_neg,abs_of_nonneg (mul_nonneg (by linarith [hR₀.1]) (cos_small g.dBound).1)]
    exact trig_err (by linarith [hR₀.1]) hR₀.2 g.dBound ((Real.abs_sin_le_abs (x := _)).trans g.dBound) g.sd
  have hP : |P a u x-P0 a u| ≤ 0.368*0.501*0.028*(1.15*(high-low)) := by
    rw [show P a u x-P0 a u = -(a*u*(1-Real.cos x)) by unfold P P0; ring,
      abs_neg,abs_of_nonneg (mul_nonneg hP₀.1 (cos_small hcx).1)]
    exact trig_err hP₀.1 hP₀.2 hcx ((Real.abs_sin_le_abs (x := _)).trans g.xBound) g.sx
  have hQ : |Q b v y z-Q0 b v| ≤ 0.368*0.501*0.056*(1.15*(high-low)) := by
    rw [show Q b v y z-Q0 b v = -(b*v*(1-Real.cos (z-y))) by unfold Q Q0; ring,
      abs_neg,abs_of_nonneg (mul_nonneg hQ₀.1 (cos_small g.wBound).1)]
    exact trig_err hQ₀.1 hQ₀.2 g.wBound ((Real.abs_sin_le_abs (x := _)).trans g.wBound) g.sw
  have hLR : |L a b z-L0 a b| + |R u v x y-R0 u v| ≤ 0.022*(high-low) := by linarith [g.spread]
  have hPQ : |P a u x-P0 a u| + |Q b v y z-Q0 b v| ≤ 0.018*(high-low) := by linarith [g.spread]
  refine ⟨hLR,by linarith [g.spread],hPQ,?_,?_,?_,?_⟩
  · linarith [abs_shift_pair (s₀:=L0 a b) (t₀:=R0 u v) g.lBox g.rBox]
  · linarith [abs_shift_pair (s₀:=P0 a u) (t₀:=Q0 b v) g.pBox g.qBox]
  · have hPL := abs_shift_pair (s₀:=P0 a u) (t₀:=L0 a b) g.pBox g.lBox
    have hQL := abs_shift_pair (s₀:=Q0 b v) (t₀:=L0 a b) g.qBox g.lBox
    have hm := abs_add_le (P0 a u-L0 a b) (Q0 b v-L0 a b)
    rw [show (P0 a u+Q0 b v)/2-L0 a b = ((P0 a u-L0 a b)+(Q0 b v-L0 a b))/2 by ring,abs_div]
    norm_num
    linarith [abs_nonneg (R u v x y-R0 u v),g.spread]
  · have hPR := abs_shift_pair (s₀:=P0 a u) (t₀:=R0 u v) g.pBox g.rBox
    have hQR := abs_shift_pair (s₀:=Q0 b v) (t₀:=R0 u v) g.qBox g.rBox
    have hm := abs_add_le (P0 a u-R0 u v) (Q0 b v-R0 u v)
    rw [show (P0 a u+Q0 b v)/2-R0 u v = ((P0 a u-R0 u v)+(Q0 b v-R0 u v))/2 by ring,abs_div]
    norm_num
    linarith [abs_nonneg (L a b z-L0 a b),g.spread]

lemma edgeAverage_formula (a b u v x y z : ℝ) :
    edgeAverage (edgeVals a b u v x y z) =
      (L a b z + R u v x y + (P a u x+Q b v y z)/2)/3 := by
  rw [edgeAverage_values]
  simp [edgeVals] <;> ring

lemma heightLin_lower {a b u v x y z low high : ℝ} (h : RadiusData a b u v)
    (g : AngleData a b u v x y z low high) : 0.298 ≤ heightLin a b u v x y z := by
  have hz : 0 ≤ b^2*Real.sin z^2 := by positivity
  have hX : (1-2*u^2)*Real.sin x^2 ≤ (0.028:ℝ)^2 := by
    rw [sq (0.028 : ℝ)]
    refine le_trans ?_ (sq_cap ((Real.abs_sin_le_abs (x := _)).trans g.xBound)
      ((Real.abs_sin_le_abs (x := _)).trans g.xBound))
    nlinarith [sq_nonneg u, sq_nonneg (Real.sin x), mul_nonneg (sq_nonneg u) (sq_nonneg (Real.sin x))]
  have hY : (1-2*v^2)*Real.sin y^2 ≤ (0.028:ℝ)^2 := by
    rw [sq (0.028 : ℝ)]
    refine le_trans ?_ (sq_cap ((Real.abs_sin_le_abs (x := _)).trans g.yBound)
      ((Real.abs_sin_le_abs (x := _)).trans g.yBound))
    nlinarith [sq_nonneg v, sq_nonneg (Real.sin y), mul_nonneg (sq_nonneg v) (sq_nonneg (Real.sin y))]
  unfold heightLin nprime ell
  linarith [radius_sq h.aBox,radius_sq h.bBox,radius_sq h.uBox,radius_sq h.vBox]


end
end Sphere.Work.M722
