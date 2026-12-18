import SphereWork.M722.Angles

namespace Sphere.Work.M722
open Sphere.Tasks
noncomputable section

def curvature (L : ℝ) := (1-L)/(1+L)

lemma curvature_box {L : ℝ} (h : 0.26 ≤ L ∧ L ≤ 0.398) :
    0.42 ≤ curvature L ∧ curvature L ≤ 0.60 := by
  have hp : 0 < 1+L := by linarith [h.1]
  unfold curvature
  refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩ <;> linarith [h.1,h.2]

private lemma curvature_diff {L R : ℝ} (hL : 0.26 ≤ L) (hR : 0.26 ≤ R) :
    |curvature L-curvature R| ≤ 1.28*|L-R| := by
  have hL' : 0 < 1+L := by linarith
  have hR' : 0 < 1+R := by linarith
  have he : curvature L-curvature R = 2*(R-L)/((1+L)*(1+R)) := by
    unfold curvature
    field_simp [ne_of_gt hL', ne_of_gt hR']
    <;> ring
  have hp := mul_pos hL' hR'
  rw [he,abs_div,abs_of_pos hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm R L]
  apply (div_le_iff₀ hp).mpr
  have hP : (1.26:ℝ)^2 ≤ (1+L)*(1+R) := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by norm_num) hL'.le
  have hq : 2 ≤ 1.28*((1+L)*(1+R)) := by linarith
  have hm := mul_le_mul_of_nonneg_left hq (abs_nonneg (L-R))
  nlinarith

lemma curvature_identity {a b : ℝ} (ha : radiusBox a) (hb : radiusBox b) :
    (a+b)^2 = 2*(1-L0 a b)-curvature (L0 a b)*(a-b)^2 := by
  have hr₁ := rim_sq (radius_unit ha)
  have hr₂ := rim_sq (radius_unit hb)
  have hh : (1+L0 a b)*(a+b)^2+(1-L0 a b)*(a-b)^2 =
      2*(1-L0 a b)*(1+L0 a b) := by
    unfold L0
    linear_combination 2 * (rimRadius b)^2 * hr₁ + 2*(1-a^2)*hr₂
  have hp : (1+L0 a b) ≠ 0 := by linarith [(L0_box ha hb).1]
  unfold curvature
  field_simp [hp]
  <;> linarith [hh]

def defect (a b u v : ℝ) :=
  curvature (L0 a b)*(a-b)^2+curvature (R0 u v)*(v-u)^2+
    2*(a-b)*(v-u)+((a+b)-(u+v))^2

lemma relation_L (a b u v : ℝ) (hl : (a+b)^2 = 2*(1-L0 a b)-curvature (L0 a b)*(a-b)^2)
    (hr : (u+v)^2 = 2*(1-R0 u v)-curvature (R0 u v)*(v-u)^2) :
    (P0 a u+Q0 b v)/2 = 1/2-(L0 a b+R0 u v)/4-defect a b u v/8 := by
  unfold defect P0 Q0
  linear_combination hl/8 + hr/8

lemma relation_ell (a b : ℝ) (hl : (a+b)^2 = 2*(1-L0 a b)-curvature (L0 a b)*(a-b)^2) :
    ell a b = 1/3-L0 a b+(1-curvature (L0 a b))*(a-b)^2/2 := by
  unfold ell
  linear_combination hl/2

structure RadialData (a b u v Δ : ℝ) : Prop where
  eBound : |(a+b)-(u+v)| ≤ Δ
  eCap : |(a+b)-(u+v)| ≤ 0.112
  tBound : |(a-b)-(v-u)| ≤ 2*Δ
  quadDiff : |(a-b)^2-(v-u)^2| ≤ 0.112*|(a-b)-(v-u)|
  lSq : (a+b)^2 = 2*(1-L0 a b)-curvature (L0 a b)*(a-b)^2
  rSq : (u+v)^2 = 2*(1-R0 u v)-curvature (R0 u v)*(v-u)^2
  mEq : (P0 a u+Q0 b v)/2 = 1/2-(L0 a b+R0 u v)/4-defect a b u v/8
  ellEq : ell a b = 1/3-L0 a b+(1-curvature (L0 a b))*(a-b)^2/2
  nEq : ell u v = 1/3-R0 u v+(1-curvature (R0 u v))*(v-u)^2/2

set_option maxHeartbeats 2000000 in
theorem radial_data {a b u v x y z Δ : ℝ} (h : RadiusData a b u v)
    (g : ShiftData a b u v x y z Δ) :
    RadialData a b u v Δ := by
  let E := a+b
  let J := u+v
  let r := a-b
  let s := v-u
  let e := |E-J|
  let t := |r-s|
  let L' := L0 a b
  let R' := R0 u v
  let k := curvature L'
  let f := curvature R'
  have hE : (1.098:ℝ) ≤ E := by dsimp [E]; linarith [h.aBox.1,h.bBox.1]
  have hJ : (1.098:ℝ) ≤ J := by dsimp [J]; linarith [h.uBox.1,h.vBox.1]
  have hr : |r| ≤ (0.056:ℝ) := h.abDiff
  have hs : |s| ≤ (0.056:ℝ) := h.uvDiff
  have he : e ≤ (0.112:ℝ) := by
    change |(a+b)-(u+v)| ≤ _
    rw [show (a+b)-(u+v)=(a-u)+(b-v) by ring]
    linarith [abs_add_le (a-u) (b-v),h.auDiff,h.bvDiff]
  have hq : |r^2-s^2| ≤ 0.112*t := by
    rw [show r^2-s^2=(r-s)*(r+s) by ring,abs_mul]
    exact (mul_le_mul_of_nonneg_left (by linarith [abs_add_le r s] : |r+s| ≤ 0.112)
      (abs_nonneg (r-s))).trans_eq (by dsimp [t]; ring)
  have hl : E^2 = 2*(1-L')-k*r^2 := curvature_identity h.aBox h.bBox
  have hR : J^2 = 2*(1-R')-f*s^2 := by
    simpa [J,R',f,s,R0,show (u-v)^2=(v-u)^2 by ring] using curvature_identity h.uBox h.vBox
  have hk : (0.42:ℝ) ≤ k ∧ k ≤ 0.60 := curvature_box (L0_box h.aBox h.bBox)
  have hf : (0.42:ℝ) ≤ f ∧ f ≤ 0.60 := curvature_box (L0_box h.uBox h.vBox)
  have hd : |L'-R'| ≤ 1.022*Δ := g.lr
  have heD : e ≤ 0.934*Δ+0.031*t := by
    have hdif := curvature_diff (L0_box h.aBox h.bBox).1 (L0_box h.uBox h.vBox).1
    change |k-f| ≤ 1.28*|L'-R'| at hdif
    have hquad : |k*r^2-f*s^2| ≤ (1.28*|L'-R'|)*(0.056:ℝ)^2+0.60*(0.112*t) := by
      rw [show k*r^2-f*s^2 = (k-f)*r^2+f*(r^2-s^2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r),abs_of_nonneg (by linarith [hf.1] : 0 ≤ f)]
      exact add_le_add (mul_le_mul hdif (by simpa [sq] using sq_cap hr hr) (sq_nonneg _) (by positivity))
        (mul_le_mul hf.2 hq (abs_nonneg _) (by norm_num))
    have hlhs : 2.196*e ≤ |E^2-J^2| := by
      rw [show E^2-J^2=(E-J)*(E+J) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ E+J)]
      have hm := mul_le_mul_of_nonneg_left (show (2.196:ℝ) ≤ E+J by linarith) (abs_nonneg (E-J))
      dsimp [e]
      linarith
    have hright : |E^2-J^2| ≤ 2*|L'-R'|+|k*r^2-f*s^2| := by
      rw [show E^2-J^2 = -(2*(L'-R')) + -(k*r^2-f*s^2) by linarith [hl,hR]]
      simpa only [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] using abs_add_le (-(2*(L'-R'))) (-(k*r^2-f*s^2))
    have hn : 0 ≤ Δ := by linarith [abs_nonneg (L'-R')]
    have ht : 0 ≤ t := abs_nonneg _
    linarith
  have htD : t ≤ 1.86*Δ+0.052*e := by
    have heq : r*J-s*E = 2*(P0 a u-Q0 b v) := by unfold r s E J P0 Q0; ring
    have h₀ : 1.098*t ≤ |(r-s)*E| := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ E)]
      have hm := mul_le_mul_of_nonneg_left hE (abs_nonneg (r-s))
      dsimp [t]
      linarith
    have h₁ : |(r-s)*E| ≤ 2*|P0 a u-Q0 b v|+|r| * e := by
      rw [show (r-s)*E = (r*J-s*E)+r*(E-J) by ring]
      have hm := abs_add_le (r*J-s*E) (r*(E-J))
      rw [heq,abs_mul (2:ℝ),abs_mul r] at hm
      norm_num at hm
      rw [heq]
      exact hm
    have h₂ := mul_le_mul_of_nonneg_right hr (abs_nonneg (E-J))
    change |r| * e ≤ 0.056*e at h₂
    have h₃ := g.pq
    have hn : 0 ≤ Δ := by linarith [abs_nonneg (P0 a u-Q0 b v)]
    have hen : 0 ≤ e := abs_nonneg _
    linarith
  have hn : 0 ≤ Δ := by linarith [abs_nonneg (L'-R')]
  have hε : e ≤ Δ := by linarith
  have hτ : t ≤ 2*Δ := by linarith
  refine ⟨hε,he,hτ,hq,hl,hR,relation_L a b u v hl hR,relation_ell a b hl,?_⟩
  simpa [R0,show (u-v)^2=(v-u)^2 by ring] using relation_ell u v
    (by simpa [J,R',f,s,R0,show (u-v)^2=(v-u)^2 by ring] using hR)

end
end Sphere.Work.M722
