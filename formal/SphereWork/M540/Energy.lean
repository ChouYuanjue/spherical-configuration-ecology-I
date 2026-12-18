import SphereWork.M540.Geometry

namespace Sphere.Work.M540

open Sphere Sphere.Tasks Set Filter Topology
open scoped BigOperators RealInnerProductSpace
noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

structure RingData where
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ
  co : ℝ
  si : ℝ

structure RingGood (P : RingData) : Prop where
  aa : 0 ≤ 1-P.a^2
  bb : 0 ≤ 1-P.b^2
  dd : 0 ≤ 1-P.d^2
  ee : 0 ≤ 1-P.e^2
  circle : P.co^2+P.si^2=1

def ringCoords (P : RingData) : Points 8 :=
  ![xyz (radius P.a) (0) (P.a),
    xyz (radius P.b*P.co) (radius P.b*P.si) (-P.b),
    xyz (0) (radius P.d) (P.d),
    xyz (-(radius P.e*P.si)) (radius P.e*P.co) (-P.e),
    xyz (-radius P.a) (0) (P.a),
    xyz (-(radius P.b*P.co)) (-(radius P.b*P.si)) (-P.b),
    xyz (0) (-radius P.d) (P.d),
    xyz (radius P.e*P.si) (-(radius P.e*P.co)) (-P.e)]

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁,xyz x₂ y₂ z₂⟫ = x₁*x₂+y₁*y₂+z₁*z₂ := by
  simp only [xyz, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  change x₂*x₁+y₂*y₁+z₂*z₁ = _
  ring

private lemma cosThree : Real.cos (3*Real.pi/2) = 0 := by
  rw [show 3*Real.pi/2 = Real.pi+Real.pi/2 by ring, Real.cos_add, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

private lemma sinThree : Real.sin (3*Real.pi/2) = -1 := by
  rw [show 3*Real.pi/2 = Real.pi+Real.pi/2 by ring, Real.sin_add, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

private def ringPolar (a b d e θ : ℝ) : Points 8 :=
  ![polar a 0,polar (-b) θ,polar d (Real.pi/2),polar (-e) (θ+Real.pi/2),
    polar a Real.pi,polar (-b) (θ+Real.pi),polar d (3*Real.pi/2),polar (-e) (θ+3*Real.pi/2)]

lemma polar_chart (a b d e θ : ℝ) :
    ringPolar a b d e θ = ringCoords ⟨a,b,d,e,Real.cos θ,Real.sin θ⟩ := by
  let P : RingData := ⟨a,b,d,e,Real.cos θ,Real.sin θ⟩
  funext i
  fin_cases i
  · change polar a 0 = xyz (radius P.a) (0) (P.a)
    simp only [P,polar,radius,neg_sq,Real.cos_add,Real.sin_add,Real.cos_zero,Real.sin_zero,
      Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_pi,Real.sin_pi,cosThree,sinThree] <;> congr 1 <;> ring
  · change polar (-b) θ = xyz (radius P.b*P.co) (radius P.b*P.si) (-P.b)
    simp only [P,polar,radius,neg_sq,Real.cos_add,Real.sin_add,Real.cos_zero,Real.sin_zero,
      Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_pi,Real.sin_pi,cosThree,sinThree] <;> congr 1 <;> ring
  · change polar d (Real.pi/2) = xyz (0) (radius P.d) (P.d)
    simp only [P,polar,radius,neg_sq,Real.cos_add,Real.sin_add,Real.cos_zero,Real.sin_zero,
      Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_pi,Real.sin_pi,cosThree,sinThree] <;> congr 1 <;> ring
  · change polar (-e) (θ+Real.pi/2) = xyz (-(radius P.e*P.si)) (radius P.e*P.co) (-P.e)
    simp only [P,polar,radius,neg_sq,Real.cos_add,Real.sin_add,Real.cos_zero,Real.sin_zero,
      Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_pi,Real.sin_pi,cosThree,sinThree] <;> congr 1 <;> ring
  · change polar a Real.pi = xyz (-radius P.a) (0) (P.a)
    simp only [P,polar,radius,neg_sq,Real.cos_add,Real.sin_add,Real.cos_zero,Real.sin_zero,
      Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_pi,Real.sin_pi,cosThree,sinThree] <;> congr 1 <;> ring
  · change polar (-b) (θ+Real.pi) = xyz (-(radius P.b*P.co)) (-(radius P.b*P.si)) (-P.b)
    simp only [P,polar,radius,neg_sq,Real.cos_add,Real.sin_add,Real.cos_zero,Real.sin_zero,
      Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_pi,Real.sin_pi,cosThree,sinThree] <;> congr 1 <;> ring
  · change polar d (3*Real.pi/2) = xyz (0) (-radius P.d) (P.d)
    simp only [P,polar,radius,neg_sq,Real.cos_add,Real.sin_add,Real.cos_zero,Real.sin_zero,
      Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_pi,Real.sin_pi,cosThree,sinThree] <;> congr 1 <;> ring
  · change polar (-e) (θ+3*Real.pi/2) = xyz (radius P.e*P.si) (-(radius P.e*P.co)) (-P.e)
    simp only [P,polar,radius,neg_sq,Real.cos_add,Real.sin_add,Real.cos_zero,Real.sin_zero,
      Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_pi,Real.sin_pi,cosThree,sinThree] <;> congr 1 <;> ring

lemma inHalf_chart (M u v ψ : ℝ) :
    inHalf M u v ψ = ringCoords
      ⟨Real.sqrt M*Real.exp u, Real.sqrt M*Real.exp v, Real.sqrt M*Real.exp (-u),
        Real.sqrt M*Real.exp (-v), Real.cos (Real.pi/4+ψ), Real.sin (Real.pi/4+ψ)⟩ :=
  polar_chart _ _ _ _ _

def pairSum (f : ℝ → ℝ) (x y c : ℝ) : ℝ :=
  2*(f (-x*y + radius x*radius y*c)+f (-x*y - radius x*radius y*c))

def ringEnergy (f : ℝ → ℝ) (P : RingData) : ℝ :=
  f (2*P.a^2-1)+f (2*P.d^2-1)+f (2*P.b^2-1)+f (2*P.e^2-1)+
  4*f (P.a*P.d)+4*f (P.b*P.e)+
  pairSum f P.a P.b P.co + pairSum f P.a P.e P.si +
  pairSum f P.d P.b P.si + pairSum f P.d P.e P.co

private lemma sum_pairs_eight (F : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) = F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6 + F 0 7 + F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6 + F 1 7 + F 2 3 + F 2 4 + F 2 5 + F 2 6 + F 2 7 + F 3 4 + F 3 5 + F 3 6 + F 3 7 + F 4 5 + F 4 6 + F 4 7 + F 5 6 + F 5 7 + F 6 7 := by
  simp only [Fin.sum_univ_eight,Finset.sum_filter,Fin.lt_def,Fin.isValue,
    Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3 : Fin 8).val = 3 from rfl,show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl,show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num; ring

lemma edge_sum (f : ℝ → ℝ) (P : RingData) (H : RingGood P) :
    Energy (dot f) (ringCoords P) = ringEnergy f P := by
  have ha : radius P.a^2 = 1-P.a^2 := Real.sq_sqrt H.aa
  have hb : radius P.b^2 = 1-P.b^2 := Real.sq_sqrt H.bb
  have hd : radius P.d^2 = 1-P.d^2 := Real.sq_sqrt H.dd
  have he : radius P.e^2 = 1-P.e^2 := Real.sq_sqrt H.ee
  have h01 : ⟪ringCoords P 0,ringCoords P 1⟫ = -P.a*P.b + radius P.a*radius P.b*P.co := by
    change ⟪xyz (radius P.a) (0) (P.a),xyz (radius P.b*P.co) (radius P.b*P.si) (-P.b)⟫ = _
    rw [inner_xyz]
    ring
  have h02 : ⟪ringCoords P 0,ringCoords P 2⟫ = P.a*P.d := by
    change ⟪xyz (radius P.a) (0) (P.a),xyz (0) (radius P.d) (P.d)⟫ = _
    rw [inner_xyz]
    ring
  have h03 : ⟪ringCoords P 0,ringCoords P 3⟫ = -P.a*P.e - radius P.a*radius P.e*P.si := by
    change ⟪xyz (radius P.a) (0) (P.a),xyz (-(radius P.e*P.si)) (radius P.e*P.co) (-P.e)⟫ = _
    rw [inner_xyz]
    ring
  have h04 : ⟪ringCoords P 0,ringCoords P 4⟫ = 2*P.a^2-1 := by
    change ⟪xyz (radius P.a) (0) (P.a),xyz (-radius P.a) (0) (P.a)⟫ = _
    rw [inner_xyz]
    linear_combination -ha
  have h05 : ⟪ringCoords P 0,ringCoords P 5⟫ = -P.a*P.b - radius P.a*radius P.b*P.co := by
    change ⟪xyz (radius P.a) (0) (P.a),xyz (-(radius P.b*P.co)) (-(radius P.b*P.si)) (-P.b)⟫ = _
    rw [inner_xyz]
    ring
  have h06 : ⟪ringCoords P 0,ringCoords P 6⟫ = P.a*P.d := by
    change ⟪xyz (radius P.a) (0) (P.a),xyz (0) (-radius P.d) (P.d)⟫ = _
    rw [inner_xyz]
    ring
  have h07 : ⟪ringCoords P 0,ringCoords P 7⟫ = -P.a*P.e + radius P.a*radius P.e*P.si := by
    change ⟪xyz (radius P.a) (0) (P.a),xyz (radius P.e*P.si) (-(radius P.e*P.co)) (-P.e)⟫ = _
    rw [inner_xyz]
    ring
  have h12 : ⟪ringCoords P 1,ringCoords P 2⟫ = -P.d*P.b + radius P.d*radius P.b*P.si := by
    change ⟪xyz (radius P.b*P.co) (radius P.b*P.si) (-P.b),xyz (0) (radius P.d) (P.d)⟫ = _
    rw [inner_xyz]
    ring
  have h13 : ⟪ringCoords P 1,ringCoords P 3⟫ = P.b*P.e := by
    change ⟪xyz (radius P.b*P.co) (radius P.b*P.si) (-P.b),xyz (-(radius P.e*P.si)) (radius P.e*P.co) (-P.e)⟫ = _
    rw [inner_xyz]
    ring
  have h14 : ⟪ringCoords P 1,ringCoords P 4⟫ = -P.a*P.b - radius P.a*radius P.b*P.co := by
    change ⟪xyz (radius P.b*P.co) (radius P.b*P.si) (-P.b),xyz (-radius P.a) (0) (P.a)⟫ = _
    rw [inner_xyz]
    ring
  have h15 : ⟪ringCoords P 1,ringCoords P 5⟫ = 2*P.b^2-1 := by
    change ⟪xyz (radius P.b*P.co) (radius P.b*P.si) (-P.b),xyz (-(radius P.b*P.co)) (-(radius P.b*P.si)) (-P.b)⟫ = _
    rw [inner_xyz]
    linear_combination -(radius P.b)^2*H.circle - hb
  have h16 : ⟪ringCoords P 1,ringCoords P 6⟫ = -P.d*P.b - radius P.d*radius P.b*P.si := by
    change ⟪xyz (radius P.b*P.co) (radius P.b*P.si) (-P.b),xyz (0) (-radius P.d) (P.d)⟫ = _
    rw [inner_xyz]
    ring
  have h17 : ⟪ringCoords P 1,ringCoords P 7⟫ = P.b*P.e := by
    change ⟪xyz (radius P.b*P.co) (radius P.b*P.si) (-P.b),xyz (radius P.e*P.si) (-(radius P.e*P.co)) (-P.e)⟫ = _
    rw [inner_xyz]
    ring
  have h23 : ⟪ringCoords P 2,ringCoords P 3⟫ = -P.d*P.e + radius P.d*radius P.e*P.co := by
    change ⟪xyz (0) (radius P.d) (P.d),xyz (-(radius P.e*P.si)) (radius P.e*P.co) (-P.e)⟫ = _
    rw [inner_xyz]
    ring
  have h24 : ⟪ringCoords P 2,ringCoords P 4⟫ = P.a*P.d := by
    change ⟪xyz (0) (radius P.d) (P.d),xyz (-radius P.a) (0) (P.a)⟫ = _
    rw [inner_xyz]
    ring
  have h25 : ⟪ringCoords P 2,ringCoords P 5⟫ = -P.d*P.b - radius P.d*radius P.b*P.si := by
    change ⟪xyz (0) (radius P.d) (P.d),xyz (-(radius P.b*P.co)) (-(radius P.b*P.si)) (-P.b)⟫ = _
    rw [inner_xyz]
    ring
  have h26 : ⟪ringCoords P 2,ringCoords P 6⟫ = 2*P.d^2-1 := by
    change ⟪xyz (0) (radius P.d) (P.d),xyz (0) (-radius P.d) (P.d)⟫ = _
    rw [inner_xyz]
    linear_combination -hd
  have h27 : ⟪ringCoords P 2,ringCoords P 7⟫ = -P.d*P.e - radius P.d*radius P.e*P.co := by
    change ⟪xyz (0) (radius P.d) (P.d),xyz (radius P.e*P.si) (-(radius P.e*P.co)) (-P.e)⟫ = _
    rw [inner_xyz]
    ring
  have h34 : ⟪ringCoords P 3,ringCoords P 4⟫ = -P.a*P.e + radius P.a*radius P.e*P.si := by
    change ⟪xyz (-(radius P.e*P.si)) (radius P.e*P.co) (-P.e),xyz (-radius P.a) (0) (P.a)⟫ = _
    rw [inner_xyz]
    ring
  have h35 : ⟪ringCoords P 3,ringCoords P 5⟫ = P.b*P.e := by
    change ⟪xyz (-(radius P.e*P.si)) (radius P.e*P.co) (-P.e),xyz (-(radius P.b*P.co)) (-(radius P.b*P.si)) (-P.b)⟫ = _
    rw [inner_xyz]
    ring
  have h36 : ⟪ringCoords P 3,ringCoords P 6⟫ = -P.d*P.e - radius P.d*radius P.e*P.co := by
    change ⟪xyz (-(radius P.e*P.si)) (radius P.e*P.co) (-P.e),xyz (0) (-radius P.d) (P.d)⟫ = _
    rw [inner_xyz]
    ring
  have h37 : ⟪ringCoords P 3,ringCoords P 7⟫ = 2*P.e^2-1 := by
    change ⟪xyz (-(radius P.e*P.si)) (radius P.e*P.co) (-P.e),xyz (radius P.e*P.si) (-(radius P.e*P.co)) (-P.e)⟫ = _
    rw [inner_xyz]
    linear_combination -(radius P.e)^2*H.circle - he
  have h45 : ⟪ringCoords P 4,ringCoords P 5⟫ = -P.a*P.b + radius P.a*radius P.b*P.co := by
    change ⟪xyz (-radius P.a) (0) (P.a),xyz (-(radius P.b*P.co)) (-(radius P.b*P.si)) (-P.b)⟫ = _
    rw [inner_xyz]
    ring
  have h46 : ⟪ringCoords P 4,ringCoords P 6⟫ = P.a*P.d := by
    change ⟪xyz (-radius P.a) (0) (P.a),xyz (0) (-radius P.d) (P.d)⟫ = _
    rw [inner_xyz]
    ring
  have h47 : ⟪ringCoords P 4,ringCoords P 7⟫ = -P.a*P.e - radius P.a*radius P.e*P.si := by
    change ⟪xyz (-radius P.a) (0) (P.a),xyz (radius P.e*P.si) (-(radius P.e*P.co)) (-P.e)⟫ = _
    rw [inner_xyz]
    ring
  have h56 : ⟪ringCoords P 5,ringCoords P 6⟫ = -P.d*P.b + radius P.d*radius P.b*P.si := by
    change ⟪xyz (-(radius P.b*P.co)) (-(radius P.b*P.si)) (-P.b),xyz (0) (-radius P.d) (P.d)⟫ = _
    rw [inner_xyz]
    ring
  have h57 : ⟪ringCoords P 5,ringCoords P 7⟫ = P.b*P.e := by
    change ⟪xyz (-(radius P.b*P.co)) (-(radius P.b*P.si)) (-P.b),xyz (radius P.e*P.si) (-(radius P.e*P.co)) (-P.e)⟫ = _
    rw [inner_xyz]
    ring
  have h67 : ⟪ringCoords P 6,ringCoords P 7⟫ = -P.d*P.e + radius P.d*radius P.e*P.co := by
    change ⟪xyz (0) (-radius P.d) (P.d),xyz (radius P.e*P.si) (-(radius P.e*P.co)) (-P.e)⟫ = _
    rw [inner_xyz]
    ring
  unfold Energy dot ringEnergy pairSum
  simp only [sum_pairs_eight,h01,h02,h03,h04,h05,h06,h07,h12,h13,h14,h15,h16,h17,h23,h24,h25,h26,h27,h34,h35,h36,h37,h45,h46,h47,h56,h57,h67]
  ring

def curveData (v : ℝ) : RingData := ⟨a v,b v,d v,e v,cc v,sc v⟩
def heightData (v : ℝ) : RingData :=
  ⟨b v,Real.sqrt codeQ,e v,Real.sqrt codeQ,Real.sqrt 2/2,Real.sqrt 2/2⟩

private lemma curve_param (v : ℝ) (h : Good v) :
    alongCurve codeQ v = ringCoords (curveData v) := by
  have hL : curveU codeQ v = Real.log (Real.sqrt codeQ / d v) := by
    unfold curveU
    rw [← d_eq_curveD]
  have hs := Real.sqrt_pos.2 q_pos
  have hp := div_pos hs h.dpos
  have ha : Real.sqrt codeQ * Real.exp (curveU codeQ v) = a v := by
    rw [hL,Real.exp_log hp]
    unfold a
    rw [← mul_div_assoc, ← sq, Real.sq_sqrt q_pos.le]
  have hd : Real.sqrt codeQ * Real.exp (-curveU codeQ v) = d v := by
    rw [hL,Real.exp_neg,Real.exp_log hp]
    field_simp [hs.ne',h.dpos.ne']
  have ht : Real.pi/4+curvePsi codeQ v = Real.arccos (cc v) := by
    unfold curvePsi cc radius e
    rw [← d_eq_curveD]
    ring
  rcases sat_angles v h with ⟨hc,hsin⟩
  unfold alongCurve curveData
  rw [inHalf_chart,ha,hd,ht,hc,hsin] <;> rfl

lemma curve_energy_eq (f : ℝ → ℝ) :
    curveEnergy f codeQ =ᶠ[𝓝 0] (fun v => ringEnergy f (curveData v)) := by
  filter_upwards [good_near] with v hv
  have hP : RingGood (curveData v) :=
    ⟨hv.aa.le,hv.bb.le,hv.dd.le,hv.ee.le,sin_cos_sq v hv⟩
  unfold curveEnergy
  rw [curve_param v hv]
  exact edge_sum f (curveData v) hP

private lemma height_param (v : ℝ) : inHalf codeQ v 0 0 = ringCoords (heightData v) := by
  unfold heightData b e
  rw [inHalf_chart]
  simp only [neg_zero,Real.exp_zero,mul_one,add_zero,Real.cos_pi_div_four,Real.sin_pi_div_four] <;> rfl

lemma height_energy_eq (f : ℝ → ℝ) :
    (fun v => Energy (dot f) (inHalf codeQ v 0 0)) =ᶠ[𝓝 0]
      (fun v => ringEnergy f (heightData v)) := by
  filter_upwards [good_near] with v hv
  have hq : 0 ≤ 1-Real.sqrt codeQ^2 := by
    rw [Real.sq_sqrt q_pos.le]
    exact sub_nonneg.2 q_lt_one.le
  have rtwo : Real.sqrt (2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (Real.sqrt 2/2)^2+(Real.sqrt 2/2)^2=1 := by nlinarith only [rtwo]
  have hP : RingGood (heightData v) := ⟨hv.bb.le,hq,hv.ee.le,hq,hc⟩
  rw [height_param]
  exact edge_sum f (heightData v) hP


/-- The two lower heights exchange under v ↦ -v; so do the chosen sine
and cosine. This gives actual local evenness, not merely an enclosure
containing zero for the odd coefficients. -/
lemma curve_even_energy (f : ℝ → ℝ) :
    (fun v => curveEnergy f codeQ (-v)) =ᶠ[𝓝 0] curveEnergy f codeQ := by
  have hv : ∀ᶠ v in 𝓝 0, curveEnergy f codeQ v = ringEnergy f (curveData v) :=
    curve_energy_eq f
  have hvn : Tendsto (fun v : ℝ => -v) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_neg.continuousAt : ContinuousAt (fun v : ℝ => -v) (0:ℝ)).tendsto)
  filter_upwards [hv,hvn.eventually hv] with v h hn
  have hb : b (-v) = e v := rfl
  have he : e (-v) = b v := by simp [e,b]
  have hk' : k (-v) = k v := by simp only [k,hb,he,add_comm (e v) (b v)]
  have hr : radicand (-v) = radicand v := by rw [radicand,radicand,hb,he,hk']; ring
  have hd : d (-v) = d v := by simp only [d,hr,hk']
  have ha : a (-v) = a v := by simp only [a,hd]
  have hc : cc (-v) = sc v := by simp only [cc,sc,hd,he]
  have hs : sc (-v) = cc v := by simp only [cc,sc,hd,hb]
  rw [h,hn]
  simp only [curveData,ringEnergy,hb,he,hd,ha,hc,hs,mul_comm (e v) (b v)]
  ring


end
end Sphere.Work.M540
