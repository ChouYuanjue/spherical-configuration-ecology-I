import SphereWork.M722.Radial

namespace Sphere.Work.M722
open Sphere.Tasks
noncomputable section

private lemma curvature_correction {T Δ D : ℝ} (hT : 0.26 ≤ T) (hΔ : 0 ≤ Δ) (hD : 0 ≤ D)
    (hL : 1/3-T ≤ 0.88*Δ+(2/15)*D) : curvature T-1/2 ≤ 1.06*Δ+0.16*D := by
  have hp : 0 < 2+2*T := by linarith
  have he : curvature T-1/2 = 3*(1/3-T)/(2+2*T) := by
    unfold curvature
    field_simp [ne_of_gt (show 0 < 1+T by linarith),ne_of_gt hp]
    <;> ring
  rw [he]
  apply (div_le_iff₀ hp).mpr
  have h := mul_le_mul_of_nonneg_left (show (2.52:ℝ) ≤ 2+2*T by linarith)
    (show 0 ≤ 1.06*Δ+0.16*D by positivity)
  nlinarith

set_option maxHeartbeats 2300000 in
private theorem large_radial {a b u v x y z Δ : ℝ}
    (h : RadiusData a b u v) (hS : ShiftData a b u v x y z Δ)
    (hR : RadialData a b u v Δ) (hbig : 0.1*(a-b)^2 ≤ Δ) :
    -0.010*Δ ≤
      (L0 a b+R0 u v+(P0 a u+Q0 b v)/2)/3 - 1/3 + (ell a b+ell u v)/4 := by
  let r := a-b
  let s := v-u
  let E := a+b
  let J := u+v
  let e := |E-J|
  let D := r^2+s^2
  let C := defect a b u v
  let k := curvature (L0 a b)
  let f := curvature (R0 u v)
  let M := (P0 a u+Q0 b v)/2
  have hΔ : 0 ≤ Δ := (mul_nonneg (by norm_num) (sq_nonneg (a-b))).trans hbig
  have hDn : 0 ≤ D := by unfold D; positivity
  have hD : D ≤ 20.23*Δ := by
    have hD' : |r^2-s^2| ≤ 0.112*(2*Δ) := le_trans hR.quadDiff
      (mul_le_mul_of_nonneg_left hR.tBound (by norm_num))
    have h₂ := (abs_le.mp hD').1
    change 0.1*r^2 ≤ Δ at hbig
    dsimp [D]
    linarith
  have hDc : D ≤ (0.006272:ℝ) := by
    dsimp [D]
    linarith [sq_cap h.abDiff h.abDiff,sq_cap h.uvDiff h.uvDiff]
  have hec : (E-J)^2 ≤ 0.112*Δ := sq_cap hR.eCap hR.eBound
  have hk : (0.42:ℝ) ≤ k ∧ k ≤ 0.60 := curvature_box (L0_box h.aBox h.bBox)
  have hf : (0.42:ℝ) ≤ f ∧ f ≤ 0.60 := curvature_box (L0_box h.uBox h.vBox)
  have hC : C ≤ 1.60*D+0.112*Δ := by
    have ha := mul_le_mul_of_nonneg_right hk.2 (sq_nonneg r)
    have hb := mul_le_mul_of_nonneg_right hf.2 (sq_nonneg s)
    change k*r^2+f*s^2+2*r*s+(E-J)^2 ≤ 1.60*D+0.112*Δ
    dsimp [D]
    nlinarith [sq_nonneg (r-s)]
  have hM : M = 1/2-(L0 a b+R0 u v)/4-C/8 := hR.mEq
  have hL : 1/3-L0 a b ≤ 0.88*Δ+(2/15)*D := by
    have hEq : (3/2:ℝ)*(1/3-L0 a b) = M-L0 a b+(R0 u v-L0 a b)/4+C/8 := by linarith
    have hL := (abs_le.mp hS.lm).2
    have hLR := (abs_le.mp hS.lr).1
    change M-L0 a b ≤ 1.04*Δ at hL
    linarith
  have hQ : 1/3-R0 u v ≤ 0.88*Δ+(2/15)*D := by
    have hEq : (3/2:ℝ)*(1/3-R0 u v) = M-R0 u v+(L0 a b-R0 u v)/4+C/8 := by linarith
    have hL := (abs_le.mp hS.rm).2
    have hLR := (abs_le.mp hS.lr).2
    change M-R0 u v ≤ 1.04*Δ at hL
    linarith
  have hk' : k-1/2 ≤ 1.06*Δ+0.16*D := curvature_correction (L0_box h.aBox h.bBox).1 hΔ hDn hL
  have hf' : f-1/2 ≤ 1.06*Δ+0.16*D := curvature_correction (L0_box h.uBox h.vBox).1 hΔ hDn hQ
  have hK : (k-1/2)*r^2+(f-1/2)*s^2 ≤ 0.006272*(1.06+0.16*20.23)*Δ := by
    have h₁ := mul_le_mul_of_nonneg_right hk' (sq_nonneg r)
    have h₂ := mul_le_mul_of_nonneg_right hf' (sq_nonneg s)
    have h₃ : (1.06*Δ+0.16*D)*D ≤ ((1.06+0.16*20.23)*Δ)*0.006272 :=
      mul_le_mul (by linarith) hDc hDn (by positivity)
    have heq : (1.06*Δ+0.16*D)*D = (1.06*Δ+0.16*D)*r^2+(1.06*Δ+0.16*D)*s^2 := by
      rw [show D=r^2+s^2 from rfl, mul_add]
    linarith
  have heq : (L0 a b+R0 u v+M)/3-1/3+(ell a b+ell u v)/4 =
      ((r-s)^2-(E-J)^2)/24-((k-1/2)*r^2+(f-1/2)*s^2)/6 := by
    have hel : ell a b = 1/3-L0 a b+(1-k)*r^2/2 := hR.ellEq
    have hen : ell u v = 1/3-R0 u v+(1-f)*s^2/2 := hR.nEq
    change M = 1/2-(L0 a b+R0 u v)/4-(k*r^2+f*s^2+2*r*s+(E-J)^2)/8 at hM
    linear_combination hel/4 + hen/4 + hM/3
  change -0.010*Δ ≤ _
  rw [show (P0 a u+Q0 b v)/2=M from rfl,heq]
  linarith [sq_nonneg (r-s)]

set_option maxHeartbeats 2200000 in
private theorem restore_angles {a b u v x y z low high : ℝ}
    (h : RadiusData a b u v) (g : AngleData a b u v x y z low high)
    (hS : ShiftData a b u v x y z (high-low)) :
    -0.008*(high-low) ≤ (L a b z+R u v x y+(P a u x+Q b v y z)/2)/3 -
      heightLin a b u v x y z -
      ((L0 a b+R0 u v+(P0 a u+Q0 b v)/2)/3-1/3+(ell a b+ell u v)/4) := by
  let Δ := high-low
  have hΔ : 0 ≤ Δ := g.spread
  have hR : -(0.0065*Δ) ≤ R u v x y - R0 u v := (abs_le.mp hS.errR).1
  have hPQ : -(0.018*Δ) ≤ (P a u x-P0 a u)+(Q b v y z-Q0 b v) :=
    (abs_le.mp ((abs_add_le _ _).trans hS.errPQ)).1
  have hx : 0 ≤ (1-2*u^2)*Real.sin x^2 :=
    mul_nonneg (by linarith [radius_sq h.uBox]) (sq_nonneg _)
  have hy : 0 ≤ (1-2*v^2)*Real.sin y^2 :=
    mul_nonneg (by linarith [radius_sq h.vBox]) (sq_nonneg _)
  have hz : Real.sin z^2 ≤ 2*(1-Real.cos z) := by
    nlinarith [Real.sin_sq_add_cos_sq z,sq_nonneg (1-Real.cos z)]
  have hP : b^2 ≤ a*b := by
    simpa [sq] using mul_le_mul_of_nonneg_right h.ab (radius_pos h.bBox).le
  have ha := mul_le_mul_of_nonneg_right hP (sub_nonneg.mpr (Real.cos_le_one z))
  have hb := mul_le_mul_of_nonneg_left hz (sq_nonneg b)
  have hbz : b^2*Real.sin z^2 ≤ 0.368*0.028*2.88*Δ := by
    have hzz : Real.sin z^2 ≤ 0.028*(2.88*Δ) :=
      sq_cap ((Real.abs_sin_le_abs (x := z)).trans g.zBound) g.sz
    have hb2 : b^2 ≤ (0.368:ℝ) := by linarith [radius_sq h.bBox]
    nlinarith only [mul_le_mul hb2 hzz (sq_nonneg (Real.sin z)) (by norm_num : (0:ℝ) ≤ 0.368)]
  have hl : L a b z-L0 a b = a*b*(1-Real.cos z) := by unfold L L0; ring
  unfold heightLin nprime
  change -0.008*Δ ≤ _
  nlinarith only [hR,hPQ,hx,hy,ha,hb,hbz,hl,hΔ]

theorem large_spread {a b u v x y z low high : ℝ}
    (h : RadiusData a b u v) (g : AngleData a b u v x y z low high)
    (hS : ShiftData a b u v x y z (high-low)) (hR : RadialData a b u v (high-low))
    (hbig : 0.1*(a-b)^2 ≤ high-low) :
    heightLin a b u v x y z ≤ edgeAverage (edgeVals a b u v x y z)+(high-low)/50 := by
  rw [edgeAverage_formula]
  linarith [large_radial h hS hR hbig, restore_angles h g hS, g.spread]

end
end Sphere.Work.M722
