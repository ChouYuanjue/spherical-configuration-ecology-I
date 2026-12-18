import SphereWork.M722.Radial

namespace Sphere.Work.M722
open Sphere.Tasks
noncomputable section

set_option maxHeartbeats 2000000 in
theorem small_spread {a b u v x y z low high : ℝ}
    (h : RadiusData a b u v) (g : AngleData a b u v x y z low high)
    (hS : ShiftData a b u v x y z (high-low)) (hR : RadialData a b u v (high-low))
    (hsmall : high-low < 0.1*(a-b)^2) : fourSmall a b u v x y z := by
  let r := a-b
  let s := v-u
  let E := a+b
  let J := u+v
  let e := |E-J|
  let t := |r-s|
  let C := defect a b u v
  let Δ := high-low
  let k := curvature (L0 a b)
  let f := curvature (R0 u v)
  have hd : 0 ≤ Δ := g.spread
  have hsmall' : Δ < 0.1*r^2 := hsmall
  have hp : 0 < r := by
    have hn : 0 ≤ r := sub_nonneg.mpr h.ab
    by_contra! hnp
    have heq : r = 0 := le_antisymm hnp hn
    rw [heq] at hsmall'
    norm_num at hsmall'
    linarith
  have hr : r ≤ (0.056:ℝ) := (le_abs_self _).trans h.abDiff
  have hrr := mul_le_mul_of_nonneg_right hr hp.le
  have ht : t ≤ 2*Δ := hR.tBound
  have he : e ≤ Δ := hR.eBound
  have hs : (0.98:ℝ)*r ≤ s ∧ s ≤ 1.02*r := by
    obtain ⟨ho₁,ho₂⟩ := abs_le.mp ht
    have hsq : r^2 ≤ 0.056*r := by nlinarith
    exact ⟨by linarith,by linarith⟩
  have hspos : 0 ≤ s := by linarith [hs.1]
  have hss : (0.98:ℝ)^2*r^2 ≤ s^2 ∧ s^2 ≤ (1.02:ℝ)^2*r^2 := by
    rw [← mul_pow,← mul_pow]
    exact ⟨pow_le_pow_left₀ (by positivity) hs.1 2,pow_le_pow_left₀ hspos hs.2 2⟩
  have hrs₁ := mul_le_mul_of_nonneg_left hs.1 hp.le
  have hrs₂ := mul_le_mul_of_nonneg_left hs.2 hp.le
  have hek : e ≤ 0.0056*r := by nlinarith only [he,hsmall',hrr]
  have he₂ := pow_le_pow_left₀ (abs_nonneg (E-J)) hek 2
  have heq : e^2 = (E-J)^2 := sq_abs _
  rw [heq,mul_pow] at he₂
  have hkb : (0.42:ℝ) ≤ k ∧ k ≤ 0.60 := curvature_box (L0_box h.aBox h.bBox)
  have hfb : (0.42:ℝ) ≤ f ∧ f ≤ 0.60 := curvature_box (L0_box h.uBox h.vBox)
  have hC : (2.78:ℝ)*r^2 ≤ C ∧ C ≤ 3.27*r^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hkb.1 (sq_nonneg r)
    have h₂ := mul_le_mul_of_nonneg_right hkb.2 (sq_nonneg r)
    have h₃ := mul_le_mul_of_nonneg_right hfb.1 (sq_nonneg s)
    have h₄ := mul_le_mul_of_nonneg_right hfb.2 (sq_nonneg s)
    change 2.78*r^2 ≤ k*r^2+f*s^2+2*r*s+(E-J)^2 ∧ k*r^2+f*s^2+2*r*s+(E-J)^2 ≤ 3.27*r^2
    exact ⟨by nlinarith [hss.1,sq_nonneg (E-J)], by nlinarith [hss.2]⟩
  have hLR : |L0 a b-R0 u v| ≤ 1.022*Δ := hS.lr
  have hLm : |(P0 a u+Q0 b v)/2-L0 a b| ≤ 1.04*Δ := hS.lm
  have hRm : |(P0 a u+Q0 b v)/2-R0 u v| ≤ 1.04*Δ := hS.rm
  obtain ⟨hLRl,hLRh⟩ := abs_le.mp hLR
  obtain ⟨hLml,hLmh⟩ := abs_le.mp hLm
  obtain ⟨hRml,hRmh⟩ := abs_le.mp hRm
  have hM : (P0 a u+Q0 b v)/2 = 1/2-(L0 a b+R0 u v)/4-C/8 := hR.mEq
  have gL : 1/3-L0 a b =
      (2/3)*((P0 a u+Q0 b v)/2-L0 a b+(R0 u v-L0 a b)/4)+C/12 := by linarith
  have gR : 1/3-R0 u v =
      (2/3)*((P0 a u+Q0 b v)/2-R0 u v+(L0 a b-R0 u v)/4)+C/12 := by linarith
  have hkl := mul_le_mul_of_nonneg_right (show (0.40:ℝ) ≤ 1-k by linarith [hkb.2]) (sq_nonneg r)
  have hku := mul_le_mul_of_nonneg_right (show 1-k ≤ (0.58:ℝ) by linarith [hkb.1]) (sq_nonneg r)
  have hfl := mul_le_mul_of_nonneg_right (show (0.40:ℝ) ≤ 1-f by linarith [hfb.2]) (sq_nonneg s)
  have hfu := mul_le_mul_of_nonneg_right (show 1-f ≤ (0.58:ℝ) by linarith [hfb.1]) (sq_nonneg s)
  have hEll : 0.33*r^2 ≤ ell a b ∧ ell a b ≤ 0.67*r^2 := by
    have hel : ell a b = 1/3-L0 a b+(1-k)*r^2/2 := hR.ellEq
    exact ⟨by linarith [hC.1],by linarith [hC.2]⟩
  have hN : 0.33*r^2 ≤ ell u v ∧ ell u v ≤ 0.67*r^2 := by
    have hen : ell u v = 1/3-R0 u v+(1-f)*s^2/2 := hR.nEq
    exact ⟨by linarith [hss.1,hC.1],by linarith [hss.2,hC.2]⟩
  have hub : |u-b| ≤ 0.15*r^2 := by
    obtain ⟨he₁,he₂⟩ := abs_le.mp he
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    change -(Δ) ≤ (a+b)-(u+v) at he₁
    change (a+b)-(u+v) ≤ Δ at he₂
    change -(2*Δ) ≤ (a-b)-(v-u) at ht₁
    change (a-b)-(v-u) ≤ 2*Δ at ht₂
    exact abs_le.mpr ⟨by dsimp [r] at hsmall' ⊢; linarith, by dsimp [r] at hsmall' ⊢; linarith⟩
  have hva : |v-a| ≤ 0.15*r^2 := by
    obtain ⟨he₁,he₂⟩ := abs_le.mp he
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    change -(Δ) ≤ (a+b)-(u+v) at he₁
    change (a+b)-(u+v) ≤ Δ at he₂
    change -(2*Δ) ≤ (a-b)-(v-u) at ht₁
    change (a-b)-(v-u) ≤ 2*Δ at ht₂
    exact abs_le.mpr ⟨by dsimp [r] at hsmall' ⊢; linarith, by dsimp [r] at hsmall' ⊢; linarith⟩
  let H := u*Real.cos x-v*Real.cos y+a-b*Real.cos z
  have hH : |H| ≤ 2.05*Δ := by
    have hx : u*(1-Real.cos x) ≤ 0.606*0.501*0.028*(1.15*Δ) :=
      trig_err (radius_pos h.uBox).le h.uBox.2 (by linarith [g.xBound])
        ((Real.abs_sin_le_abs (x := _)).trans g.xBound) g.sx
    have hy : v*(1-Real.cos y) ≤ 0.606*0.501*0.028*(1.73*Δ) :=
      trig_err (radius_pos h.vBox).le h.vBox.2 (by linarith [g.yBound])
        ((Real.abs_sin_le_abs (x := _)).trans g.yBound) g.sy
    have hz : b*(1-Real.cos z) ≤ 0.606*0.501*0.028*(2.88*Δ) :=
      trig_err (radius_pos h.bBox).le h.bBox.2 (by linarith [g.zBound])
        ((Real.abs_sin_le_abs (x := _)).trans g.zBound) g.sz
    have x₀ := mul_nonneg (radius_pos h.uBox).le (sub_nonneg.mpr (Real.cos_le_one x))
    have y₀ := mul_nonneg (radius_pos h.vBox).le (sub_nonneg.mpr (Real.cos_le_one y))
    have z₀ := mul_nonneg (radius_pos h.bBox).le (sub_nonneg.mpr (Real.cos_le_one z))
    have heq : H-(r-s) = -(u*(1-Real.cos x))+v*(1-Real.cos y)+b*(1-Real.cos z) := by
      unfold H r s
      ring
    have hd' : |H-(r-s)| ≤ 0.05*Δ := by
      rw [heq]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hh := abs_add_le (H-(r-s)) (r-s)
    rw [show H-(r-s)+(r-s) = H by ring] at hh
    change |H| ≤ |H-(r-s)|+t at hh
    linarith
  change 0 < r ∧ r ≤ 0.10 ∧ |ell a b| ≤ 0.9*r^2 ∧
      0.6*r^2 ≤ a^2+b^2+2*u^2+2*v^2-2 ∧
      ∀ T ∈ ({u-b,v-a,H,Real.sin x,Real.sin y,Real.sin z} : Set ℝ), |T| ≤ 0.5*r^2
  refine ⟨hp,by linarith,?_ ,?_ ,?_⟩
  · exact abs_le.mpr ⟨by linarith [hEll.1,sq_nonneg r],by linarith [hEll.2,sq_nonneg r]⟩
  · have hE := hEll.1
    have hN' := hN.1
    unfold ell at hE hN'
    linarith [sq_nonneg r]
  · intro T hT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · linarith [sq_nonneg r]
    · linarith [sq_nonneg r]
    · linarith [sq_nonneg r]
    · have hx := g.sx
      change |Real.sin x| ≤ 1.15*Δ at hx
      linarith [sq_nonneg r]
    · have hy := g.sy
      change |Real.sin y| ≤ 1.73*Δ at hy
      linarith [sq_nonneg r]
    · have hz := g.sz
      change |Real.sin z| ≤ 2.88*Δ at hz
      linarith [sq_nonneg r]

end
end Sphere.Work.M722
