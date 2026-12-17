import SphereTasks.Part7
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M731

private theorem inner_xyz (a b c x y z : ℝ) :
    ⟪xyz a b c,xyz x y z⟫ = a*x+b*y+c*z := by
  simp [xyz, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private theorem sq_of_norm {x y z : ℝ} (h : ‖xyz x y z‖ = 1) :
    x^2 + y^2 + z^2 = 1 := by
  have hi := real_inner_self_eq_norm_sq (xyz x y z)
  rw [h,inner_xyz] at hi
  nlinarith only [hi]

private theorem pair_lower {x y z : ℝ} (hz : 0 ≤ z)
    (hs : x^2+y^2+z^2=1) (ht : ⟪xyz x y z,xyz x y (-z)⟫ ≤ 0.280) :
    0.6 ≤ z := by
  rw [inner_xyz] at ht
  nlinarith only [hz,hs,ht]

private theorem small_prod {x y c d : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ d) :
    -(c*d) ≤ x*y ∧ x*y ≤ c*d := by
  apply abs_le.mp
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

/-- The two outer pairs determine b and m. Relating p²-r² to the small
horizontal displacements avoids any division by a vanishing height. -/
private theorem outer {b m d k p r : ℝ}
    (hb : b ∈ Set.Icc 0.466 0.614) (hm : |m-Real.sqrt ((1-b^2)/2)| ≤ 0.08)
    (hk : |k| ≤ 0.03) (hd : |d| ≤ 0.03) (hp : 0.6 ≤ p) (hr : 0.6 ≤ r)
    (ep : (-b+d)^2+(m-k)^2+p^2=1) (er : (-b-d)^2+(-m-k)^2+r^2=1)
    (hpr : (-b+d)*(-b-d)+(m-k)*(-m-k)+p*r ≤ 0.280) :
    b ≤ 0.53 ∧ 0.59 ≤ m ∧ m ≤ 0.651 := by
  have hb0 : 0 ≤ b := by linarith [hb.1]
  have hm0 : 0 ≤ m := by
    have hb2 := (sq_le_sq₀ hb0 (by norm_num)).mpr hb.2
    have hr0 : 0.5 ≤ Real.sqrt ((1-b^2)/2) :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    linarith [(abs_le.mp hm).1]
  have hp2 := (sq_le_sq₀ (show (0 : ℝ) ≤ 0.6 by norm_num)
    (by linarith : 0 ≤ p)).mpr hp
  have hr2 := (sq_le_sq₀ (show (0 : ℝ) ≤ 0.6 by norm_num)
    (by linarith : 0 ≤ r)).mpr hr
  have ht := mul_le_mul hp hr (by norm_num) (by linarith)
  have b2 : b^2 ≤ 0.28 := by
    nlinarith only [hp2, hr2, ht, ep, er, hpr, sq_nonneg k]
  have bmax : b ≤ 0.53 := le_of_sq_le_sq (by linarith) (by norm_num)
  have mmax : m ≤ 0.651 := by
    have bl := (sq_le_sq₀ (by norm_num) hb0).mpr hb.1
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith only [bl, ep, er, hp2, hr2, sq_nonneg d, sq_nonneg k]
  have bd := small_prod (show |b| ≤ 0.53 by rwa [abs_of_nonneg hb0]) hd
  have mk := small_prod (show |m| ≤ 0.651 by rwa [abs_of_nonneg hm0]) hk
  have delta : (p-r)^2 ≤ 0.12^2 := by
    apply sq_le_sq'
    · by_contra! ht'
      have := mul_le_mul (show (1.2 : ℝ) ≤ r+p by linarith) (le_of_lt
        (show 0.12 < r-p by linarith)) (by norm_num) (by linarith)
      nlinarith only [ep,er,this,bd.1,mk.1]
    · by_contra! ht'
      have := mul_le_mul (show (1.2 : ℝ) ≤ r+p by linarith) ht'.le
        (by norm_num) (by linarith)
      nlinarith only [ep,er,this,bd.2,mk.2]
  have hd2 := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
  refine ⟨bmax,le_of_sq_le_sq ?_ hm0,mmax⟩
  nlinarith only [hd2, ep, er, hpr, delta]

end M731

theorem verifiedM731 : M731 := by
  intro c a b m h k d hc ht hb hcb hab hm hh hk hd
  let p := Real.sqrt (1 - (-b+d)^2 - (m-k)^2)
  let r := Real.sqrt (1 - (-b-d)^2 - (-m-k)^2)
  let s := rimRadius c
  let u := Real.sqrt (1-a^2-h^2)
  have ep : (-b+d)^2+(m-k)^2+p^2=1 := M731.sq_of_norm (hc.2 4)
  have er : (-b-d)^2+(-m-k)^2+r^2=1 := M731.sq_of_norm (hc.2 6)
  have es : c^2+s^2+(0 : ℝ)^2=1 := M731.sq_of_norm (hc.2 0)
  have eu : a^2+h^2+u^2=1 := M731.sq_of_norm (hc.2 2)
  have hp : 0.6 ≤ p := M731.pair_lower (Real.sqrt_nonneg _) ep (ht 4 5 (by decide))
  have hr : 0.6 ≤ r := M731.pair_lower (Real.sqrt_nonneg _) er (ht 6 7 (by decide))
  have hpr : ⟪xyz (-b+d) (m-k) p, xyz (-b-d) (-m-k) r⟫ ≤ 0.280 :=
    ht 4 6 (by decide)
  rw [M731.inner_xyz] at hpr
  obtain ⟨bmax,mmin,mmax⟩ := M731.outer hb hm hk hd hp hr ep er hpr
  have cmin : 7/16 ≤ c := by
    by_contra! hc'
    have csq := sq_le_sq' (show -(7/16 : ℝ) ≤ c by
      linarith [hb.1,(abs_le.mp hcb).1]) hc'.le
    have sl : 0.88 ≤ s := le_of_sq_le_sq (by linarith) (Real.sqrt_nonneg _)
    have e1 : ⟪xyz c s 0, xyz (-b+d) (m-k) p⟫ ≤ 0.280 := ht 0 4 (by decide)
    have e2 : ⟪xyz c (-s) 0, xyz (-b-d) (-m-k) r⟫ ≤ 0.280 := ht 1 6 (by decide)
    rw [M731.inner_xyz] at e1 e2
    nlinarith only [e1,e2,mul_le_mul mmin sl (by norm_num) (by linarith),
      mul_le_mul hc'.le bmax (by linarith [hb.1]) (by norm_num)]
  have amin : 7/16 ≤ a := by
    by_contra! ha'
    have asq := sq_le_sq' (show -(7/16 : ℝ) ≤ a by
      linarith [hb.1,(abs_le.mp hab).1]) ha'.le
    have hsq := sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
    have ul : 0.88 ≤ u := le_of_sq_le_sq (by linarith) (Real.sqrt_nonneg _)
    have e1 : ⟪xyz a h u, xyz (-b+d) (m-k) p⟫ ≤ 0.280 := ht 2 4 (by decide)
    have e2 : ⟪xyz a h u, xyz (-b-d) (-m-k) r⟫ ≤ 0.280 := ht 2 6 (by decide)
    rw [M731.inner_xyz] at e1 e2
    nlinarith only [e1,e2,(M731.small_prod hh hk).2,
      mul_le_mul ul hp (by norm_num) (by linarith),
      mul_le_mul ul hr (by norm_num) (by linarith),
      mul_le_mul ha'.le bmax (by linarith [hb.1]) (by norm_num)]
  exact ⟨⟨cmin,by linarith [(abs_le.mp hcb).2]⟩,⟨amin,by linarith [(abs_le.mp hab).2]⟩,
    ⟨by linarith [hb.1],by linarith⟩,⟨by linarith,by linarith⟩,hh,hk,hd⟩

end Sphere.Proofs
