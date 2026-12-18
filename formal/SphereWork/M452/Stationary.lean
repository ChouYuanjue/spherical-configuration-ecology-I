import SphereWork.M452.Config
import SphereAudit
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Proofs.M452Rect
open Sphere.Tasks Sphere

lemma differentiableAt_of_spectrum {f : ℝ → ℝ} (hf : Spectrum f) {t : ℝ} (ht : t < 1) :
    DifferentiableAt ℝ f t := by
  rcases hf with ⟨V, hV, c, hfc⟩
  have hd : 0 < 2 - 2 * t := by linarith
  have hVd : HasDerivAt V (deriv V (2 - 2 * t)) (2 - 2 * t) := (hV.2 0 _ hd).1.hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => 2 - 2 * s) (-2) t := by
    simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 2)
  have hc : HasDerivAt (fun s : ℝ => V (2 - 2 * s) + c) (deriv V (2 - 2 * t) * (-2)) t :=
    (hVd.comp t hlin).add_const c
  have hev : (fun s => V (2 - 2 * s) + c) =ᶠ[nhds t] f :=
    (eventually_lt_nhds ht).mono fun s hs => (hfc s hs).symm
  exact (hc.congr_of_eventuallyEq hev.symm).differentiableAt

lemma hasDerivAt_sqrt_one_sub_sq {a : ℝ} (ha : |a| < 1) :
    HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
      (-a / Real.sqrt (1 - a ^ 2)) a := by
  have h1 : 0 < 1 - a ^ 2 := by have := abs_lt.mp ha; nlinarith
  have hsq : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * a) a := by
    have h := (hasDerivAt_const a (1 : ℝ)).fun_sub ((hasDerivAt_id a).fun_pow 2)
    simpa [id_eq] using h
  have hs := Real.hasDerivAt_sqrt (x := 1 - a ^ 2) h1.ne'
  have hcomp := hs.comp a hsq
  convert hcomp using 1
  · ext x; rfl
  · field_simp [Real.sqrt_pos.mpr h1 |>.ne']

lemma inner_bounds {a c : ℝ} (ha : |a| < 1) (hc : |c| < 1) :
    a < 1 ∧ c < 1 ∧ (3 * a ^ 2 - 1) / 2 < 1 ∧ (3 * c ^ 2 - 1) / 2 < 1 ∧
    a * c + Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2) / 2 < 1 ∧
    a * c - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2) < 1 := by
  have ha' := abs_lt.mp ha
  have hc' := abs_lt.mp hc
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have ha2' : a ^ 2 < 1 := by nlinarith
  have hc2' : c ^ 2 < 1 := by nlinarith
  have hra := Real.sqrt_nonneg (1 - a ^ 2)
  have hrc := Real.sqrt_nonneg (1 - c ^ 2)
  have hac : a * c < 1 := by nlinarith
  have h1ac : 0 < 1 - a * c := by linarith
  have hrsq : (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2)) ^ 2 =
      (1 - a ^ 2) * (1 - c ^ 2) := by
    rw [mul_pow, Real.sq_sqrt ha2.le, Real.sq_sqrt hc2.le]
  have hle_sq : (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2)) ^ 2 ≤ (1 - a * c) ^ 2 := by
    rw [hrsq]; nlinarith [sq_nonneg (a - c), sq_nonneg (a * c)]
  have hprod_nonneg : 0 ≤ Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2) := mul_nonneg hra hrc
  have hle : Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2) ≤ 1 - a * c := by
    nlinarith [sq_nonneg (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2) + (1 - a * c)),
      sq_nonneg (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2) - (1 - a * c))]
  refine ⟨ha'.2, hc'.2, by nlinarith, by nlinarith, ?_, ?_⟩
  · nlinarith
  · nlinarith


set_option maxHeartbeats 800000 in
lemma ringEnergy_hasDerivAt_left {f : ℝ → ℝ} (hf : Spectrum f) {a c : ℝ}
    (ha : |a| < 1) (hc : |c| < 1) :
    HasDerivAt (fun x => ringEnergy f x c)
      (3 * (deriv f a + deriv f ((3 * a ^ 2 - 1) / 2) * (3 * a) +
        2 * (deriv f (a * c + Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2) / 2) *
          (c + (-a / Real.sqrt (1 - a ^ 2)) * Real.sqrt (1 - c ^ 2) / 2)) +
        deriv f (a * c - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2)) *
          (c - (-a / Real.sqrt (1 - a ^ 2)) * Real.sqrt (1 - c ^ 2)))) a := by
  obtain ⟨h1, _, h3, _, h5, h6⟩ := inner_bounds ha hc
  have ha2 : 0 < 1 - a ^ 2 := by have := abs_lt.mp ha; nlinarith
  have hsq := hasDerivAt_sqrt_one_sub_sq ha
  have hw : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - c ^ 2))
      ((-a / Real.sqrt (1 - a ^ 2)) * Real.sqrt (1 - c ^ 2)) a := hsq.mul_const _
  have hfx : HasDerivAt f (deriv f a) a := (differentiableAt_of_spectrum hf h1).hasDerivAt
  have hf3 : HasDerivAt (fun x : ℝ => f ((3 * x ^ 2 - 1) / 2))
      (deriv f ((3 * a ^ 2 - 1) / 2) * (3 * a)) a := by
    have harg : HasDerivAt (fun x : ℝ => (3 * x ^ 2 - 1) / 2) (3 * a) a := by
      have h := (((hasDerivAt_id' a).fun_pow 2).const_mul 3 |>.sub_const 1).div_const 2
      convert h using 1
      ring
    exact (differentiableAt_of_spectrum hf h3).hasDerivAt.comp a harg
  have hg5 : HasDerivAt (fun x : ℝ => x * c + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - c ^ 2) / 2)
      (c + (-a / Real.sqrt (1 - a ^ 2)) * Real.sqrt (1 - c ^ 2) / 2) a := by
    have hx : HasDerivAt (fun x : ℝ => x * c) c a := by simpa using (hasDerivAt_id' a).mul_const c
    have h := hx.fun_add (hw.div_const 2)
    convert h using 1
  have hf5 : HasDerivAt (fun x : ℝ => f (x * c + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - c ^ 2) / 2))
      (deriv f (a * c + Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2) / 2) *
        (c + (-a / Real.sqrt (1 - a ^ 2)) * Real.sqrt (1 - c ^ 2) / 2)) a := by
    exact (differentiableAt_of_spectrum hf h5).hasDerivAt.comp a hg5
  have hg6 : HasDerivAt (fun x : ℝ => x * c - Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - c ^ 2))
      (c - (-a / Real.sqrt (1 - a ^ 2)) * Real.sqrt (1 - c ^ 2)) a := by
    have hx : HasDerivAt (fun x : ℝ => x * c) c a := by simpa using (hasDerivAt_id' a).mul_const c
    have h := hx.fun_sub hw
    convert h using 1
  have hf6 : HasDerivAt (fun x : ℝ => f (x * c - Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - c ^ 2)))
      (deriv f (a * c - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2)) *
        (c - (-a / Real.sqrt (1 - a ^ 2)) * Real.sqrt (1 - c ^ 2))) a := by
    exact (differentiableAt_of_spectrum hf h6).hasDerivAt.comp a hg6
  have hsum := (((((hfx.fun_add (hasDerivAt_const a (f c))).fun_add hf3).fun_add
    (hasDerivAt_const a (f ((3 * c ^ 2 - 1) / 2)))).fun_add (hf5.const_mul 2)).fun_add hf6).const_mul 3
  convert hsum using 1
  · ext x
    simp [ringEnergy]
  · ring


lemma ringEnergy_comm (f : ℝ → ℝ) (a c : ℝ) : ringEnergy f a c = ringEnergy f c a := by
  unfold ringEnergy
  ring_nf

lemma ringEnergy_hasDerivAt_right {f : ℝ → ℝ} (hf : Spectrum f) {a c : ℝ}
    (ha : |a| < 1) (hc : |c| < 1) :
    HasDerivAt (fun y => ringEnergy f a y)
      (3 * (deriv f c + deriv f ((3 * c ^ 2 - 1) / 2) * (3 * c) +
        2 * (deriv f (c * a + Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - a ^ 2) / 2) *
          (a + (-c / Real.sqrt (1 - c ^ 2)) * Real.sqrt (1 - a ^ 2) / 2)) +
        deriv f (c * a - Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - a ^ 2)) *
          (a - (-c / Real.sqrt (1 - c ^ 2)) * Real.sqrt (1 - a ^ 2)))) c := by
  have h := ringEnergy_hasDerivAt_left hf hc ha
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact (ringEnergy_comm f a y)

lemma ringEnergy_hasDerivAt_right_neg {f : ℝ → ℝ} (hf : Spectrum f) {a b : ℝ}
    (ha : |a| < 1) (hb : |b| < 1) :
    HasDerivAt (fun y => ringEnergy f a (-y))
      ((3 * (deriv f (-b) + deriv f ((3 * (-b) ^ 2 - 1) / 2) * (3 * (-b)) +
        2 * (deriv f ((-b) * a + Real.sqrt (1 - (-b) ^ 2) * Real.sqrt (1 - a ^ 2) / 2) *
          (a + (-(-b) / Real.sqrt (1 - (-b) ^ 2)) * Real.sqrt (1 - a ^ 2) / 2)) +
        deriv f ((-b) * a - Real.sqrt (1 - (-b) ^ 2) * Real.sqrt (1 - a ^ 2)) *
          (a - (-(-b) / Real.sqrt (1 - (-b) ^ 2)) * Real.sqrt (1 - a ^ 2)))) * (-1)) b := by
  have hb' : |-b| < 1 := by simpa using hb
  have h := ringEnergy_hasDerivAt_right hf ha hb'
  have hneg : HasDerivAt (fun y : ℝ => -y) (-1) b := by
    simpa using (hasDerivAt_id' b).fun_neg
  exact h.comp b hneg

set_option maxHeartbeats 800000 in
lemma ringStationary_of_minimum {f : ℝ → ℝ} (hf : Spectrum f) {a b : ℝ}
    (ha : |a| < 1) (hb : |b| < 1)
    (hmin : Minimum (dot f) (triangles7 a (-b) (Real.pi / 3))) :
    ringStationary f a b := by
  have hb' : |-b| < 1 := by simpa using hb
  have hevL : ∀ᶠ x in 𝓝 a, |x| < 1 := by
    have hcont : ContinuousAt (fun x : ℝ => |x|) a := continuous_abs.continuousAt
    exact hcont.eventually (eventually_lt_nhds ha)
  have hlocL : IsLocalMin (fun x => ringEnergy f x (-b)) a := by
    filter_upwards [hevL] with x hx
    have hcfg := triangles7_configuration hx hb'
    have hle := hmin.2 _ hcfg
    rw [triangles7_energy f ha.le hb'.le, triangles7_energy f hx.le hb'.le] at hle
    exact hle
  have hderivL := ringEnergy_hasDerivAt_left hf ha hb'
  have hzeroL := hlocL.hasDerivAt_eq_zero hderivL
  have hstatL : HasDerivAt (fun x => ringEnergy f x (-b)) 0 a :=
    hderivL.congr_deriv hzeroL
  have hevR : ∀ᶠ y in 𝓝 b, |-y| < 1 := by
    have hcont : ContinuousAt (fun y : ℝ => |-y|) b := (continuous_neg.abs).continuousAt
    exact hcont.eventually (eventually_lt_nhds (by simpa using hb))
  have hlocR : IsLocalMin (fun y => ringEnergy f a (-y)) b := by
    filter_upwards [hevR] with y hy
    have hcfg := triangles7_configuration ha hy
    have hle := hmin.2 _ hcfg
    rw [triangles7_energy f ha.le hb'.le, triangles7_energy f ha.le hy.le] at hle
    exact hle
  have hderivR := ringEnergy_hasDerivAt_right_neg hf ha hb
  have hzeroR := hlocR.hasDerivAt_eq_zero hderivR
  exact ⟨hstatL, hderivR.congr_deriv hzeroR⟩


lemma configuration_of_shape_eq {n : ℕ} {X Y : Points n} (hx : Configuration X)
    (h : shape X = shape Y) : Configuration Y := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp h
  constructor
  · intro i j hij
    have h1 : X (σ.symm i) = X (σ.symm j) := by
      rw [hQ (σ.symm i), hQ (σ.symm j)]
      simp only [Equiv.apply_symm_apply]
      rw [hij]
    exact σ.symm.injective (hx.1 h1)
  · intro i
    have h1 : ‖X (σ.symm i)‖ = 1 := hx.2 (σ.symm i)
    rw [hQ (σ.symm i), Q.norm_map] at h1
    simpa only [Equiv.apply_symm_apply] using h1

lemma minimum_of_shape_eq {n : ℕ} {f : ℝ → ℝ} {X Y : Points n}
    (hm : Minimum (dot f) X) (h : shape X = shape Y) : Minimum (dot f) Y := by
  refine ⟨configuration_of_shape_eq hm.1 h, fun Z hZ => ?_⟩
  have he := energy_eq_of_shape_eq (dot f)
    (fun x y => by unfold dot; rw [real_inner_comm])
    (fun Q x y => by unfold dot; rw [Q.inner_map_map]) h
  rw [← he]
  exact hm.2 Z hZ

lemma ringStationary_of_shape_minimum {f : ℝ → ℝ} (hf : Spectrum f) {X : Points 7} {a b : ℝ}
    (ha : |a| < 1) (hb : |b| < 1) (hmin : Minimum (dot f) X)
    (hshape : shape X = shape (triangles7 a (-b) (Real.pi / 3))) :
    ringStationary f a b :=
  ringStationary_of_minimum hf ha hb (minimum_of_shape_eq hmin hshape)

lemma strict_rectangle_root {f : ℝ → ℝ} (hM449 : M449) (hM450 : M450)
    (hf : Spectrum f) {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hwide : wideRingBox a b)
    (hmin : Minimum (dot f) (triangles7 a (-b) (Real.pi / 3))) :
    ∃ x, firstRingRoot x ∧ x < a ∧ a < 0.31 ∧ 0.58 < b ∧ b < 0.69 := by
  have hstat := ringStationary_of_minimum hf ha hb hmin
  obtain ⟨h0, h1, h2, h3⟩ := hM449 f a b hf hwide hstat
  obtain ⟨x, hxroot, _⟩ := hM450.1
  have hringBox : ringBox a b := ⟨⟨le_of_lt h0, h1.le⟩, ⟨le_of_lt h2, h3.le⟩⟩
  have hxlt := hM450.2 f a b x hf hringBox hstat hxroot
  exact ⟨x, hxroot, hxlt, h1, h2, h3⟩

lemma strict_rectangle_root_of_shape {f : ℝ → ℝ} (hM449 : M449) (hM450 : M450)
    (hf : Spectrum f) {X : Points 7} {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hwide : wideRingBox a b) (hmin : Minimum (dot f) X)
    (hshape : shape X = shape (triangles7 a (-b) (Real.pi / 3))) :
    ∃ x, firstRingRoot x ∧ x < a ∧ a < 0.31 ∧ 0.58 < b ∧ b < 0.69 :=
  strict_rectangle_root hM449 hM450 hf ha hb hwide (minimum_of_shape_eq hmin hshape)

end Sphere.Proofs.M452Rect
