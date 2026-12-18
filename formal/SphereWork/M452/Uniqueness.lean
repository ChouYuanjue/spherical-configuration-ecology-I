import SphereTasks.Part4
import SphereWork.M452.Smooth
import SphereWork.M452.Stationary
import SphereWork.M452.Shape
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Proofs
namespace M452Aux

open Sphere.Tasks

lemma ringCurvature_eq_iteratedDeriv2_line (f : ℝ → ℝ) (a b u v t : ℝ) :
    ringCurvature f (a + t * u) (b + t * v) u v =
      iteratedDeriv 2 (fun s : ℝ => ringEnergy f (a + s * u) (-(b + s * v))) t := by
  unfold ringCurvature
  let φ : ℝ → ℝ := fun s => ringEnergy f (a + s * u) (-(b + s * v))
  change iteratedDeriv 2 (fun s : ℝ => ringEnergy f ((a + t * u) + s * u)
      (-((b + t * v) + s * v))) 0 = iteratedDeriv 2 φ t
  have h := congrFun (iteratedDeriv_comp_const_add (n := 2) φ t) 0
  have hfun : (fun s : ℝ => ringEnergy f ((a + t * u) + s * u)
      (-((b + t * v) + s * v))) = fun z : ℝ => φ (t + z) := by
    funext s
    simp only [φ]
    have h1 : (a + t * u) + s * u = a + (t + s) * u := by ring
    have h2 : -((b + t * v) + s * v) = -(b + (t + s) * v) := by ring
    rw [h1, h2]
  rw [hfun]
  simpa using h

lemma localMin_ringEnergy_line_of_minimum {f : ℝ → ℝ} (hf : Spectrum f)
    {X : Points 7} (hmin : Minimum (dot f) X)
    {a b u v : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hshape : shape X = shape (triangles7 a (-b) (Real.pi / 3))) :
    IsLocalMin (fun t : ℝ => ringEnergy f (a + t * u) (-(b + t * v))) 0 := by
  have hminT : Minimum (dot f) (triangles7 a (-b) (Real.pi / 3)) :=
    M452Rect.minimum_of_shape_eq hmin hshape
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), |a + t * u| < 1 ∧ |b + t * v| < 1 := by
    have hcont1 : ContinuousAt (fun t : ℝ => |a + t * u|) 0 := by fun_prop
    have hcont2 : ContinuousAt (fun t : ℝ => |b + t * v|) 0 := by fun_prop
    filter_upwards [hcont1.eventually (eventually_lt_nhds (by simpa using ha)),
      hcont2.eventually (eventually_lt_nhds (by simpa using hb))] with t ht1 ht2
    exact ⟨by simpa using ht1, by simpa using ht2⟩
  filter_upwards [hev] with t ht
  obtain ⟨hta, htb⟩ := ht
  have htbneg : |-(b + t * v)| < 1 := by rw [abs_neg]; exact htb
  have hcfg : Configuration (triangles7 (a + t * u) (-(b + t * v)) (Real.pi / 3)) := by
    apply M452Rect.triangles7_configuration
    · simpa using hta
    · exact htbneg
  have hle := hminT.2 _ hcfg
  rw [M452Rect.triangles7_energy f ha.le (by simpa [abs_neg] using hb.le),
    M452Rect.triangles7_energy f hta.le htbneg.le] at hle
  simpa using hle

set_option maxHeartbeats 800000 in
/-- Two global minima with threefold rotation, both represented by the south-ring
canonical family in the strict rectangle above a common root, have the same parameters. -/
lemma params_eq_of_two_minima (hM450 : M450) {f : ℝ → ℝ} (hf : Spectrum f)
    {X Y : Points 7} (hminX : Minimum (dot f) X) (hminY : Minimum (dot f) Y)
    {a b a' b' : ℝ} (ha : 0.21 < a ∧ a < 0.31 ∧ 0.58 < b ∧ b < 0.69)
    (ha' : 0.21 < a' ∧ a' < 0.31 ∧ 0.58 < b' ∧ b' < 0.69)
    (hshapeX : shape X = shape (triangles7 a (-b) (Real.pi / 3)))
    (hshapeY : shape Y = shape (triangles7 a' (-b') (Real.pi / 3)))
    (hcurv : ∀ a b u v, ringBox a b → (∃ x, firstRingRoot x ∧ x ≤ a) →
      (u : ℝ) ≠ 0 ∨ v ≠ 0 → 0 < ringCurvature f a b u v) :
    a = a' ∧ b = b' := by
  by_contra hne
  have huv : (a' - a) ≠ 0 ∨ (b' - b) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne ⟨(sub_eq_zero.mp h.1).symm, (sub_eq_zero.mp h.2).symm⟩
  let u : ℝ := a' - a
  let v : ℝ := b' - b
  let φ : ℝ → ℝ := fun t => ringEnergy f (a + t * u) (-(b + t * v))
  have hrect : ringBox a b := by
    refine ⟨⟨le_of_lt ha.1, le_of_lt ha.2.1⟩, ⟨le_of_lt ha.2.2.1, le_of_lt ha.2.2.2⟩⟩
  have hrect' : ringBox a' b' := by
    refine ⟨⟨le_of_lt ha'.1, le_of_lt ha'.2.1⟩, ⟨le_of_lt ha'.2.2.1, le_of_lt ha'.2.2.2⟩⟩
  obtain ⟨x0, hx0root, hx0uniq⟩ := hM450.1
  obtain ⟨x, hxroot, hxlt, _, _, _⟩ := (show ∃ x, firstRingRoot x ∧ x < a ∧ a < 0.31 ∧
    0.58 < b ∧ b < 0.69 from by
      -- derive from M450.2 and ringBox/ringStationary
      have hst : ringStationary f a b :=
        M452Rect.ringStationary_of_shape_minimum hf
          (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2.1])
          (by rw [abs_lt]; constructor <;> linarith [ha.2.2.1, ha.2.2.2])
          hminX hshapeX
      have hx := hM450.2 f a b x0 hf hrect hst hx0root
      exact ⟨x0, hx0root, hx, ha.2.1, ha.2.2.1, ha.2.2.2⟩)
  have hxeq : x = x0 := hx0uniq x hxroot
  have hx0a : x0 < a := by linarith
  obtain ⟨x', hx'root, hx'lt, _, _, _⟩ := (show ∃ x, firstRingRoot x ∧ x < a' ∧ a' < 0.31 ∧
    0.58 < b' ∧ b' < 0.69 from by
      have hst : ringStationary f a' b' :=
        M452Rect.ringStationary_of_shape_minimum hf
          (by rw [abs_lt]; constructor <;> linarith [ha'.1, ha'.2.1])
          (by rw [abs_lt]; constructor <;> linarith [ha'.2.2.1, ha'.2.2.2])
          hminY hshapeY
      have hx := hM450.2 f a' b' x0 hf hrect' hst hx0root
      exact ⟨x0, hx0root, hx, ha'.2.1, ha'.2.2.1, ha'.2.2.2⟩)
  have hx'eq : x' = x0 := hx0uniq x' hx'root
  have hx0a' : x0 < a' := by linarith
  have hu : |u| ≤ 0.1 := by
    rw [abs_le]; constructor <;> dsimp [u] <;> linarith [ha.1, ha.2.1, ha'.1, ha'.2.1]
  have hv : |v| ≤ 0.11 := by
    rw [abs_le]; constructor <;> dsimp [v] <;> linarith [ha.2.2.1, ha.2.2.2, ha'.2.2.1, ha'.2.2.2]
  have hcd : ContDiffOn ℝ 2 φ (Set.Icc (-1:ℝ) 2) := by
    have h := contDiffOn_two_ringEnergy_line hf
      ⟨le_of_lt ha.1, le_of_lt ha.2.1⟩
      ⟨le_of_lt ha.2.2.1, le_of_lt ha.2.2.2⟩ hu hv
    exact h
  have hcd_at : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 2 φ t := by
    intro t ht
    apply hcd.contDiffAt
    exact Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have hcont_deriv : ContinuousOn (deriv φ) (Set.Icc (0:ℝ) 1) := by
    intro t ht
    have hat := hcd_at t ht
    have h1 : ContDiffAt ℝ 1 (deriv φ) t := by
      apply ContDiffAt.derivWithin hat (m := (1 : WithTop ℕ∞))
      norm_num
    exact h1.continuousAt.continuousWithinAt
  have hpos : ∀ t ∈ interior (Set.Icc (0:ℝ) 1), 0 < deriv (deriv φ) t := by
    intro t ht
    rw [interior_Icc] at ht
    have htI : t ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hat := hcd_at t htI
    have h1 : ContDiffAt ℝ 1 (deriv φ) t := by
      apply ContDiffAt.derivWithin hat (m := (1 : WithTop ℕ∞))
      norm_num
    have hdiff1 : DifferentiableAt ℝ (deriv φ) t := h1.differentiableAt (by norm_num)
    have hcurv_eq := ringCurvature_eq_iteratedDeriv2_line f a b u v t
    have hbox : ringBox (a + t * u) (b + t * v) := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [u, v] <;>
        nlinarith [ha.1, ha.2.1, ha'.1, ha'.2.1, ha.2.2.1, ha.2.2.2,
          ha'.2.2.1, ha'.2.2.2, ht.1, ht.2]
    have hroot : ∃ x, firstRingRoot x ∧ x ≤ a + t * u := by
      refine ⟨x0, hx0root, ?_⟩
      dsimp [u]
      nlinarith [hx0a, hx0a', ht.1, ht.2]
    have hdir : (u : ℝ) ≠ 0 ∨ v ≠ 0 := huv
    have hcurvpos := hcurv (a + t * u) (b + t * v) u v hbox hroot hdir
    have h2eq : (2 : ℕ) = 1 + 1 := by norm_num
    have hderiv2 : deriv (deriv φ) t = iteratedDeriv 2 φ t := by
      have hs : iteratedDeriv 2 φ = deriv (deriv φ) := by
        rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
      rw [hs]
    rw [hderiv2, ← hcurv_eq]
    exact hcurvpos
  have hmono : StrictMonoOn (deriv φ) (Set.Icc (0:ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) 1) hcont_deriv hpos
  have ha_abs : |a| < 1 := by
    rw [abs_lt]; constructor <;> linarith [ha.1, ha.2.1]
  have hb_abs : |b| < 1 := by
    rw [abs_lt]; constructor <;> linarith [ha.2.2.1, ha.2.2.2]
  have ha'_abs : |a'| < 1 := by
    rw [abs_lt]; constructor <;> linarith [ha'.1, ha'.2.1]
  have hb'_abs : |b'| < 1 := by
    rw [abs_lt]; constructor <;> linarith [ha'.2.2.1, ha'.2.2.2]
  have hderiv0 : HasDerivAt φ (deriv φ 0) 0 := by
    have hd := (hcd_at 0 (by norm_num : (0:ℝ) ∈ Set.Icc (0:ℝ) 1)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    exact hd.hasDerivAt
  have hloc0 : IsLocalMin φ 0 := by
    simpa [φ] using localMin_ringEnergy_line_of_minimum hf hminX ha_abs hb_abs hshapeX
      (u := u) (v := v)
  have hzero0 : deriv φ 0 = 0 := hloc0.hasDerivAt_eq_zero hderiv0
  have hderiv1 : HasDerivAt φ (deriv φ 1) 1 := by
    have hd := (hcd_at 1 (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    exact hd.hasDerivAt
  have hloc1 : IsLocalMin φ 1 := by
    let ψ : ℝ → ℝ := fun s => ringEnergy f (a' + s * u) (-(b' + s * v))
    have hψ : IsLocalMin ψ 0 :=
      localMin_ringEnergy_line_of_minimum hf hminY ha'_abs hb'_abs hshapeY (u := u) (v := v)
    let g : ℝ → ℝ := fun t => t - 1
    have hψ' : IsLocalMin ψ (g 1) := by simpa [g] using hψ
    have hgcont : ContinuousAt g 1 := by dsimp [g]; fun_prop
    have hcomp := hψ'.comp_continuous (g := g) (b := 1) hgcont
    have hEq : (ψ ∘ g) = φ := by
      funext t
      simp only [Function.comp_apply, g, ψ, φ]
      have h1 : a' + (t - 1) * u = a + t * u := by
        dsimp [u]; ring
      have h2 : b' + (t - 1) * v = b + t * v := by
        dsimp [v]; ring
      rw [h1, h2]
    rw [hEq] at hcomp
    exact hcomp
  have hzero1 : deriv φ 1 = 0 := hloc1.hasDerivAt_eq_zero hderiv1
  have hlt := hmono (by norm_num : (0:ℝ) ∈ Set.Icc (0:ℝ) 1)
    (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1) zero_lt_one
  rw [hzero0, hzero1] at hlt
  exact lt_irrefl (0:ℝ) hlt

end M452Aux
end Sphere.Proofs
