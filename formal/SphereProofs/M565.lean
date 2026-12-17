import SphereTasks.Part5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open MeasureTheory
open scoped RealInnerProductSpace

namespace M565Work

private lemma unitPolar (z θ : ℝ) (hz : z^2 ≤ 1) : ‖polar z θ‖ = 1 := by
  have h : ‖polar z θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    simp [polar, xyz]
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hz),
      congrArg (fun u => Real.sqrt (1-z^2)^2 * u) (Real.sin_sq_add_cos_sq θ)]
  nlinarith [norm_nonneg (polar z θ)]

/-- Different quarter-turns within a ring have different horizontal coordinates. -/
private lemma distinctOnRing {z : ℝ} (hz : z^2 < 1) {a b : ℕ} (hab : a < b)
    (hb : b < 4) (φ : ℝ) :
    polar z (a * (Real.pi/2) + φ) ≠ polar z (b * (Real.pi/2) + φ) := by
  intro h
  let α := (a : ℝ) * (Real.pi/2) + φ
  let β := (b : ℝ) * (Real.pi/2) + φ
  have hr : Real.sqrt (1-z^2) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hz)).ne'
  have hc : Real.cos α = Real.cos β :=
    mul_left_cancel₀ hr (congrArg (fun v : E => v 0) h)
  have hs : Real.sin α = Real.sin β :=
    mul_left_cancel₀ hr (congrArg (fun v : E => v 1) h)
  have he : Real.cos (β-α) = 1 := by
    rw [Real.cos_sub, hc, hs]
    nlinarith [Real.sin_sq_add_cos_sq β]
  have h1 : (a : ℝ) < b := by exact_mod_cast hab
  have h2 : (b : ℝ) < 4 := by exact_mod_cast hb
  have h3 : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hp : 0 < (β-α)/2 := by
    dsimp [α, β]
    nlinarith only [mul_pos (sub_pos.2 h1) Real.pi_pos]
  have hq : (β-α)/2 < Real.pi := by
    dsimp [α, β]
    nlinarith only [mul_pos (sub_pos.2 (show (b : ℝ) - a < 4 by linarith)) Real.pi_pos]
  have hh := Real.sin_sq_eq_half_sub ((β-α)/2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), he] at hh
  nlinarith [Real.sin_pos_of_pos_of_lt_pi hp hq]

private lemma configPrism (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Configuration (antiprism h) := by
  have hu : Real.sqrt h ^ 2 < 1 := by rwa [Real.sq_sqrt h0.le]
  have hl : (-Real.sqrt h) ^ 2 < 1 := by rwa [neg_sq]
  have sep (i j : Fin 8) (hij : i < j) : antiprism h i ≠ antiprism h j := by
    unfold antiprism
    split_ifs with hi hj hj
    · simpa only [add_zero] using distinctOnRing hu hij hj 0
    · intro he
      have hneg : Real.sqrt h = -Real.sqrt h := congrArg (fun v : E => v 2) he
      linarith [Real.sqrt_pos.2 h0]
    · omega
    · exact distinctOnRing hl (show i.val-4 < j.val-4 by omega)
        (show j.val-4 < 4 by omega) _
  constructor
  · intro i j he
    exact le_antisymm (le_of_not_gt (fun hji => sep j i hji he.symm))
      (le_of_not_gt (fun hij => sep i j hij he))
  · intro i
    unfold antiprism
    split_ifs
    · exact unitPolar _ _ hu.le
    · exact unitPolar _ _ hl.le

end M565Work
open M565Work

theorem verifiedM565 (hM556 : M556) (hM564 : M564) : M565 := by
  obtain ⟨g, _, anti, image, char⟩ := hM556
  obtain ⟨b, hb, small⟩ := hM564
  have range (s : ℝ) (hs : 0 < s) : g s ∈ Set.Ioo codeQ (1/3) := by
    rw [← image]
    exact Set.mem_image_of_mem _ hs
  refine ⟨1/3 - g b, sub_pos.mpr (range b hb).2, ?_⟩
  rintro h ⟨hlo,hhi⟩
  have hgt : g b < h := by linarith
  have hi : h ∈ g '' Set.Ioi 0 := by
    rw [image]
    exact ⟨lt_trans (range b hb).1 hgt,hhi⟩
  obtain ⟨s, hs, rfl⟩ := hi
  change 0 < s at hs
  have hsb : s ≤ b := le_of_not_gt fun hbs => (anti hb hs hbs).not_gt hgt
  have hμ : smallMeasure (Measure.dirac s) b := by
    refine ⟨⟨Measure.dirac_ne_zero, ?_, fun t _ => integrable_dirac eNorm_lt_top⟩, ?_⟩
    · simp [hs.not_ge]
    · simp [hsb.not_gt]
  obtain ⟨z, hz, reg, _⟩ := small _ hμ
  have hL : Laplace (Measure.dirac s) = expPot s := by
    funext t
    simp [Laplace]
  rw [hL] at reg
  -- Only the best height needs to be a configuration: it bounds all competitors,
  -- including the endpoint zero of the half-open height interval.
  have hq : 0 < codeQ := by unfold codeQ; positivity
  have hcfg := configPrism (g s) (hq.trans (range s hs).1)
    (lt_trans (range s hs).2 (by norm_num))
  have best := (char s hs (g s)).mpr rfl
  have eq := (char s hs z).mp
    ⟨⟨hz.1.le,hz.2⟩,fun t ht => (reg.1.1.2 _ hcfg).trans (best.2 t ht)⟩
  rw [eq] at reg
  exact ⟨s, hs, reg⟩

end Sphere.Proofs
