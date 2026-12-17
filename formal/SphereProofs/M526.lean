import SphereTasks.Part5
import SphereWork.M526.GapMargin

namespace Sphere.Proofs
open Sphere.Tasks
open Sphere M526Work Filter Set
open scoped Topology BigOperators

theorem verifiedM526 (hM522 : M522) (hM523 : M523) (hM524 : M524) (hM525 : M525) : M526 := by
  intro s hs
  have hsp := positive_exponent hM523 hs
  obtain ⟨C₀,hC₀,hrep⟩ := hM522 s hsp
  obtain ⟨r,C,hr,hC,hTaylor⟩ := trueEnergyTaylor s
  obtain ⟨η,hη,hmargin⟩ := eventualStrictMargin hM523 hM524 hs C C₀
  have htri := eventual_triangle hC₀.le hη
  have hB0 : 0 < sevenCoef 3 s codeM := by
    rcases lt_or_eq_of_le hs with hs' | he
    · exact (above_threshold_coeff_pos hM523 hs').2
    · subst s
      exact (threshold_coeff_margin hM523 hM524).2.1
  have hB := (capCoef_tendsto 3 s).eventually_const_lt hB0
  let d : ℝ := min r (min (r/(C₀+1)) (1/4-codeM))
  have hc1 : 0 < C₀+1 := by linarith
  have hd : 0 < d := lt_min hr (lt_min (div_pos hr hc1) (sub_pos.mpr codeM_quarter))
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < d := nhdsWithin_le_nhds (Iio_mem_nhds hd)
  filter_upwards [self_mem_nhdsWithin, hrep, hmargin, htri, hB, hsmall] with δ hp hrp hmg ht hb hsm
  have hp' : 0 < δ := hp
  have hd₁ : δ < r := hsm.trans_le (min_le_left _ _)
  have hd₂ : δ < r/(C₀+1) := hsm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd₃ : δ < 1/4-codeM := hsm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hm : 0 < codeM+δ := add_pos codeM_pos hp'
  have hm' : codeM+δ < 1/4 := by linarith only [hd₃]
  intro X _
  refine center_characterization (le_add_of_nonneg_right hp'.le) hm' hrp ?_ X
  intro z hz hzn hcap hne
  have hzsmall : ‖z‖ < r := by
    apply hzn.trans_lt
    have hh := (lt_div_iff₀ hc1).mp hd₂
    nlinarith only [hh, hp']
  have hmnear : |codeM+δ-codeM| < r := by
    rwa [show codeM+δ-codeM=δ by ring, abs_of_pos hp']
  have hE := hTaylor (codeM+δ) z hmnear hzsmall hm hm' hz
  let R := Energy (dot (softExp s)) (gapPoints (codeM+δ) z) -
      Energy (dot (softExp s)) (center (codeM+δ)) -
      sevenCoef 2 s (codeM+δ)/6*gapSquare z - sevenCoef 3 s (codeM+δ)/2*gapProduct z
  have hrem := remainder_absorb hC hzn (show |R| ≤ C*‖z‖^4/24 from hE)
  have hpos : 0 < (sevenL+η)*δ := mul_pos (add_pos sevenL_pos hη) hp'
  have hg := strictCubicGap hM525 hpos hb hz (ht z hz hzn hcap) hne hmg hrem
  dsimp only [R] at hg
  linarith only [hg]
