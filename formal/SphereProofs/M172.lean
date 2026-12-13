import SphereTasks.Part1TamAngles

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

namespace M172Work

private lemma two_var_push {f : ℝ → ℝ}
    (hS : StrictConcaveOn ℝ (Set.Ioo 0 Real.pi) f)
    {L R u v : ℝ}
    (hL : L ∈ Set.Ioo 0 Real.pi) (hR : R ∈ Set.Ioo 0 Real.pi) (hLR : L < R)
    (hu : u ∈ Set.Ioo L R) (_hv : v ∈ Set.Ioo L R) (hsum : u + v = L + R) :
    f L + f R < f u + f v := by
  have hRL : 0 < R - L := by linarith
  let lam := (R - u) / (R - L)
  let mu := (u - L) / (R - L)
  have hlam : 0 < lam := div_pos (by linarith [hu.2]) hRL
  have hmu : 0 < mu := div_pos (by linarith [hu.1]) hRL
  have h1 : lam + mu = 1 := by
    dsimp only [lam, mu]
    field_simp
    ring
  have h2 : mu + lam = 1 := by linarith
  have hu_eq : lam • L + mu • R = u := by
    dsimp only [lam, mu, smul_eq_mul]
    field_simp
    ring
  have hv_eq : mu • L + lam • R = v := by
    dsimp only [lam, mu, smul_eq_mul]
    have hv' : v = L + R - u := by linarith
    rw [hv']
    field_simp
    ring
  have hcu := hS.2 hL hR hLR.ne hlam hmu h1
  have hcv := hS.2 hL hR hLR.ne hmu hlam h2
  rw [hu_eq, smul_eq_mul, smul_eq_mul] at hcu
  rw [hv_eq, smul_eq_mul, smul_eq_mul] at hcv
  have hadd : (lam + mu) * f L + (mu + lam) * f R < f u + f v := by linarith
  rw [h1, h2, one_mul, one_mul] at hadd
  exact hadd

end M172Work
open M172Work

theorem verifiedM172 (hM170 : M170) (hM178 : M178) (hM171 : M171) : M172 := by
  intro t ht0 htq
  have hF : AngleFacts t := hM170 t ht0 htq
  have hC : AngleComparison t := hM178 t ht0 htq
  have hstrict : StrictConcaveOn ℝ (Set.Ioo 0 Real.pi) (adjacentAngle t) :=
    (hM171 t ht0 htq).1
  set a := alpha t
  set b := beta t
  set f := adjacentAngle t
  have ha_pos : 0 < a := by dsimp [a]; linarith [hF.range.1, Real.pi_pos]
  have h2a_pi : 2 * a < Real.pi := by dsimp [a]; linarith [hF.range.2]
  have ha_mem : a ∈ Set.Ioo 0 Real.pi := ⟨ha_pos, by linarith⟩
  have h2a_mem : 2 * a ∈ Set.Ioo 0 Real.pi := ⟨by linarith, h2a_pi⟩
  have hb_range : b ∈ Set.Ioo a (2 * a) := hF.betaRange
  have hb_mem : b ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hb_range.1], by linarith [hb_range.2]⟩
  have hfa : f a = 2 * a := hF.left
  have hf2a : f (2 * a) = a := hF.right
  have hfb : b ≤ f b := hC.leImage
  have hb_def : a + b = 2 * Real.pi - 2 * a := by
    dsimp only [a, b, beta]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy hsum
    have hsum' : x + y = a + b := by linarith
    have hxb : x < b := by linarith [hy.1]
    have hyb : y < b := by linarith [hx.1]
    have hpush := two_var_push hstrict ha_mem hb_mem hb_range.1
      ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hsum'
    linarith
  · intro x y z hx hy hz hsum
    set v' := x + y - a
    have hv'_low : a < v' := by dsimp only [v']; linarith [hx.1, hy.1]
    have hv'_high : v' < b := by
      dsimp only [v']
      linarith [hz.1, hb_def]
    have hv'_mem : v' ∈ Set.Ioo 0 Real.pi :=
      ⟨lt_trans ha_pos hv'_low, lt_trans hv'_high hb_mem.2⟩
    have hx_v' : x < v' := by dsimp only [v']; linarith [hy.1]
    have hy_v' : y < v' := by dsimp only [v']; linarith [hx.1]
    have hp1 := two_var_push hstrict ha_mem hv'_mem hv'_low
      ⟨hx.1, hx_v'⟩ ⟨hy.1, hy_v'⟩ (by dsimp only [v']; ring)
    have hzb : z < b := by linarith [hv'_low, hb_def]
    have hp2 := two_var_push hstrict ha_mem hb_mem hb_range.1
      ⟨hv'_low, hv'_high⟩ ⟨hz.1, hzb⟩ (by dsimp only [v']; linarith [hb_def])
    linarith
  · intro x y z hx hy hz hsum
    have h2pi_eq : 2 * Real.pi = 3 * a + b := by
      dsimp only [a, b, beta]
      ring
    rcases lt_trichotomy (x + y) (3 * a) with hlt | heq | hgt
    · set v' := x + y - a
      have hv'_low : a < v' := by dsimp only [v']; linarith [hx.1, hy.1]
      have hv'_high : v' < 2 * a := by dsimp only [v']; linarith
      have hv'_mem : v' ∈ Set.Ioo 0 Real.pi :=
        ⟨lt_trans ha_pos hv'_low, lt_trans hv'_high h2a_pi⟩
      have hp1 := two_var_push hstrict ha_mem hv'_mem hv'_low
        ⟨hx.1, by dsimp only [v']; linarith [hy.1]⟩
        ⟨hy.1, by dsimp only [v']; linarith [hx.1]⟩
        (by dsimp only [v']; ring)
      have hv'_b : b < v' := by dsimp only [v']; linarith [hz.2]
      have hz_b : b < z := by dsimp only [v'] at hv'_high; linarith
      have hp2 := two_var_push hstrict hb_mem h2a_mem hb_range.2
        ⟨hv'_b, hv'_high⟩ ⟨hz_b, hz.2⟩ (by dsimp only [v']; linarith)
      linarith
    · have hz_eq : z = b := by linarith
      have hp1 := two_var_push hstrict ha_mem h2a_mem (by linarith) hx hy (by linarith)
      rw [hz_eq]
      linarith
    · set u' := x + y - 2 * a
      have hu'_low : a < u' := by dsimp only [u']; linarith
      have hu'_high : u' < 2 * a := by dsimp only [u']; linarith [hx.2, hy.2]
      have hu'_mem : u' ∈ Set.Ioo 0 Real.pi :=
        ⟨lt_trans ha_pos hu'_low, lt_trans hu'_high h2a_pi⟩
      have hp1 := two_var_push hstrict hu'_mem h2a_mem hu'_high
        ⟨by dsimp only [u']; linarith [hy.2], hx.2⟩
        ⟨by dsimp only [u']; linarith [hx.2], hy.2⟩
        (by dsimp only [u']; ring)
      have hu'_b : u' < b := by dsimp only [u']; linarith [hz.1]
      have hzb : z < b := by dsimp only [u'] at hu'_low; linarith
      have hp2 := two_var_push hstrict ha_mem hb_mem hb_range.1
        ⟨hu'_low, hu'_b⟩ ⟨hz.1, hzb⟩ (by dsimp only [u']; linarith)
      linarith

end Sphere.Proofs
