import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Topology

noncomputable section

private def aa : ℝ := 1 + 1 / Real.sqrt 2
private def dd : ℝ := 1 - 1 / Real.sqrt 2
private def cc : ℝ := 53/27

private theorem constants : 0 ≤ dd ∧ dd ≤ cc ∧ 0 ≤ aa ∧ aa ≤ cc ∧ aa^5 + dd^5 ≤ cc^4 := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : (7:ℝ)/5 < Real.sqrt 2 := by nlinarith
  have hinv : (1 / Real.sqrt 2)^2 = 1/2 := by field_simp; nlinarith
  have h5 : aa^5 + dd^5 = 29/2 := by
    dsimp [aa, dd]
    calc
      _ = 2 + 20*(1 / Real.sqrt 2)^2 + 10*(1 / Real.sqrt 2)^4 := by ring
      _ = _ := by rw [show (1 / Real.sqrt 2)^4 = ((1 / Real.sqrt 2)^2)^2 by ring, hinv]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [dd]; rw [sub_nonneg, div_le_one hp]; linarith
  · dsimp [dd, cc]
    have hx : 0 ≤ 1 / Real.sqrt 2 := by positivity
    linarith
  · dsimp [aa]; positivity
  · dsimp [aa, cc]
    have hx : 1 / Real.sqrt 2 ≤ (5:ℝ)/7 := by rw [div_le_iff₀ hp]; nlinarith
    linarith
  · rw [h5]; norm_num [cc]

private theorem dominance (n : ℕ) : aa^(n+5) + dd^(n+5) ≤ cc^(n+4) := by
  obtain ⟨hd, hdc, ha, hac, hbase⟩ := constants
  have hc : 0 ≤ cc := le_trans hd hdc
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    have hA := mul_le_mul_of_nonneg_right hac (pow_nonneg ha (n+5))
    have hD := mul_le_mul_of_nonneg_right hdc (pow_nonneg hd (n+5))
    have hI := mul_le_mul_of_nonneg_left ih hc
    change aa^((n+5)+1) + dd^((n+5)+1) ≤ cc^((n+4)+1)
    calc
      aa^((n+5)+1) + dd^((n+5)+1) = aa^(n+5)*aa + dd^(n+5)*dd := by
        rw [pow_succ aa (n+5), pow_succ dd (n+5)]
      _ ≤ cc * cc^(n+4) := by nlinarith
      _ = cc^((n+4)+1) := by rw [pow_succ]; ring

private theorem derivative_bound (n : ℕ) (x : ℝ) (hx : (13:ℝ)/40 ≤ x) (hx' : x ≤ 1/3) :
    (aa^(n+5) + dd^(n+5)) * (1-x)^(n+4) ≤ (1+x)^(n+4) := by
  have hxx : 0 ≤ 1-x := by linarith
  have hc : 0 ≤ cc := by norm_num [cc]
  have hle : cc * (1-x) ≤ 1+x := by dsimp [cc]; linarith
  have hp := pow_le_pow_left₀ (mul_nonneg hc hxx) hle (n+4)
  rw [mul_pow] at hp
  have hd := mul_le_mul_of_nonneg_right (dominance n) (pow_nonneg hxx (n+4))
  exact le_trans hd hp

private def energyPoly (n : ℕ) (x : ℝ) :=
  8*(1+x)^n + 4*(2*x)^n + 8*(aa*(1-x))^n + 8*(dd*(1-x))^n

private theorem poly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (energyPoly (n+5))
      (8*((n+5:ℕ):ℝ)*((1+x)^(n+4)+(2*x)^(n+4) - (aa^(n+5)+dd^(n+5))*(1-x)^(n+4))) x := by
  let k := n+5
  have hx := hasDerivAt_id x
  have h1 := ((hasDerivAt_const x (1:ℝ)).add hx).pow k
  have h2 := (hx.const_mul (2:ℝ)).pow k
  have h3 := (((hasDerivAt_const x (1:ℝ)).sub hx).const_mul aa).pow k
  have h4 := (((hasDerivAt_const x (1:ℝ)).sub hx).const_mul dd).pow k
  have ht := ((h1.const_mul 8).add (h2.const_mul 4)).add ((h3.const_mul 8).add (h4.const_mul 8))
  have hkm : k-1 = n+4 := by dsimp [k]
  have hk : k = (n+4)+1 := by dsimp [k]
  have hka : aa^k = aa^(n+4)*aa := by rw [hk, pow_succ]
  have hkd : dd^k = dd^(n+4)*dd := by rw [hk, pow_succ]
  convert ht using 1
  · ext t; simp only [energyPoly, k, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]; ring
  · simp only [hkm, mul_pow] at *
    rw [hka, hkd]
    dsimp [k] at *
    ring

private theorem poly_mono (n : ℕ) : MonotoneOn (energyPoly (n+5)) (Set.Icc ((13:ℝ)/40) (1/3)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
  · intro x hx
    exact (poly_deriv n x).continuousAt.continuousWithinAt
  · intro x hx
    exact (poly_deriv n x).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have h1 := derivative_bound n x hx1.le hx2.le
    have h2 : 0 ≤ (2*x)^(n+4) := pow_nonneg (by linarith) _
    have h3 : (0:ℝ) ≤ ((n+5:ℕ):ℝ) := by positivity
    exact mul_nonneg (by positivity) (by linarith)

set_option maxHeartbeats 2000000 in
theorem verifiedM428 (hM405 : M405) : M428 := by
  intro X d L hd hd' hL
  dsimp only
  let v : ℝ := max d (min (1/3) L)
  let w : ℝ := sharedH X (min (0.325:ℝ) v)
  change w ≤ v ∧ ∀ k : ℕ, 5 ≤ k → shiftSum (antiprism w) k ≤ shiftSum (antiprism v) k
  have hs : hStar X ≤ 1/3 := by
    unfold hStar
    have := Real.sqrt_nonneg ((‖∑ i, X i‖^2 + frameError X)/96)
    linarith
  have hvupper : v ≤ 1/3 := by dsimp [v]; apply max_le <;> linarith [min_le_left (1/3:ℝ) L]
  have hsv : hStar X ≤ v := by
    dsimp [v]
    exact le_trans (le_min hs hL) (le_max_right _ _)
  have hwv : w ≤ v := by dsimp [w, sharedH]; exact max_le (min_le_right _ _) hsv
  refine ⟨hwv, ?_⟩
  intro k hk
  by_cases heq : w = v
  · rw [heq]
  · have hvlarge : (13:ℝ)/40 < v := by
      by_contra hc
      have hvsmall : v ≤ (0.325:ℝ) := by push_neg at hc; linarith
      have : v ≤ w := by dsimp [w, sharedH]; exact le_trans (by rw [min_eq_right hvsmall]) (le_max_left _ _)
      exact heq (le_antisymm hwv this)
    have hwlarge : (13:ℝ)/40 ≤ w := by
      dsimp [w, sharedH]
      have : (0.325:ℝ) ≤ min (0.325:ℝ) v := le_min le_rfl (by linarith)
      have this' : (13:ℝ)/40 ≤ min (0.325:ℝ) v := by convert this using 1 <;> norm_num
      exact le_trans this' (le_max_left _ _)
    have hwl : 0 < w := by linarith
    have hw1 : w < 1 := by linarith
    have hvl : 0 < v := by linarith
    have hv1 : v < 1 := by linarith
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
    have hn' : k = n+5 := by omega
    rw [hn']
    have hmono := poly_mono n ⟨hwlarge, le_trans hwv hvupper⟩ ⟨hvlarge.le, hvupper⟩ hwv
    have hformula (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : shiftSum (antiprism t) (n+5) = energyPoly (n+5) t := by
      have h405 := (hM405.2.2.2.2 t ht ht1).2.1 (fun x => (1+x)^(n+5))
      change Energy (dot _) _ = _
      rw [h405]
      unfold squareEnergy energyPoly aa dd
      congr 1 <;> congr 1 <;> ring
    rw [hformula w hwl hw1, hformula v hvl hv1]
    exact hmono
end
end Sphere.Proofs
