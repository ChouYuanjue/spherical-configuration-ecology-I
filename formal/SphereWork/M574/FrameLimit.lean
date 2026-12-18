import SphereWork.M574.EdgeBounds

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574

open Sphere Sphere.Tasks
open Sphere.Work.M574.M2

/-- Coordinatewise expansion of `vFrame` along `Y = P + ε W`. -/
lemma vFrame_add_smul_expand (P Y W : Points 8) (ε : ℝ)
    (hY : ∀ i, Y i = P i + ε • W i) (a b : Fin 3) :
    vFrame Y a b = vFrame P a b +
      ε * (∑ i : Fin 8, (P i a * W i b + W i a * P i b)) +
      ε ^ 2 * (∑ i : Fin 8, W i a * W i b) := by
  unfold vFrame
  simp only [Matrix.of_apply]
  have hpt : ∀ i : Fin 8,
      Y i a * Y i b = P i a * P i b +
        ε * (P i a * W i b + W i a * P i b) + ε ^ 2 * (W i a * W i b) := by
    intro i
    rw [hY i]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  calc (∑ i : Fin 8, Y i a * Y i b)
      = ∑ i : Fin 8, (P i a * P i b +
          ε * (P i a * W i b + W i a * P i b) + ε ^ 2 * (W i a * W i b)) := by
        apply Finset.sum_congr rfl; intro i _
        rw [hpt i]
    _ = (∑ i : Fin 8, P i a * P i b) +
          ε * (∑ i : Fin 8, (P i a * W i b + W i a * P i b)) +
          ε ^ 2 * (∑ i : Fin 8, W i a * W i b) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- If the off-diagonal frame entries are `O(ε^{3/2})`, then the limiting
velocity has zero off-diagonal frame derivative. -/
lemma frameComp_eq_zero_of_offDiagSq
    (P Y W : ℕ → Points 8) (Wlim : Points 8) (ε : ℕ → ℝ) {K3 : ℝ}
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hK3 : 0 ≤ K3)
    (hP : ∀ n, parityProjection (Y n) = P n)
    (hPlim : ∀ i : Fin 8, Tendsto (fun n => P n i) atTop (𝓝 (cubeRep i)))
    (hWlim : ∀ i : Fin 8, Tendsto (fun n => W n i) atTop (𝓝 (Wlim i)))
    (hY : ∀ n i, Y n i = P n i + ε n • W n i)
    (hoff : ∀ᶠ n in atTop, offDiagSq (Y n) ≤ K3 * (ε n) ^ 3)
    {a b : Fin 3} (hab : a ≠ b) :
    (∑ i : Fin 8, (cubeRep i a * Wlim i b + Wlim i a * cubeRep i b)) = 0 := by
  have hPcoord : ∀ (i : Fin 8) (c : Fin 3),
      Tendsto (fun n => P n i c) atTop (𝓝 (cubeRep i c)) := by
    intro i c
    have hcont : Continuous (fun x : E => x c) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) c
    exact Tendsto.comp (hcont.tendsto (cubeRep i)) (hPlim i)
  have hWcoord : ∀ (i : Fin 8) (c : Fin 3),
      Tendsto (fun n => W n i c) atTop (𝓝 (Wlim i c)) := by
    intro i c
    have hcont : Continuous (fun x : E => x c) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) c
    exact Tendsto.comp (hcont.tendsto (Wlim i)) (hWlim i)
  let L : ℕ → ℝ := fun n => ∑ i : Fin 8,
    (P n i a * W n i b + W n i a * P n i b)
  let Q : ℕ → ℝ := fun n => ∑ i : Fin 8, W n i a * W n i b
  have hL : Tendsto L atTop (𝓝 (∑ i : Fin 8, (cubeRep i a * Wlim i b + Wlim i a * cubeRep i b))) := by
    have hterm : ∀ i : Fin 8, Tendsto (fun n => P n i a * W n i b +
        W n i a * P n i b) atTop
        (𝓝 (cubeRep i a * Wlim i b + Wlim i a * cubeRep i b)) := by
      intro i
      exact ((hPcoord i a).mul (hWcoord i b)).add ((hWcoord i a).mul (hPcoord i b))
    have hsum := tendsto_sum_finset (Finset.univ : Finset (Fin 8)) (fun i _ => hterm i)
    simpa [L] using hsum
  let Q : ℕ → ℝ := fun n => ∑ i : Fin 8, W n i a * W n i b
  have hQlim : Tendsto Q atTop (𝓝 (∑ i : Fin 8, Wlim i a * Wlim i b)) := by
    have hterm : ∀ i : Fin 8, Tendsto (fun n => W n i a * W n i b) atTop
        (𝓝 (Wlim i a * Wlim i b)) := fun i => (hWcoord i a).mul (hWcoord i b)
    have := tendsto_sum_finset (Finset.univ : Finset (Fin 8)) (fun i _ => hterm i)
    simpa [Q] using this
  have hLQ : Tendsto (fun n => L n + ε n * Q n) atTop
      (𝓝 ((∑ i : Fin 8, (cubeRep i a * Wlim i b + Wlim i a * cubeRep i b)) +
        0 * (∑ i : Fin 8, Wlim i a * Wlim i b))) :=
    hL.add (hε.mul hQlim)
  have hLQ0 : Tendsto (fun n => L n + ε n * Q n) atTop (𝓝 0) := by
    have hsroot : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hε
      simpa [Function.comp_def] using h
    have hboundlim : Tendsto (fun n => Real.sqrt K3 * Real.sqrt (ε n)) atTop (𝓝 0) := by
      simpa using hsroot.const_mul (Real.sqrt K3)
    have hbound : ∀ᶠ n in atTop, |L n + ε n * Q n| ≤ Real.sqrt K3 * Real.sqrt (ε n) := by
      filter_upwards [hoff] with n hoffn
      have hεn := hε0 n
      have hv := vFrame_add_smul_expand (P n) (Y n) (W n) (ε n) (hY n) a b
      have hPab : vFrame (P n) a b = 0 := by
        rw [← hP n]
        exact vFrame_parityProjection_offdiag (Y n) hab
      have heq : L n + ε n * Q n = vFrame (Y n) a b / ε n := by
        rw [hv, hPab]
        field_simp [hεn.ne']
        ring
      rw [heq, abs_div, abs_of_pos hεn]
      have hv2 : (vFrame (Y n) a b) ^ 2 ≤ K3 * (ε n) ^ 3 := by
        exact le_trans (offDiagSq_entry_le (Y n) hab) hoffn
      have hsq : (|vFrame (Y n) a b| / ε n) ^ 2 ≤ K3 * ε n := by
        rw [div_pow, sq_abs]
        rw [div_le_iff₀ (pow_pos hεn 2)]
        nlinarith [hv2, pow_pos hεn 2, pow_pos hεn 3]
      have hx0 : 0 ≤ |vFrame (Y n) a b| / ε n := by positivity
      have hle := (Real.le_sqrt hx0 (mul_nonneg hK3 hεn.le)).mpr hsq
      rwa [Real.sqrt_mul hK3] at hle
    have habs : Tendsto (fun n => |L n + ε n * Q n|) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg _)) hbound hboundlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  have huniq := tendsto_nhds_unique hLQ hLQ0
  simpa using huniq

end Sphere.Work.M574
