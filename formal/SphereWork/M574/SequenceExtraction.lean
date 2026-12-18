import SphereWork.M574.SequenceContradiction
import SphereWork.M574.InputBounds
import SphereWork.M574.Bridge

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574

open Sphere Sphere.Tasks
open Sphere.Work.M574.M2

/-- If the second-order bounds hold, then the distance to the parity projection is `o(ε)`. -/
theorem eventually_offset_lt
    (hM572 : M572) {s : ℝ → ℝ} (hs : smallPath s)
    {C K3 : ℝ} (hCpos : 0 < C) (hK3 : 0 ≤ K3)
    (hSecond : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε →
      ∀ (X Y : Points 8),
        centerCapMin (s ε) (1 / 3 - ε) X → shape X = shape Y →
        nearCube Y (C * Real.sqrt ε) →
        ‖cubeA Y‖ + dist Y (parityProjection Y) ≤ C * ε →
        |(∑ a : Fin 3, (cubeA Y a / ε) ^ 2) - 6| < η ∧
          offDiagSq Y ≤ K3 * ε ^ 3) :
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε →
      ∀ (X Y : Points 8),
        centerCapMin (s ε) (1 / 3 - ε) X → shape X = shape Y →
        nearCube Y (C * Real.sqrt ε) →
        ‖cubeD Y‖ ≤ C * Real.sqrt ε →
        ‖cubeA Y‖ + dist Y (parityProjection Y) ≤ C * ε →
        dist Y (parityProjection Y) < η * ε := by
  intro η hη
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨εs, hεtend, hεbad⟩ := Filter.exists_seq_forall_of_frequently hnot
  push_neg at hεbad
  -- hεbad n includes positivity, witnesses X,Y, all hypotheses and `η * ε ≤ dist`
  have hε0s : ∀ n, 0 < εs n := fun n => (hεbad n).1
  have hεs0 : Tendsto εs atTop (𝓝 0) := hεtend.mono_right nhdsWithin_le_nhds
  -- eventually `C * sqrt (εs n) ≤ 1/10`
  have hsqrt : Tendsto (fun n => Real.sqrt (εs n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hεs0
    simpa [Function.comp_def] using h
  have hr'ev : ∀ᶠ n in atTop, C * Real.sqrt (εs n) ≤ 1 / 10 := by
    have h0 : Tendsto (fun n => C * Real.sqrt (εs n)) atTop (𝓝 0) := by
      simpa using hsqrt.const_mul C
    have h := h0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 10)
    filter_upwards [h] with n hn
    exact le_of_lt hn
  obtain ⟨N, hN⟩ := (eventually_atTop).mp hr'ev
  -- shifted witnesses
  let ε : ℕ → ℝ := fun n => εs (n + N)
  have hε0 : ∀ n, 0 < ε n := fun n => hε0s (n + N)
  have hεwithin : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    have ht : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
    exact hεtend.comp ht
  have hε : Tendsto ε atTop (𝓝 0) := hεwithin.mono_right nhdsWithin_le_nhds
  have hr' : ∀ n, C * Real.sqrt (ε n) ≤ 1 / 10 := fun n => hN (n + N) (by omega)
  -- choose witnesses for the shifted sequence
  let Xs : ℕ → Points 8 := fun n => (hεbad (n + N)).2.choose
  let Ys : ℕ → Points 8 := fun n => ((hεbad (n + N)).2.choose_spec).choose
  have hprop : ∀ n, centerCapMin (s (ε n)) (1 / 3 - ε n) (Xs n) ∧
      shape (Xs n) = shape (Ys n) ∧ nearCube (Ys n) (C * Real.sqrt (ε n)) ∧
      ‖cubeD (Ys n)‖ ≤ C * Real.sqrt (ε n) ∧
      ‖cubeA (Ys n)‖ + dist (Ys n) (parityProjection (Ys n)) ≤ C * ε n ∧
      η * ε n ≤ dist (Ys n) (parityProjection (Ys n)) := by
    intro n
    exact ((hεbad (n + N)).2.choose_spec).choose_spec
  -- basic hypotheses for `Ys`
  have hunit : ∀ n, UnitPoints (Ys n) := fun n =>
    centerCapMin_unitPoints (centerCapMin_copy (hprop n).1 (hprop n).2.1)
  have hcent : ∀ n, Centered (Ys n) := fun n =>
    centerCapMin_centered (centerCapMin_copy (hprop n).1 (hprop n).2.1)
  have hmax : ∀ n, MaxLe (Ys n) (1 / 3 - ε n) := fun n =>
    centerCapMin_maxLe (centerCapMin_copy (hprop n).1 (hprop n).2.1)
  have hnear : ∀ n, dist (Ys n) cubeRep < C * Real.sqrt (ε n) :=
    fun n => (hprop n).2.2.1.2
  have hsec : ∀ n, cubeSection (Ys n) := fun n => (hprop n).2.2.1.1
  have hDnorm : ∀ n, ‖cubeD (Ys n)‖ ≤ C * Real.sqrt (ε n) :=
    fun n => (hprop n).2.2.2.1
  have hAplus : ∀ n, ‖cubeA (Ys n)‖ + dist (Ys n) (parityProjection (Ys n)) ≤ C * ε n :=
    fun n => (hprop n).2.2.2.2.1
  have hdistP : ∀ n, dist (Ys n) (parityProjection (Ys n)) ≤ C * ε n := by
    intro n
    have h := hAplus n
    have hd := dist_nonneg (x := Ys n) (y := parityProjection (Ys n))
    have hnA := norm_nonneg (cubeA (Ys n))
    linarith
  have hAnorm : ∀ n, ‖cubeA (Ys n)‖ ≤ C * ε n := by
    intro n
    have h := hAplus n
    have hd := dist_nonneg (x := Ys n) (y := parityProjection (Ys n))
    have hnA := norm_nonneg (cubeA (Ys n))
    linarith
  have hbad : ∀ n, η * ε n ≤ dist (Ys n) (parityProjection (Ys n)) :=
    fun n => (hprop n).2.2.2.2.2
  -- limits extraction
  let Aseq : ℕ → Fin 3 → ℝ := fun n a => cubeA (Ys n) a / ε n
  let Dseq : ℕ → Fin 3 → ℝ := fun n a => cubeD (Ys n) a / Real.sqrt (ε n)
  let Wseq : ℕ → Points 8 := fun n => (ε n)⁻¹ • (Ys n - parityProjection (Ys n))
  have hAb : ∀ n a, |Aseq n a| ≤ C := by
    intro n a
    have hle : ‖cubeA (Ys n)‖ ≤ C * ε n := hAnorm n
    have hcoord : |cubeA (Ys n) a| ≤ C * ε n :=
      le_trans (norm_le_pi_norm (cubeA (Ys n)) a) hle
    rw [show Aseq n a = cubeA (Ys n) a / ε n from rfl, abs_div, abs_of_pos (hε0 n)]
    rw [div_le_iff₀ (hε0 n)]
    linarith
  have hDb : ∀ n a, |Dseq n a| ≤ C := by
    intro n a
    have hle : ‖cubeD (Ys n)‖ ≤ C * Real.sqrt (ε n) := hDnorm n
    have hcoord : |cubeD (Ys n) a| ≤ C * Real.sqrt (ε n) :=
      le_trans (norm_le_pi_norm (cubeD (Ys n)) a) hle
    have hsqrtpos : 0 < Real.sqrt (ε n) := Real.sqrt_pos.mpr (hε0 n)
    rw [show Dseq n a = cubeD (Ys n) a / Real.sqrt (ε n) from rfl, abs_div,
      abs_of_pos hsqrtpos]
    rw [div_le_iff₀ hsqrtpos]
    linarith
  have hWb : ∀ n i, ‖Wseq n i‖ ≤ C := by
    intro n i
    have hεn := hε0 n
    have hcoord : ‖Ys n i - parityProjection (Ys n) i‖ ≤ C * ε n := by
      have h := norm_sub_parityProjection_le_dist (Ys n) i
      have := hdistP n
      simpa only [dist_eq_norm] using le_trans h this
    have hWcoord : Wseq n i = (ε n)⁻¹ • (Ys n i - parityProjection (Ys n) i) := by
      simp [Wseq, PiLp.smul_apply]
    rw [hWcoord, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hεn]
    have h := mul_le_mul_of_nonneg_left hcoord (inv_nonneg.mpr hεn.le)
    have hcalc : (ε n)⁻¹ * (C * ε n) = C := by
      field_simp [hεn.ne']
    linarith
  obtain ⟨Ainf, Dinf, Winf, φ, hφ, hAlim, hDlim, hWlim⟩ :=
    exists_subseq_limits Aseq Dseq Wseq C C C hAb hDb hWb
  -- eventual second-order statements for sequences
  have hSum6 : ∀ η' > 0, ∀ᶠ n in atTop,
      |(∑ a : Fin 3, (cubeA (Ys n) a / ε n) ^ 2) - 6| < η' := by
    intro η' hη'
    have h := hεwithin.eventually (hSecond η' hη')
    filter_upwards [h] with n hn
    exact (hn (hε0 n) (Xs n) (Ys n) (hprop n).1 (hprop n).2.1 (hprop n).2.2.1 (hAplus n)).1
  have hOff : ∀ᶠ n in atTop, offDiagSq (Ys n) ≤ K3 * (ε n) ^ 3 := by
    have h := hεwithin.eventually (hSecond 1 zero_lt_one)
    filter_upwards [h] with n hn
    exact (hn (hε0 n) (Xs n) (Ys n) (hprop n).1 (hprop n).2.1 (hprop n).2.2.1 (hAplus n)).2
  -- pass to the subsequence
  exact seq_contradiction_of_limits hM572 (fun n => ε (φ n)) (fun n => Ys (φ n))
    hCpos hK3 hη
    (fun n => hε0 (φ n)) (hε.comp hφ.tendsto_atTop)
    (fun n => hr' (φ n))
    (fun n => hunit (φ n)) (fun n => hcent (φ n)) (fun n => hsec (φ n))
    (fun n => hnear (φ n)) (fun n => hmax (φ n)) (fun n => hdistP (φ n))
    (fun n => hDnorm (φ n)) (fun n => hAnorm (φ n)) (fun n => hbad (φ n))
    Ainf Dinf Winf
    (by simpa [Aseq] using hAlim)
    (by simpa [Dseq] using hDlim)
    (by
      intro i
      have h := hWlim i
      simpa [Wseq, PiLp.smul_apply] using h)
    (by
      intro η' hη'
      exact hφ.tendsto_atTop.eventually (hSum6 η' hη'))
    (by
      exact hφ.tendsto_atTop.eventually hOff)

end Sphere.Work.M574
