import SphereTasks.Part5
import SphereAudit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574
open Sphere Sphere.Tasks

/-! ### Input-side geometry for M574

Elementary consequences of the hypotheses of `M574`
(`smallPath`, `centerCapMin`, `centerCap`) and invariance of the relevant
quantities under `shape`/`Copies`.
-/

/-! #### Copies and `shape` -/

lemma copies_of_shape_eq {X Y : Points 8} (h : shape X = shape Y) : X ∈ Copies Y :=
  (shape_eq_iff X Y).mp h

lemma shape_eq_of_copies {X Y : Points 8} (h : X ∈ Copies Y) : shape X = shape Y :=
  (shape_eq_iff X Y).mpr h

lemma copies_symm {X Y : Points 8} (h : X ∈ Copies Y) : Y ∈ Copies X := by
  obtain ⟨Q, σ, hσ⟩ := h
  refine ⟨Q.symm, σ.symm, fun i => ?_⟩
  have h := hσ (σ.symm i)
  simp only [Equiv.apply_symm_apply] at h
  rw [h, Q.symm_apply_apply]

lemma copies_comp {X Y Z : Points 8} (hX : X ∈ Copies Y) (hY : Y ∈ Copies Z) :
    X ∈ Copies Z := by
  obtain ⟨Q, σ, hσ⟩ := hX
  obtain ⟨R, τ, hτ⟩ := hY
  refine ⟨R.trans Q, σ.trans τ, fun i => ?_⟩
  rw [hσ i, hτ (σ i)]
  simp [LinearIsometryEquiv.trans_apply, Equiv.trans_apply]

lemma configuration_copy {X Y : Points 8} (h : X ∈ Copies Y) (hY : Configuration Y) :
    Configuration X := by
  obtain ⟨Q, σ, hσ⟩ := h
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hQ : Q (Y (σ i)) = Q (Y (σ j)) := by
      simpa only [hσ i, hσ j] using hij
    exact σ.injective (hY.1 (Q.injective hQ))
  · intro i
    rw [hσ i, Q.norm_map]
    exact hY.2 (σ i)

lemma centered_copy {X Y : Points 8} (h : X ∈ Copies Y) (hY : Centered Y) :
    Centered X := by
  obtain ⟨Q, σ, hσ⟩ := h
  unfold Centered at hY ⊢
  calc
    ∑ i : Fin 8, X i = ∑ i : Fin 8, Q (Y (σ i)) := by
      exact Finset.sum_congr rfl fun i _ => hσ i
    _ = Q (∑ i : Fin 8, Y (σ i)) := by rw [map_sum]
    _ = Q (∑ i : Fin 8, Y i) := by rw [Equiv.sum_comp σ Y]
    _ = 0 := by rw [hY, map_zero]

lemma maxLe_copy {X Y : Points 8} {q : ℝ} (h : X ∈ Copies Y) (hY : MaxLe Y q) :
    MaxLe X q := by
  obtain ⟨Q, σ, hσ⟩ := h
  intro i j hij
  rw [hσ i, hσ j, Q.inner_map_map]
  have hne : σ i ≠ σ j := fun he => hij.ne (σ.injective he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hY (σ i) (σ j) hlt
  · rw [real_inner_comm]
    exact hY (σ j) (σ i) hgt

lemma configuration_of_shape_eq {X Y : Points 8} (h : shape X = shape Y)
    (hY : Configuration Y) : Configuration X :=
  configuration_copy (copies_of_shape_eq h) hY

lemma centered_of_shape_eq {X Y : Points 8} (h : shape X = shape Y)
    (hY : Centered Y) : Centered X :=
  centered_copy (copies_of_shape_eq h) hY

lemma maxLe_of_shape_eq {X Y : Points 8} {q : ℝ} (h : shape X = shape Y)
    (hY : MaxLe Y q) : MaxLe X q :=
  maxLe_copy (copies_of_shape_eq h) hY

lemma centerCap_copy {q : ℝ} {X Y : Points 8} (hY : centerCap q Y) (h : X ∈ Copies Y) :
    centerCap q X :=
  ⟨configuration_copy h hY.1, centered_copy h hY.2.1, maxLe_copy h hY.2.2⟩

lemma centerCap_of_shape_eq {q : ℝ} {X Y : Points 8} (hY : centerCap q Y)
    (h : shape X = shape Y) : centerCap q X :=
  centerCap_copy hY (copies_of_shape_eq h)

lemma energy_dot_copy (f : ℝ → ℝ) {X Y : Points 8} (h : shape X = shape Y) :
    Energy (dot f) X = Energy (dot f) Y :=
  Sphere.energy_eq_of_shape_eq (dot f)
    (fun x y => by unfold dot; rw [real_inner_comm])
    (fun Q x y => by unfold dot; rw [Q.inner_map_map]) h

lemma moment_copy {X Y : Points 8} (h : shape X = shape Y) (k : ℕ) :
    moment X k = moment Y k := by
  unfold moment
  exact energy_dot_copy (fun t => t ^ k) h

lemma centerCapMin_copy {s q : ℝ} {X Y : Points 8} (hX : centerCapMin s q X)
    (h : shape X = shape Y) : centerCapMin s q Y := by
  refine ⟨centerCap_of_shape_eq hX.1 h.symm, ?_⟩
  intro Z hZ
  rw [← energy_dot_copy (f := thresholdPot s) h]
  exact hX.2 Z hZ

/-! #### Consequences of `smallPath` -/

lemma smallPath_eventually_nonneg {s : ℝ → ℝ} (hs : smallPath s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ s ε := hs.1

lemma smallPath_ratio_tendsto_zero {s : ℝ → ℝ} (hs : smallPath s) :
    Tendsto (fun ε : ℝ => (s ε) ^ 2 / ε ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := hs.2

lemma smallPath_eventually_abs_le_mul {s : ℝ → ℝ} (hs : smallPath s) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), |s ε| ≤ c * ε := by
  have hratio : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist ((s ε) ^ 2 / ε ^ 3) 0 < c ^ 2 :=
    (Metric.tendsto_nhds.mp hs.2) (c ^ 2) (by positivity)
  filter_upwards [hratio, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε hdist hpos hle
  have hεpos : 0 < ε := hpos
  have hε3 : 0 < ε ^ 3 := by positivity
  have hsqdiv : (s ε) ^ 2 / ε ^ 3 < c ^ 2 := by
    have hnonneg : 0 ≤ (s ε) ^ 2 / ε ^ 3 := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
    exact hdist
  have hsq : (s ε) ^ 2 < (c * ε) ^ 2 := by
    have hmul : (s ε) ^ 2 < c ^ 2 * ε ^ 3 := by
      have := (div_lt_iff₀ hε3).mp hsqdiv
      simpa [mul_comm] using this
    have hε2 : ε ^ 3 ≤ ε ^ 2 := by
      have hε0 : 0 ≤ ε := hεpos.le
      have hsqε : 0 ≤ ε ^ 2 := by positivity
      have : ε ^ 2 * ε ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hle hsqε
      calc
        ε ^ 3 = ε ^ 2 * ε := by ring
        _ ≤ ε ^ 2 * 1 := this
        _ = ε ^ 2 := by ring
    calc
      (s ε) ^ 2 < c ^ 2 * ε ^ 3 := hmul
      _ ≤ c ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left hε2 (by positivity)
      _ = (c * ε) ^ 2 := by ring
  have hce : 0 ≤ c * ε := by positivity
  exact le_of_lt ((sq_lt_sq₀ (abs_nonneg _) hce).mp (by simpa [sq_abs] using hsq))

lemma smallPath_eventually_le_mul {s : ℝ → ℝ} (hs : smallPath s) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), s ε ≤ c * ε := by
  filter_upwards [smallPath_eventually_abs_le_mul hs hc] with ε hε
  exact (le_abs_self _).trans hε

lemma smallPath_tendsto_zero {s : ℝ → ℝ} (hs : smallPath s) :
    Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |s ε| ≤ 1 * ε :=
    smallPath_eventually_abs_le_mul hs one_pos
  have hlim : Tendsto (fun ε : ℝ => (1 : ℝ) * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝 (0 : ℝ)) (𝓝 0) := Filter.tendsto_id
    simpa using (h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  have habs : Tendsto (fun ε : ℝ => |s ε|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound hlim
  have h := (tendsto_zero_iff_abs_tendsto_zero s).mpr (by simpa [Function.comp_def] using habs)
  exact h

lemma smallPath_eventually_le_one {s : ℝ → ℝ} (hs : smallPath s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), s ε ≤ 1 := by
  filter_upwards [smallPath_eventually_le_mul hs one_pos, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε hle hpos h1
  have hεpos : 0 < ε := hpos
  have hε1 : ε ≤ 1 := h1
  linarith

end Sphere.Work.M574
