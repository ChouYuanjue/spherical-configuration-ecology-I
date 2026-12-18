import SphereWork.M574.LimitAux

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574

open Sphere Sphere.Tasks

instance : ProperSpace (Fin 3 → ℝ) := FiniteDimensional.proper ℝ (Fin 3 → ℝ)

/-- Bounded sequences in `Fin 3 → ℝ` have convergent subsequences. -/
lemma exists_subseq_tendsto_fin3 (f : ℕ → Fin 3 → ℝ) {M : ℝ}
    (hf : ∀ n a, |f n a| ≤ M) :
    ∃ g : Fin 3 → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (f ∘ φ) atTop (𝓝 g) := by
  classical
  have hM : 0 ≤ M := le_trans (abs_nonneg (f 0 0)) (hf 0 0)
  have hmem : ∀ n, f n ∈ Metric.closedBall (0 : Fin 3 → ℝ) M := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    apply pi_norm_le_iff_of_nonneg hM |>.mpr
    intro a
    simpa [Real.norm_eq_abs] using hf n a
  obtain ⟨g, hgmem, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : Fin 3 → ℝ) M).tendsto_subseq hmem
  exact ⟨g, φ, hφ, hlim⟩

/-- Bounded sequences in `Points 8` have convergent subsequences. -/
lemma exists_subseq_tendsto_points (f : ℕ → Points 8) {M : ℝ}
    (hf : ∀ n i, ‖f n i‖ ≤ M) :
    ∃ g : Points 8, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (f ∘ φ) atTop (𝓝 g) := by
  have : ProperSpace (Points 8) := FiniteDimensional.proper ℝ (Points 8)
  have hM : 0 ≤ M := le_trans (norm_nonneg (f 0 0)) (hf 0 0)
  have hmem : ∀ n, f n ∈ Metric.closedBall (0 : Points 8) M := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    apply pi_norm_le_iff_of_nonneg hM |>.mpr
    intro i
    exact hf n i
  obtain ⟨g, hgmem, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : Points 8) M).tendsto_subseq hmem
  exact ⟨g, φ, hφ, hlim⟩

/-- Simultaneous extraction for `A`, `D` and `W`. -/
lemma exists_subseq_limits
    (A D : ℕ → Fin 3 → ℝ) (W : ℕ → Points 8)
    (MA MD MW : ℝ)
    (hA : ∀ n a, |A n a| ≤ MA)
    (hD : ∀ n a, |D n a| ≤ MD)
    (hW : ∀ n i, ‖W n i‖ ≤ MW) :
    ∃ Ainf : Fin 3 → ℝ, ∃ Dinf : Fin 3 → ℝ, ∃ Winf : Points 8,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ a : Fin 3, Tendsto (fun n => A (φ n) a) atTop (𝓝 (Ainf a))) ∧
      (∀ a : Fin 3, Tendsto (fun n => D (φ n) a) atTop (𝓝 (Dinf a))) ∧
      (∀ i : Fin 8, Tendsto (fun n => W (φ n) i) atTop (𝓝 (Winf i))) := by
  obtain ⟨Ainf, φ1, hφ1, hA1⟩ := exists_subseq_tendsto_fin3 A hA
  have hD1 : ∀ n a, |D (φ1 n) a| ≤ MD := fun n a => hD (φ1 n) a
  obtain ⟨Dinf, φ2, hφ2, hD2⟩ := exists_subseq_tendsto_fin3 (fun n => D (φ1 n)) hD1
  have hW2 : ∀ n i, ‖W (φ1 (φ2 n)) i‖ ≤ MW := fun n i => hW (φ1 (φ2 n)) i
  obtain ⟨Winf, φ3, hφ3, hW3⟩ := exists_subseq_tendsto_points (fun n => W (φ1 (φ2 n))) hW2
  refine ⟨Ainf, Dinf, Winf, φ1 ∘ φ2 ∘ φ3, hφ1.comp (hφ2.comp hφ3), ?_, ?_, ?_⟩
  · intro a
    have h1 : Tendsto (fun n => A (φ1 n) a) atTop (𝓝 (Ainf a)) :=
      Tendsto.comp ((continuous_apply a).tendsto (Ainf)) hA1
    have h2 := h1.comp (StrictMono.tendsto_atTop (hφ2.comp hφ3))
    simpa [Function.comp_def] using h2
  · intro a
    have h1 : Tendsto (fun n => D (φ1 (φ2 n)) a) atTop (𝓝 (Dinf a)) :=
      Tendsto.comp ((continuous_apply a).tendsto (Dinf)) hD2
    have h2 := h1.comp (StrictMono.tendsto_atTop hφ3)
    simpa [Function.comp_def] using h2
  · intro i
    have h := Tendsto.comp ((continuous_apply i).tendsto (Winf)) hW3
    simpa [Function.comp_def] using h

end Sphere.Work.M574
