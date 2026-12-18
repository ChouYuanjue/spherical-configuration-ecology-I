import SphereWork.M506.Reach

noncomputable section
namespace Sphere.Proofs.M506Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {X Y : Points n}

lemma energy_gram (f : ℝ → ℝ) (e : ∀ i j, ⟪X i,X j⟫ = ⟪Y i,Y j⟫) :
    Energy (dot f) X = Energy (dot f) Y := by
  simp only [Energy,dot,e]

private lemma doubled (f : ℝ → ℝ) (X : Points n) :
    Energy (dot f) X + Energy (dot f) X =
      ∑ i, ∑ j, if i = j then 0 else f ⟪X i,X j⟫ := by
  let e (i j : Fin n) := if i < j then f ⟪X i,X j⟫ else 0
  have h : Energy (dot f) X = ∑ i, ∑ j, e i j := by
    simp only [Energy,dot,e,Finset.sum_filter]
  have he (i j : Fin n) : (if i = j then 0 else f ⟪X i,X j⟫) = e i j + e j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [e,h,h.ne,h.not_gt]
    · simp [h,e]
    · simp [e,h,h.ne',h.not_gt,real_inner_comm (X i) (X j)]
  simp only [h,he,Finset.sum_add_distrib]
  exact congrArg ((∑ i, ∑ j, e i j) + ·) Finset.sum_comm

lemma energy_move (f : ℝ → ℝ) (Q : O) (σ : Equiv.Perm (Fin n))
    (e : ∀ i, Y i = Q (X (σ i))) : Energy (dot f) Y = Energy (dot f) X := by
  have h : Energy (dot f) Y + Energy (dot f) Y = Energy (dot f) X + Energy (dot f) X := by
    rw [doubled,doubled,← Equiv.sum_comp σ (fun i => ∑ j, if i = j then 0 else f ⟪X i,X j⟫)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp σ (fun j => if σ i = j then 0 else f ⟪X (σ i),X j⟫)]
    simp only [e,Q.inner_map_map,EmbeddingLike.apply_eq_iff_eq]
  linarith

lemma config_move (hc : Configuration X) (Q : O) (σ : Equiv.Perm (Fin n)) :
    Configuration (fun i => Q (X (σ i))) :=
  ⟨Q.injective.comp (hc.1.comp σ.injective),fun _ => (Q.norm_map _).trans (hc.2 _)⟩

lemma align (hc : Configuration X) {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, ∀ Y : Points n, Configuration Y → dist (shape X) (shape Y) < d →
      ∃ v : sectionSpace X, ‖v‖ < r ∧ ∀ f, Energy (dot f) (sliceMap X v) = Energy (dot f) Y := by
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp (reach hc r hr)
  refine ⟨d,hd,fun Y hY hy => ?_⟩
  obtain ⟨Q,σ,he⟩ := (shape_dist_le_iff X Y dist_nonneg).mp (le_refl _)
  let Z := fun i => Q (Y (σ i))
  have hZ : dist Z X < d := by
    rw [dist_comm]
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr ?_) hy
    intro i
    rw [dist_eq_norm]
    exact he i
  obtain ⟨v,hv,e⟩ := h hZ (config_move hY Q σ)
  exact ⟨v,hv,fun f => (energy_gram f e).symm.trans (energy_move f Q σ (fun _ => rfl))⟩

end Sphere.Proofs.M506Work
