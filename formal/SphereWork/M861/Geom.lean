import SphereWork.M861.Basic

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

namespace Sphere.Proofs.M861

structure GoodConfig (X : Points 7) : Prop where
  inj : Function.Injective X
  norm_one : ∀ i, ‖X i‖ = 1
  inner_gt : ∀ i j, i ≠ j → (-499 : ℝ)/500 < ⟪X i, X j⟫
  inner_lt_one : ∀ i j, i ≠ j → ⟪X i, X j⟫ < 1
  four_fullrank : ∀ f : Fin 4 → Fin 7, Function.Injective f → FullRank (X ∘ f)

lemma innerValues_mem (X : Points 7) {i j : Fin 7} (hij : i ≠ j) :
    ⟪X i, X j⟫ ∈ InnerValues X := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, rfl⟩
  · exact ⟨j, i, h, by rw [real_inner_comm]⟩

lemma goodConfig_of_smallSeven {X : Points 7} (h855 : M855) (hsmall : smallSeven X) :
    GoodConfig X := by
  rcases hsmall with ⟨hconf, hmax, htriv⟩
  have h855X := h855 X ⟨hconf, hmax, htriv⟩
  refine ⟨hconf.1, hconf.2, ?_, ?_, h855X.2.1⟩
  · intro i j hij
    exact h855X.1 _ (innerValues_mem X hij)
  · intro i j hij
    have hmem := innerValues_mem X hij
    have hlow := h855X.1 _ hmem
    have hle : ⟪X i, X j⟫ ≤ sevenCut := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hmax i j h
      · rw [real_inner_comm]; exact hmax j i h
    have hq : sevenCut < (1 : ℝ) := by norm_num [sevenCut]
    linarith

lemma inner_self_eq_one {X : Points 7} (hG : GoodConfig X) (i : Fin 7) :
    ⟪X i, X i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hG.norm_one i]
  norm_num

lemma pair_linearIndependent {X : Points 7} (hG : GoodConfig X)
    {i j : Fin 7} (hij : i ≠ j) :
    LinearIndependent ℝ ![X i, X j] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : ⟪X i, s • X i + t • X j⟫ = 0 := by rw [hst, inner_zero_right]
  have h2 : ⟪X j, s • X i + t • X j⟫ = 0 := by rw [hst, inner_zero_right]
  simp only [inner_add_right, inner_smul_right, inner_self_eq_one hG] at h1 h2
  let c : ℝ := ⟪X i, X j⟫
  have h1' : s + t * c = 0 := by simpa [c, mul_comm] using h1
  have h2' : s * c + t = 0 := by
    have h := h2
    rw [real_inner_comm] at h
    simpa [c, mul_comm] using h
  have hlow := hG.inner_gt i j hij
  have hup := hG.inner_lt_one i j hij
  have hc : c ^ 2 < 1 := by
    dsimp [c]
    nlinarith
  have hdet : t * (1 - c ^ 2) = 0 := by
    linear_combination h2' - c * h1'
  have ht : t = 0 := by
    rcases mul_eq_zero.mp hdet with h | h
    · exact h
    · nlinarith
  subst ht
  simp at h1'
  exact ⟨by simpa [h1'] using h1', rfl⟩

lemma tripleVec_linearIndependent_iff {X : Points 7} (hG : GoodConfig X)
    {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    LinearIndependent ℝ ![X i, X j, X k] ↔
      (∀ c : Fin 3 → ℝ, c 0 • X i + c 1 • X j + c 2 • X k = 0 → ∀ t, c t = 0) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc t
    have := h c (by
      simpa [Fin.sum_univ_succ, add_assoc, mul_comm] using hc)
    exact this t
  · intro h c hc t
    apply h c
    simpa [Fin.sum_univ_succ, add_assoc, mul_comm] using hc

lemma dep_triple_coeffs {X : Points 7} (hG : GoodConfig X)
    {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdep : ¬ LinearIndependent ℝ ![X i, X j, X k]) :
    ∃ c : Fin 3 → ℝ, (∀ t, c t ≠ 0) ∧
      c 0 • X i + c 1 • X j + c 2 • X k = 0 := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hsum, ⟨t0, ht0⟩⟩ := hdep
  have hsum' : g 0 • X i + g 1 • X j + g 2 • X k = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  refine ⟨g, ?_, hsum'⟩
  intro t
  fin_cases t
  · by_contra hg0
    have hg0' : g 0 = 0 := hg0
    rw [hg0', zero_smul, zero_add] at hsum'
    have hp := (LinearIndependent.pair_iff.mp (pair_linearIndependent hG hjk)) (g 1) (g 2) hsum'
    apply ht0
    fin_cases t0 <;> simp [hg0', hp.1, hp.2]
  · by_contra hg1
    have hg1' : g 1 = 0 := hg1
    rw [hg1', zero_smul, add_zero] at hsum'
    have hpair : g 0 • X i + g 2 • X k = 0 := hsum'
    have hp := (LinearIndependent.pair_iff.mp (pair_linearIndependent hG hik)) (g 0) (g 2) hpair
    apply ht0
    fin_cases t0 <;> simp [hg1', hp.1, hp.2]
  · by_contra hg2
    have hg2' : g 2 = 0 := hg2
    rw [hg2', zero_smul, add_zero] at hsum'
    have hp := (LinearIndependent.pair_iff.mp (pair_linearIndependent hG hij)) (g 0) (g 1) hsum'
    apply ht0
    fin_cases t0 <;> simp [hg2', hp.1, hp.2]

lemma span_pair_finrank_le_two (v w : E) :
    Module.finrank ℝ (Submodule.span ℝ ({v, w} : Set E)) ≤ 2 := by
  have h := finrank_span_le_card (R := ℝ) ({v, w} : Set E)
  have hcard : ({v, w} : Set E).toFinset.card ≤ 2 := by
    by_cases hvw : v = w
    · subst hvw; simp
    · simp [hvw]
  exact h.trans hcard

lemma no_four_in_span_pair {X : Points 7} (hG : GoodConfig X)
    {i j k l : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hk : X k ∈ Submodule.span ℝ ({X i, X j} : Set E))
    (hl : X l ∈ Submodule.span ℝ ({X i, X j} : Set E)) : False := by
  let f : Fin 4 → Fin 7 := ![i, j, k, l]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    all_goals first | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)
  have htop := hG.four_fullrank f hf
  let P : Submodule ℝ E := Submodule.span ℝ ({X i, X j} : Set E)
  have hrange_le : Set.range (X ∘ f) ⊆ (P : Set E) := by
    intro x hx
    rcases hx with ⟨t, rfl⟩
    fin_cases t
    · exact Submodule.subset_span (by simp [f, P])
    · exact Submodule.subset_span (by simp [f, P])
    · simpa [f, P] using hk
    · simpa [f, P] using hl
  have hle : Submodule.span ℝ (Set.range (X ∘ f)) ≤ P := Submodule.span_le.mpr hrange_le
  rw [htop] at hle
  have hPtop : P = ⊤ := top_unique hle
  have hfin : Module.finrank ℝ P ≤ 2 := span_pair_finrank_le_two (X i) (X j)
  rw [hPtop, finrank_top, finrank_euclideanSpace_fin] at hfin
  norm_num at hfin

lemma fullRank_of_goodConfig {X : Points 7} (hG : GoodConfig X) : FullRank X := by
  let f : Fin 4 → Fin 7 := fun k => ⟨k.val, by omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    simpa [f] using congrArg Fin.val hab
  have h := hG.four_fullrank f hf
  unfold FullRank at h ⊢
  have hrange : Set.range (X ∘ f) ⊆ Set.range X := by
    rintro x ⟨t, rfl⟩
    exact ⟨f t, rfl⟩
  have hle : Submodule.span ℝ (Set.range (X ∘ f)) ≤ Submodule.span ℝ (Set.range X) :=
    Submodule.span_mono hrange
  rw [h] at hle
  exact top_unique hle

end Sphere.Proofs.M861
