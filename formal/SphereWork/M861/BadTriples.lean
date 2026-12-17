import SphereWork.M861.Preserve
import SphereWork.M861.Recovery
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks
open SphereWork.M861

namespace SphereWork.M861

/-- A three-point set on a common great circle (linearly dependent triple). -/
def badTriple (X : Points 7) (T : Finset (Fin 7)) : Prop :=
  ∃ i j k : Fin 7, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    T = {i, j, k} ∧ ¬ LinearIndependent ℝ ![X i, X j, X k]

noncomputable def badFinset (X : Points 7) : Finset (Finset (Fin 7)) := by
  classical
  exact Finset.univ.filter (fun T => badTriple X T)

lemma mem_badFinset {X : Points 7} {T : Finset (Fin 7)} :
    T ∈ badFinset X ↔ badTriple X T := by
  classical
  simp [badFinset]

lemma badTriple_card {X : Points 7} {T : Finset (Fin 7)} (hT : badTriple X T) :
    T.card = 3 := by
  rcases hT with ⟨i, j, k, hij, hik, hjk, rfl, hdep⟩
  exact card_triple_eq_three i j k hij hik hjk

lemma badTriple_of_dependent {X : Points 7} {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdep : ¬ LinearIndependent ℝ ![X i, X j, X k]) :
    badTriple X ({i, j, k} : Finset (Fin 7)) :=
  ⟨i, j, k, hij, hik, hjk, rfl, hdep⟩

/-- A dependent triple remains dependent under any permutation of its three points. -/
lemma badTriple_sub_triple_dependent {X : Points 7}
    {T : Finset (Fin 7)} (hT : badTriple X T)
    {u v w : Fin 7} (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ¬ LinearIndependent ℝ ![X u, X v, X w] := by
  classical
  rcases hT with ⟨i, j, k, hij, hik, hjk, rfl, hdep⟩
  have hsets : ({u, v, w} : Finset (Fin 7)) = ({i, j, k} : Finset (Fin 7)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu; exact hu
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv; exact hv
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw; exact hw
    · rw [card_triple_eq_three u v w huv huw hvw,
        card_triple_eq_three i j k hij hik hjk]
  have hrange : Set.range ![X u, X v, X w] = Set.range ![X i, X j, X k] := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      fin_cases t
      · have hmem : u ∈ ({i, j, k} : Finset (Fin 7)) := by
          rw [← hsets]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · have hmem : v ∈ ({i, j, k} : Finset (Fin 7)) := by
          rw [← hsets]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · have hmem : w ∈ ({i, j, k} : Finset (Fin 7)) := by
          rw [← hsets]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    · rintro ⟨t, rfl⟩
      fin_cases t
      · have hmem : i ∈ ({u, v, w} : Finset (Fin 7)) := by
          rw [hsets]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · have hmem : j ∈ ({u, v, w} : Finset (Fin 7)) := by
          rw [hsets]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · have hmem : k ∈ ({u, v, w} : Finset (Fin 7)) := by
          rw [hsets]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
  intro hli
  have hcardu : (3 : ℕ) = Set.finrank ℝ (Set.range ![X u, X v, X w]) := by
    simpa using (linearIndependent_iff_card_eq_finrank_span.mp hli)
  rw [hrange] at hcardu
  have hdep' : ¬ ((3 : ℕ) = Set.finrank ℝ (Set.range ![X i, X j, X k])) := by
    intro h
    exact hdep ((linearIndependent_iff_card_eq_finrank_span).mpr (by simpa using h))
  exact hdep' hcardu

/-- The third point of a dependent triple lies in the span of any two of its points. -/
lemma third_mem_span_of_badTriple {X : Points 7}
    (hG : Sphere.Proofs.M861.GoodConfig X) {T : Finset (Fin 7)}
    (hT : badTriple X T) {u v w : Fin 7}
    (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    X w ∈ Submodule.span ℝ ({X u, X v} : Set E) := by
  classical
  have hconf := configuration_of_good hG
  have hinner := innerLower_of_good hG
  have hpair_li : LinearIndependent ℝ ![X u, X v] :=
    pair_linearIndependent hconf hinner huv
  have hrange2 : Set.range ![X u, X v] = ({X u, X v} : Set E) := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      fin_cases t
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hpair_fin : Module.finrank ℝ (Submodule.span ℝ ({X u, X v} : Set E)) = 2 := by
    have h := finrank_span_eq_card hpair_li
    rw [hrange2] at h
    simpa using h
  have hrange3 : Set.range ![X u, X v, X w] = ({X u, X v, X w} : Set E) := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      fin_cases t
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · intro hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have htri_not_li := badTriple_sub_triple_dependent hT hu hv hw huv huw hvw
  have htri_fin_le : Module.finrank ℝ
      (Submodule.span ℝ (Set.range ![X u, X v, X w])) ≤ 2 := by
    have hle3 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![X u, X v, X w])) ≤ 3 := by
      have hcard := finrank_span_le_card (R := ℝ) (s := Set.range ![X u, X v, X w])
      rw [Set.toFinset_range] at hcard
      have himg := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
        (f := ![X u, X v, X w])
      have hc : (Finset.image (fun i : Fin 3 => ![X u, X v, X w] i) Finset.univ).card ≤ 3 := by
        simpa using himg
      exact le_trans hcard hc
    have hne3 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![X u, X v, X w])) ≠ 3 := by
      intro h3
      apply htri_not_li
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      change (3 : ℕ) = Module.finrank ℝ (Submodule.span ℝ (Set.range ![X u, X v, X w]))
      exact h3.symm
    omega
  have hpair_sub : Submodule.span ℝ ({X u, X v} : Set E) ≤
      Submodule.span ℝ (Set.range ![X u, X v, X w]) := by
    rw [Submodule.span_le]
    intro y hy
    apply Submodule.subset_span
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have htri_fin_le' : Module.finrank ℝ
      (Submodule.span ℝ ({X u, X v, X w} : Set E)) ≤ 2 := by
    rw [hrange3] at htri_fin_le
    exact htri_fin_le
  have hpair_sub' : Submodule.span ℝ ({X u, X v} : Set E) ≤
      Submodule.span ℝ ({X u, X v, X w} : Set E) := by
    rw [← hrange3]
    exact hpair_sub
  have hmono : Module.finrank ℝ (Submodule.span ℝ ({X u, X v} : Set E)) ≤
      Module.finrank ℝ (Submodule.span ℝ ({X u, X v, X w} : Set E)) :=
    Submodule.finrank_mono hpair_sub'
  have hEq : Submodule.span ℝ ({X u, X v} : Set E) =
      Submodule.span ℝ ({X u, X v, X w} : Set E) := by
    apply Submodule.eq_of_le_of_finrank_eq hpair_sub'
    rw [hpair_fin]
    omega
  have hmem : X w ∈ Submodule.span ℝ ({X u, X v, X w} : Set E) := by
    apply Submodule.subset_span
    simp
  rw [← hEq] at hmem
  exact hmem

end SphereWork.M861
