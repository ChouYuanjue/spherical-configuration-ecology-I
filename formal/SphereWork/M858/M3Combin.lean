import SphereWork.M858.M3SharedFinal

/-! Combinatorial cut decomposition of the repeated-edge graph from the negation of
    `noCutVertex`. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

lemma chord_eq_chordOf {e : ChordIndex 7} {a b : Fin 7} (hne : a ≠ b)
    (h : (e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.1 = b ∧ e.val.2 = a)) :
    e = chordOf hne := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hlt : a < b := by rw [← h1, ← h2]; exact e.property
    apply Subtype.ext; apply Prod.ext
    · rw [h1]; simp [chordOf, hlt]
    · rw [h2]; simp [chordOf, hlt]
  · have hlt : b < a := by rw [← h1, ← h2]; exact e.property
    have hnot : ¬ a < b := by omega
    apply Subtype.ext; apply Prod.ext
    · rw [h1]; simp [chordOf, hnot]
    · rw [h2]; simp [chordOf, hnot]

lemma cut_partition_cases {R : Set (ChordIndex 7)} {i : Fin 7} {A : Set (Fin 7)}
    (hiA : i ∉ A) (hAne : A.Nonempty) (hj : ∃ j, j ≠ i ∧ j ∉ A)
    (hno : ¬ ∃ e : ChordIndex 7, e ∈ R ∧ e.val.1 ≠ i ∧ e.val.2 ≠ i ∧
      ((e.val.1 ∈ A ∧ e.val.2 ∉ A) ∨ (e.val.2 ∈ A ∧ e.val.1 ∉ A))) :
    (∃ (U V : Finset (Fin 7)),
      i ∈ U ∧ i ∈ V ∧
      (∀ q, q ∈ U ∨ q ∈ V) ∧
      (∀ a b, a ∈ U → a ∈ V → b ∈ U → b ∈ V → a = b) ∧
      (U.erase i).Nonempty ∧ (V.erase i).Nonempty ∧
      (∀ e ∈ R, e ∈ edgesIn U ∨ e ∈ edgesIn V) ∧
      (∃ k ∈ U.erase i, ∃ hik : i ≠ k, ∃ e ∈ R, e = chordOf hik) ∧
      (∃ k ∈ V.erase i, ∃ hik : i ≠ k, ∃ e ∈ R, e = chordOf hik))
    ∨
    (∃ (U V : Finset (Fin 7)),
      (∀ q, q ∈ U ∨ q ∈ V) ∧
      (∀ a, a ∈ U → a ∈ V → False) ∧
      U.Nonempty ∧ V.Nonempty ∧
      (∀ e ∈ R, e ∈ edgesIn U ∨ e ∈ edgesIn V)) := by
  classical
  let Af : Finset (Fin 7) := Finset.univ.filter (fun x => x ∈ A)
  let Cf : Finset (Fin 7) := Finset.univ.filter (fun x => x ≠ i ∧ x ∉ A)
  have hAf_mem : ∀ x, x ∈ Af ↔ x ∈ A := by intro x; simp [Af]
  have hCf_mem : ∀ x, x ∈ Cf ↔ x ≠ i ∧ x ∉ A := by intro x; simp [Cf]
  have hiAf : i ∉ Af := fun h => hiA ((hAf_mem i).mp h)
  have hiCf : i ∉ Cf := fun h => ((hCf_mem i).mp h).1 rfl
  have hAf_ne : Af.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    exact ⟨a, (hAf_mem a).mpr ha⟩
  have hCf_ne : Cf.Nonempty := by
    obtain ⟨j, hji, hjA⟩ := hj
    exact ⟨j, (hCf_mem j).mpr ⟨hji, hjA⟩⟩
  have hAfCf : ∀ x, x ∈ Af → x ∈ Cf → False := by
    intro x hx hy
    exact ((hCf_mem x).mp hy).2 ((hAf_mem x).mp hx)
  have hcover_ac : ∀ q : Fin 7, q = i ∨ q ∈ Af ∨ q ∈ Cf := by
    intro q
    by_cases hqi : q = i
    · exact Or.inl hqi
    · by_cases hqA : q ∈ A
      · exact Or.inr (Or.inl ((hAf_mem q).mpr hqA))
      · exact Or.inr (Or.inr ((hCf_mem q).mpr ⟨hqi, hqA⟩))
  have hno_cross : ∀ e : ChordIndex 7, e ∈ R →
      ¬ ((e.val.1 ∈ Af ∧ e.val.2 ∈ Cf) ∨ (e.val.1 ∈ Cf ∧ e.val.2 ∈ Af)) := by
    intro e he hcross
    apply hno
    refine ⟨e, he, ?_, ?_, ?_⟩
    · rcases hcross with ⟨h1, _⟩ | ⟨h1, _⟩
      · intro h; have := (hAf_mem e.val.1).mp h1; rw [h] at this; exact hiA this
      · have h2 := (hCf_mem e.val.1).mp h1
        exact h2.1
    · rcases hcross with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact ((hCf_mem e.val.2).mp h2).1
      · intro h; have := (hAf_mem e.val.2).mp h2; rw [h] at this; exact hiA this
    · rcases hcross with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · left
        exact ⟨(hAf_mem _).mp h1, ((hCf_mem _).mp h2).2⟩
      · right
        exact ⟨(hAf_mem _).mp h2, ((hCf_mem _).mp h1).2⟩
  let P : Prop := ∃ k ∈ Af, ∃ e : ChordIndex 7, e ∈ R ∧
    ((e.val.1 = i ∧ e.val.2 = k) ∨ (e.val.1 = k ∧ e.val.2 = i))
  let Q : Prop := ∃ k ∈ Cf, ∃ e : ChordIndex 7, e ∈ R ∧
    ((e.val.1 = i ∧ e.val.2 = k) ∨ (e.val.1 = k ∧ e.val.2 = i))
  have hUF : ∀ x, x ∈ insert i Af ↔ x = i ∨ x ∈ Af := by
    intro x; simp
  have hVF : ∀ x, x ∈ insert i Cf ↔ x = i ∨ x ∈ Cf := by
    intro x; simp
  by_cases hPQ : P ∧ Q
  · rcases hPQ with ⟨⟨k1, hk1Af, e1, he1R, he1⟩, ⟨k2, hk2Cf, e2, he2R, he2⟩⟩
    let U : Finset (Fin 7) := insert i Af
    let V : Finset (Fin 7) := insert i Cf
    refine Or.inl ⟨U, V, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [U]
    · simp [V]
    · intro q
      rcases hcover_ac q with rfl | hq | hq
      · exact Or.inl (by simp [U])
      · exact Or.inl (by simp [U, hq])
      · exact Or.inr (by simp [V, hq])
    · intro a b haU haV hbU hbV
      by_cases hai : a = i
      · rw [hai]
        by_cases hbi : b = i
        · exact hbi.symm
        · exfalso
          have hbAf : b ∈ Af := by
            rcases (hUF b).mp hbU with h | h
            · exact absurd h hbi
            · exact h
          have hbCf : b ∈ Cf := by
            rcases (hVF b).mp hbV with h | h
            · exact absurd h hbi
            · exact h
          exact hAfCf b hbAf hbCf
      · have haAf : a ∈ Af := by
          rcases (hUF a).mp haU with h | h
          · exact absurd h hai
          · exact h
        have haCf : a ∈ Cf := by
          rcases (hVF a).mp haV with h | h
          · exact absurd h hai
          · exact h
        exact (hAfCf a haAf haCf).elim
    · exact ⟨k1, Finset.mem_erase.mpr ⟨by
          intro h; exact hiAf (by rwa [h] at hk1Af), by simp [U, hk1Af]⟩⟩
    · exact ⟨k2, Finset.mem_erase.mpr ⟨by
          intro h; exact hiCf (by rwa [h] at hk2Cf), by simp [V, hk2Cf]⟩⟩
    · intro e he
      change (e.val.1 ∈ U ∧ e.val.2 ∈ U) ∨ (e.val.1 ∈ V ∧ e.val.2 ∈ V)
      by_cases h1i : e.val.1 = i
      · by_cases h2i : e.val.2 = i
        · exact absurd (h1i.trans h2i.symm) e.property.ne
        · rcases hcover_ac e.val.2 with h | h | h
          · exact absurd h h2i
          · exact Or.inl ⟨by simp [U, h1i], by simp [U, h]⟩
          · exact Or.inr ⟨by simp [V, h1i], by simp [V, h]⟩
      · by_cases h2i : e.val.2 = i
        · rcases hcover_ac e.val.1 with h | h | h
          · exact absurd h h1i
          · exact Or.inl ⟨by simp [U, h], by simp [U, h2i]⟩
          · exact Or.inr ⟨by simp [V, h], by simp [V, h2i]⟩
        · rcases hcover_ac e.val.1 with h | h1Af | h1Cf
          · exact absurd h h1i
          · rcases hcover_ac e.val.2 with h | h2Af | h2Cf
            · exact absurd h h2i
            · exact Or.inl ⟨by simp [U, h1Af], by simp [U, h2Af]⟩
            · exfalso
              exact hno_cross e he (Or.inl ⟨h1Af, h2Cf⟩)
          · rcases hcover_ac e.val.2 with h | h2Af | h2Cf
            · exact absurd h h2i
            · exfalso; exact hno_cross e he (Or.inr ⟨h1Cf, h2Af⟩)
            · exact Or.inr ⟨by simp [V, h1Cf], by simp [V, h2Cf]⟩
    · refine ⟨k1, Finset.mem_erase.mpr ⟨by
          intro h; exact hiAf (by rwa [h] at hk1Af), by simp [U, hk1Af]⟩, ?_, e1, he1R, ?_⟩
      · intro hki; exact hiAf (by rwa [← hki] at hk1Af)
      · exact chord_eq_chordOf (show i ≠ k1 from fun h => hiAf (by rwa [← h] at hk1Af)) he1
    · refine ⟨k2, Finset.mem_erase.mpr ⟨by
          intro h; exact hiCf (by rwa [h] at hk2Cf), by simp [V, hk2Cf]⟩, ?_, e2, he2R, ?_⟩
      · intro hki; exact hiCf (by rwa [← hki] at hk2Cf)
      · exact chord_eq_chordOf (show i ≠ k2 from fun h => hiCf (by rwa [← h] at hk2Cf)) he2
  · -- disjoint case
    have hnotPQ : ¬ Q ∨ ¬ P := by
      by_cases hQ : Q
      · right; intro hP; exact hPQ ⟨hP, hQ⟩
      · left; exact hQ
    rcases hnotPQ with hQ | hP
    · -- no R-edge from i to Cf; take U=insert i Af, V=Cf
      let U : Finset (Fin 7) := insert i Af
      refine Or.inr ⟨U, Cf, ?_, ?_, ?_, ?_, ?_⟩
      · intro q
        rcases hcover_ac q with rfl | hq | hq
        · exact Or.inl (by simp [U])
        · exact Or.inl (by simp [U, hq])
        · exact Or.inr hq
      · intro a haU haCf
        rcases (hUF a).mp haU with rfl | haAf
        · exact hiCf haCf
        · exact hAfCf a haAf haCf
      · exact ⟨i, by simp [U]⟩
      · exact hCf_ne
      · intro e he
        change (e.val.1 ∈ U ∧ e.val.2 ∈ U) ∨ (e.val.1 ∈ Cf ∧ e.val.2 ∈ Cf)
        by_cases h1i : e.val.1 = i
        · by_cases h2i : e.val.2 = i
          · exact absurd (h1i.trans h2i.symm) e.property.ne
          · rcases hcover_ac e.val.2 with h | h | h
            · exact absurd h h2i
            · exact Or.inl ⟨by simp [U, h1i], by simp [U, h]⟩
            · -- contradicts ¬Q
              exfalso
              apply hQ
              refine ⟨e.val.2, h, e, he, Or.inl ?_⟩
              exact ⟨h1i, rfl⟩
        · by_cases h2i : e.val.2 = i
          · rcases hcover_ac e.val.1 with h | h | h
            · exact absurd h h1i
            · exact Or.inl ⟨by simp [U, h], by simp [U, h2i]⟩
            · exfalso
              apply hQ
              refine ⟨e.val.1, h, e, he, Or.inr ?_⟩
              exact ⟨rfl, h2i⟩
          · rcases hcover_ac e.val.1 with h | h1Af | h1Cf
            · exact absurd h h1i
            · rcases hcover_ac e.val.2 with h | h2Af | h2Cf
              · exact absurd h h2i
              · exact Or.inl ⟨by simp [U, h1Af], by simp [U, h2Af]⟩
              · exfalso; exact hno_cross e he (Or.inl ⟨h1Af, h2Cf⟩)
            · rcases hcover_ac e.val.2 with h | h2Af | h2Cf
              · exact absurd h h2i
              · exfalso; exact hno_cross e he (Or.inr ⟨h1Cf, h2Af⟩)
              · exact Or.inr ⟨h1Cf, h2Cf⟩
    · -- no R-edge from i to Af; take U=Af, V=insert i Cf
      let V : Finset (Fin 7) := insert i Cf
      refine Or.inr ⟨Af, V, ?_, ?_, ?_, ?_, ?_⟩
      · intro q
        rcases hcover_ac q with rfl | hq | hq
        · exact Or.inr (by simp [V])
        · exact Or.inl hq
        · exact Or.inr (by simp [V, hq])
      · intro a haAf haV
        rcases (hVF a).mp haV with rfl | haCf
        · exact hiAf haAf
        · exact hAfCf a haAf haCf
      · exact hAf_ne
      · exact ⟨i, by simp [V]⟩
      · intro e he
        change (e.val.1 ∈ Af ∧ e.val.2 ∈ Af) ∨ (e.val.1 ∈ V ∧ e.val.2 ∈ V)
        by_cases h1i : e.val.1 = i
        · by_cases h2i : e.val.2 = i
          · exact absurd (h1i.trans h2i.symm) e.property.ne
          · rcases hcover_ac e.val.2 with h | h | h
            · exact absurd h h2i
            · exfalso
              apply hP
              refine ⟨e.val.2, h, e, he, Or.inl ?_⟩
              exact ⟨h1i, rfl⟩
            · exact Or.inr ⟨by simp [V, h1i], by simp [V, h]⟩
        · by_cases h2i : e.val.2 = i
          · rcases hcover_ac e.val.1 with h | h | h
            · exact absurd h h1i
            · exfalso
              apply hP
              refine ⟨e.val.1, h, e, he, Or.inr ?_⟩
              exact ⟨rfl, h2i⟩
            · exact Or.inr ⟨by simp [V, h], by simp [V, h2i]⟩
          · rcases hcover_ac e.val.1 with h | h1Af | h1Cf
            · exact absurd h h1i
            · rcases hcover_ac e.val.2 with h | h2Af | h2Cf
              · exact absurd h h2i
              · exact Or.inl ⟨h1Af, h2Af⟩
              · exfalso; exact hno_cross e he (Or.inl ⟨h1Af, h2Cf⟩)
            · rcases hcover_ac e.val.2 with h | h2Af | h2Cf
              · exact absurd h h2i
              · exfalso; exact hno_cross e he (Or.inr ⟨h1Cf, h2Af⟩)
              · exact Or.inr ⟨by simp [V, h1Cf], by simp [V, h2Cf]⟩

end Sphere.Proofs.M858Work
