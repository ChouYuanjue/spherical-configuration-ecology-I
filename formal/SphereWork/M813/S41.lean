import SphereWork.M813.S41_0
import SphereWork.M813.S41_1
import SphereWork.M813.S41_2
import SphereWork.M813.S41_3
import SphereWork.M813.S41_4
import SphereWork.M813.S41_5
import SphereWork.M813.S41_6
import SphereWork.M813.S41_7

namespace Sphere.Work.M813

private lemma comb_S41_0 {v : ℝ} (hv : (131604318 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (132773166 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (132188742 : ℝ) with hle | hgt
  · exact sound_S41_0 ⟨hv.1, hle⟩
  · exact sound_S41_1 ⟨hgt.le, hv.2⟩

private lemma comb_S41_1 {v : ℝ} (hv : (132773166 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (133942014 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (133357590 : ℝ) with hle | hgt
  · exact sound_S41_2 ⟨hv.1, hle⟩
  · exact sound_S41_3 ⟨hgt.le, hv.2⟩

private lemma comb_S41_2 {v : ℝ} (hv : (131604318 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (133942014 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (132773166 : ℝ) with hle | hgt
  · exact comb_S41_0 ⟨hv.1, hle⟩
  · exact comb_S41_1 ⟨hgt.le, hv.2⟩

private lemma comb_S41_3 {v : ℝ} (hv : (133942014 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (135110862 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (134526438 : ℝ) with hle | hgt
  · exact sound_S41_4 ⟨hv.1, hle⟩
  · exact sound_S41_5 ⟨hgt.le, hv.2⟩

private lemma comb_S41_4 {v : ℝ} (hv : (135110862 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (136279711 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (135695286 : ℝ) with hle | hgt
  · exact sound_S41_6 ⟨hv.1, hle⟩
  · exact sound_S41_7 ⟨hgt.le, hv.2⟩

private lemma comb_S41_5 {v : ℝ} (hv : (133942014 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (136279711 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (135110862 : ℝ) with hle | hgt
  · exact comb_S41_3 ⟨hv.1, hle⟩
  · exact comb_S41_4 ⟨hgt.le, hv.2⟩

private lemma comb_S41_6 {v : ℝ} (hv : (131604318 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (136279711 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (133942014 : ℝ) with hle | hgt
  · exact comb_S41_2 ⟨hv.1, hle⟩
  · exact comb_S41_5 ⟨hgt.le, hv.2⟩

theorem sound_S41 {v : ℝ} (hv : (131604318 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (136279711 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  comb_S41_6 hv

end Sphere.Work.M813
