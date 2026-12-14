import SphereWork.M813.S40_0
import SphereWork.M813.S40_1
import SphereWork.M813.S40_2
import SphereWork.M813.S40_3
import SphereWork.M813.S40_4
import SphereWork.M813.S40_5
import SphereWork.M813.S40_6
import SphereWork.M813.S40_7

namespace Sphere.Work.M813

private lemma comb_S40_0 {v : ℝ} (hv : (126928925 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (128097773 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (127513349 : ℝ) with hle | hgt
  · exact sound_S40_0 ⟨hv.1, hle⟩
  · exact sound_S40_1 ⟨hgt.le, hv.2⟩

private lemma comb_S40_1 {v : ℝ} (hv : (128097773 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (129266621 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (128682197 : ℝ) with hle | hgt
  · exact sound_S40_2 ⟨hv.1, hle⟩
  · exact sound_S40_3 ⟨hgt.le, hv.2⟩

private lemma comb_S40_2 {v : ℝ} (hv : (126928925 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (129266621 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (128097773 : ℝ) with hle | hgt
  · exact comb_S40_0 ⟨hv.1, hle⟩
  · exact comb_S40_1 ⟨hgt.le, hv.2⟩

private lemma comb_S40_3 {v : ℝ} (hv : (129266621 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (130435469 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (129851045 : ℝ) with hle | hgt
  · exact sound_S40_4 ⟨hv.1, hle⟩
  · exact sound_S40_5 ⟨hgt.le, hv.2⟩

private lemma comb_S40_4 {v : ℝ} (hv : (130435469 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (131604318 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (131019893 : ℝ) with hle | hgt
  · exact sound_S40_6 ⟨hv.1, hle⟩
  · exact sound_S40_7 ⟨hgt.le, hv.2⟩

private lemma comb_S40_5 {v : ℝ} (hv : (129266621 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (131604318 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (130435469 : ℝ) with hle | hgt
  · exact comb_S40_3 ⟨hv.1, hle⟩
  · exact comb_S40_4 ⟨hgt.le, hv.2⟩

private lemma comb_S40_6 {v : ℝ} (hv : (126928925 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (131604318 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (129266621 : ℝ) with hle | hgt
  · exact comb_S40_2 ⟨hv.1, hle⟩
  · exact comb_S40_5 ⟨hgt.le, hv.2⟩

theorem sound_S40 {v : ℝ} (hv : (126928925 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (131604318 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  comb_S40_6 hv

end Sphere.Work.M813
