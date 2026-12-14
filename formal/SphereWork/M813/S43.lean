import SphereWork.M813.S43_0
import SphereWork.M813.S43_1
import SphereWork.M813.S43_2
import SphereWork.M813.S43_3
import SphereWork.M813.S43_4
import SphereWork.M813.S43_5
import SphereWork.M813.S43_6
import SphereWork.M813.S43_7

namespace Sphere.Work.M813

private lemma comb_S43_0 {v : ℝ} (hv : (140955104 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (142123952 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (141539528 : ℝ) with hle | hgt
  · exact sound_S43_0 ⟨hv.1, hle⟩
  · exact sound_S43_1 ⟨hgt.le, hv.2⟩

private lemma comb_S43_1 {v : ℝ} (hv : (142123952 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (143292800 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (142708376 : ℝ) with hle | hgt
  · exact sound_S43_2 ⟨hv.1, hle⟩
  · exact sound_S43_3 ⟨hgt.le, hv.2⟩

private lemma comb_S43_2 {v : ℝ} (hv : (140955104 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (143292800 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (142123952 : ℝ) with hle | hgt
  · exact comb_S43_0 ⟨hv.1, hle⟩
  · exact comb_S43_1 ⟨hgt.le, hv.2⟩

private lemma comb_S43_3 {v : ℝ} (hv : (143292800 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (144461648 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (143877224 : ℝ) with hle | hgt
  · exact sound_S43_4 ⟨hv.1, hle⟩
  · exact sound_S43_5 ⟨hgt.le, hv.2⟩

private lemma comb_S43_4 {v : ℝ} (hv : (144461648 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (145630497 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (145046072 : ℝ) with hle | hgt
  · exact sound_S43_6 ⟨hv.1, hle⟩
  · exact sound_S43_7 ⟨hgt.le, hv.2⟩

private lemma comb_S43_5 {v : ℝ} (hv : (143292800 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (145630497 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (144461648 : ℝ) with hle | hgt
  · exact comb_S43_3 ⟨hv.1, hle⟩
  · exact comb_S43_4 ⟨hgt.le, hv.2⟩

private lemma comb_S43_6 {v : ℝ} (hv : (140955104 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (145630497 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (143292800 : ℝ) with hle | hgt
  · exact comb_S43_2 ⟨hv.1, hle⟩
  · exact comb_S43_5 ⟨hgt.le, hv.2⟩

theorem sound_S43 {v : ℝ} (hv : (140955104 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (145630497 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  comb_S43_6 hv

end Sphere.Work.M813
