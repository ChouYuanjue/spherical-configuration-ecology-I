import SphereWork.M813.S39_0
import SphereWork.M813.S39_1
import SphereWork.M813.S39_2
import SphereWork.M813.S39_3
import SphereWork.M813.S39_4
import SphereWork.M813.S39_5
import SphereWork.M813.S39_6
import SphereWork.M813.S39_7

namespace Sphere.Work.M813

private lemma comb_S39_0 {v : ℝ} (hv : (122253532 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (123422380 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (122837956 : ℝ) with hle | hgt
  · exact sound_S39_0 ⟨hv.1, hle⟩
  · exact sound_S39_1 ⟨hgt.le, hv.2⟩

private lemma comb_S39_1 {v : ℝ} (hv : (123422380 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (124591228 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (124006804 : ℝ) with hle | hgt
  · exact sound_S39_2 ⟨hv.1, hle⟩
  · exact sound_S39_3 ⟨hgt.le, hv.2⟩

private lemma comb_S39_2 {v : ℝ} (hv : (122253532 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (124591228 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (123422380 : ℝ) with hle | hgt
  · exact comb_S39_0 ⟨hv.1, hle⟩
  · exact comb_S39_1 ⟨hgt.le, hv.2⟩

private lemma comb_S39_3 {v : ℝ} (hv : (124591228 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (125760076 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (125175652 : ℝ) with hle | hgt
  · exact sound_S39_4 ⟨hv.1, hle⟩
  · exact sound_S39_5 ⟨hgt.le, hv.2⟩

private lemma comb_S39_4 {v : ℝ} (hv : (125760076 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (126928925 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (126344500 : ℝ) with hle | hgt
  · exact sound_S39_6 ⟨hv.1, hle⟩
  · exact sound_S39_7 ⟨hgt.le, hv.2⟩

private lemma comb_S39_5 {v : ℝ} (hv : (124591228 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (126928925 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (125760076 : ℝ) with hle | hgt
  · exact comb_S39_3 ⟨hv.1, hle⟩
  · exact comb_S39_4 ⟨hgt.le, hv.2⟩

private lemma comb_S39_6 {v : ℝ} (hv : (122253532 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (126928925 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (124591228 : ℝ) with hle | hgt
  · exact comb_S39_2 ⟨hv.1, hle⟩
  · exact comb_S39_5 ⟨hgt.le, hv.2⟩

theorem sound_S39 {v : ℝ} (hv : (122253532 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (126928925 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  comb_S39_6 hv

end Sphere.Work.M813
