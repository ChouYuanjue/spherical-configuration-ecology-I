import SphereWork.M813.S44_0
import SphereWork.M813.S44_1
import SphereWork.M813.S44_2
import SphereWork.M813.S44_3
import SphereWork.M813.S44_4
import SphereWork.M813.S44_5
import SphereWork.M813.S44_6
import SphereWork.M813.S44_7

namespace Sphere.Work.M813

private lemma comb_S44_0 {v : ℝ} (hv : (145630497 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (146799345 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (146214921 : ℝ) with hle | hgt
  · exact sound_S44_0 ⟨hv.1, hle⟩
  · exact sound_S44_1 ⟨hgt.le, hv.2⟩

private lemma comb_S44_1 {v : ℝ} (hv : (146799345 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (147968193 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (147383769 : ℝ) with hle | hgt
  · exact sound_S44_2 ⟨hv.1, hle⟩
  · exact sound_S44_3 ⟨hgt.le, hv.2⟩

private lemma comb_S44_2 {v : ℝ} (hv : (145630497 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (147968193 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (146799345 : ℝ) with hle | hgt
  · exact comb_S44_0 ⟨hv.1, hle⟩
  · exact comb_S44_1 ⟨hgt.le, hv.2⟩

private lemma comb_S44_3 {v : ℝ} (hv : (147968193 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (149137041 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (148552617 : ℝ) with hle | hgt
  · exact sound_S44_4 ⟨hv.1, hle⟩
  · exact sound_S44_5 ⟨hgt.le, hv.2⟩

private lemma comb_S44_4 {v : ℝ} (hv : (149137041 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (150305890 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (149721465 : ℝ) with hle | hgt
  · exact sound_S44_6 ⟨hv.1, hle⟩
  · exact sound_S44_7 ⟨hgt.le, hv.2⟩

private lemma comb_S44_5 {v : ℝ} (hv : (147968193 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (150305890 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (149137041 : ℝ) with hle | hgt
  · exact comb_S44_3 ⟨hv.1, hle⟩
  · exact comb_S44_4 ⟨hgt.le, hv.2⟩

private lemma comb_S44_6 {v : ℝ} (hv : (145630497 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (150305890 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (147968193 : ℝ) with hle | hgt
  · exact comb_S44_2 ⟨hv.1, hle⟩
  · exact comb_S44_5 ⟨hgt.le, hv.2⟩

theorem sound_S44 {v : ℝ} (hv : (145630497 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (150305890 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  comb_S44_6 hv

end Sphere.Work.M813
