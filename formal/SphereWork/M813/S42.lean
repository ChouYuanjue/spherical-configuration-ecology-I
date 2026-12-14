import SphereWork.M813.S42_0
import SphereWork.M813.S42_1
import SphereWork.M813.S42_2
import SphereWork.M813.S42_3
import SphereWork.M813.S42_4
import SphereWork.M813.S42_5
import SphereWork.M813.S42_6
import SphereWork.M813.S42_7

namespace Sphere.Work.M813

private lemma comb_S42_0 {v : ℝ} (hv : (136279711 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (137448559 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (136864135 : ℝ) with hle | hgt
  · exact sound_S42_0 ⟨hv.1, hle⟩
  · exact sound_S42_1 ⟨hgt.le, hv.2⟩

private lemma comb_S42_1 {v : ℝ} (hv : (137448559 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (138617407 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (138032983 : ℝ) with hle | hgt
  · exact sound_S42_2 ⟨hv.1, hle⟩
  · exact sound_S42_3 ⟨hgt.le, hv.2⟩

private lemma comb_S42_2 {v : ℝ} (hv : (136279711 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (138617407 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (137448559 : ℝ) with hle | hgt
  · exact comb_S42_0 ⟨hv.1, hle⟩
  · exact comb_S42_1 ⟨hgt.le, hv.2⟩

private lemma comb_S42_3 {v : ℝ} (hv : (138617407 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (139786255 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (139201831 : ℝ) with hle | hgt
  · exact sound_S42_4 ⟨hv.1, hle⟩
  · exact sound_S42_5 ⟨hgt.le, hv.2⟩

private lemma comb_S42_4 {v : ℝ} (hv : (139786255 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (140955104 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (140370679 : ℝ) with hle | hgt
  · exact sound_S42_6 ⟨hv.1, hle⟩
  · exact sound_S42_7 ⟨hgt.le, hv.2⟩

private lemma comb_S42_5 {v : ℝ} (hv : (138617407 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (140955104 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (139786255 : ℝ) with hle | hgt
  · exact comb_S42_3 ⟨hv.1, hle⟩
  · exact comb_S42_4 ⟨hgt.le, hv.2⟩

private lemma comb_S42_6 {v : ℝ} (hv : (136279711 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (140955104 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (138617407 : ℝ) with hle | hgt
  · exact comb_S42_2 ⟨hv.1, hle⟩
  · exact comb_S42_5 ⟨hgt.le, hv.2⟩

theorem sound_S42 {v : ℝ} (hv : (136279711 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (140955104 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  comb_S42_6 hv

end Sphere.Work.M813
