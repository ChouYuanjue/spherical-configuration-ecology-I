import SphereWork.M813.Core
import SphereWork.M813.S00
import SphereWork.M813.S01
import SphereWork.M813.S02
import SphereWork.M813.S03
import SphereWork.M813.S04
import SphereWork.M813.S05
import SphereWork.M813.S06
import SphereWork.M813.S07
import SphereWork.M813.S08
import SphereWork.M813.S09
import SphereWork.M813.S10
import SphereWork.M813.S11
import SphereWork.M813.S12
import SphereWork.M813.S13
import SphereWork.M813.S14
import SphereWork.M813.S15
import SphereWork.M813.S16
import SphereWork.M813.S17
import SphereWork.M813.S18
import SphereWork.M813.S19
import SphereWork.M813.S20
import SphereWork.M813.S21
import SphereWork.M813.S22
import SphereWork.M813.S23
import SphereWork.M813.S24
import SphereWork.M813.S25
import SphereWork.M813.S26
import SphereWork.M813.S27
import SphereWork.M813.S28
import SphereWork.M813.S29
import SphereWork.M813.S30
import SphereWork.M813.S31
import SphereWork.M813.S32
import SphereWork.M813.S33
import SphereWork.M813.S34
import SphereWork.M813.S35
import SphereWork.M813.S36
import SphereWork.M813.S37
import SphereWork.M813.S38
import SphereWork.M813.S39
import SphereWork.M813.S40
import SphereWork.M813.S41
import SphereWork.M813.S42
import SphereWork.M813.S43
import SphereWork.M813.S44
import SphereWork.M813.S45

namespace Sphere.Work.M813

private lemma node_0 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (5953133 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (5660921 : ℝ) with hle | hgt
  · exact sound_S00 ⟨hv.1, hle⟩
  · exact sound_S01 ⟨hgt.le, hv.2⟩

private lemma node_1 {v : ℝ} (hv : (5953133 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6537557 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (6245345 : ℝ) with hle | hgt
  · exact sound_S02 ⟨hv.1, hle⟩
  · exact sound_S03 ⟨hgt.le, hv.2⟩

private lemma node_2 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6537557 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (5953133 : ℝ) with hle | hgt
  · exact node_0 ⟨hv.1, hle⟩
  · exact node_1 ⟨hgt.le, hv.2⟩

private lemma node_3 {v : ℝ} (hv : (6537557 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7706405 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (7121981 : ℝ) with hle | hgt
  · exact sound_S04 ⟨hv.1, hle⟩
  · exact sound_S05 ⟨hgt.le, hv.2⟩

private lemma node_4 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7706405 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (6537557 : ℝ) with hle | hgt
  · exact node_2 ⟨hv.1, hle⟩
  · exact node_3 ⟨hgt.le, hv.2⟩

private lemma node_5 {v : ℝ} (hv : (7706405 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (8875253 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (8290829 : ℝ) with hle | hgt
  · exact sound_S06 ⟨hv.1, hle⟩
  · exact sound_S07 ⟨hgt.le, hv.2⟩

private lemma node_6 {v : ℝ} (hv : (8875253 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (10044101 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (9459677 : ℝ) with hle | hgt
  · exact sound_S08 ⟨hv.1, hle⟩
  · exact sound_S09 ⟨hgt.le, hv.2⟩

private lemma node_7 {v : ℝ} (hv : (7706405 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (10044101 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (8875253 : ℝ) with hle | hgt
  · exact node_5 ⟨hv.1, hle⟩
  · exact node_6 ⟨hgt.le, hv.2⟩

private lemma node_8 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (10044101 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (7706405 : ℝ) with hle | hgt
  · exact node_4 ⟨hv.1, hle⟩
  · exact node_7 ⟨hgt.le, hv.2⟩

private lemma node_9 {v : ℝ} (hv : (10044101 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (12381797 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (11212949 : ℝ) with hle | hgt
  · exact sound_S10 ⟨hv.1, hle⟩
  · exact sound_S11 ⟨hgt.le, hv.2⟩

private lemma node_10 {v : ℝ} (hv : (12381797 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (14719494 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (13550645 : ℝ) with hle | hgt
  · exact sound_S12 ⟨hv.1, hle⟩
  · exact sound_S13 ⟨hgt.le, hv.2⟩

private lemma node_11 {v : ℝ} (hv : (10044101 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (14719494 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (12381797 : ℝ) with hle | hgt
  · exact node_9 ⟨hv.1, hle⟩
  · exact node_10 ⟨hgt.le, hv.2⟩

private lemma node_12 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (14719494 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (10044101 : ℝ) with hle | hgt
  · exact node_8 ⟨hv.1, hle⟩
  · exact node_11 ⟨hgt.le, hv.2⟩

private lemma node_13 {v : ℝ} (hv : (14719494 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (19394887 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (17057190 : ℝ) with hle | hgt
  · exact sound_S14 ⟨hv.1, hle⟩
  · exact sound_S15 ⟨hgt.le, hv.2⟩

private lemma node_14 {v : ℝ} (hv : (19394887 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (24070280 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (21732583 : ℝ) with hle | hgt
  · exact sound_S16 ⟨hv.1, hle⟩
  · exact sound_S17 ⟨hgt.le, hv.2⟩

private lemma node_15 {v : ℝ} (hv : (14719494 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (24070280 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (19394887 : ℝ) with hle | hgt
  · exact node_13 ⟨hv.1, hle⟩
  · exact node_14 ⟨hgt.le, hv.2⟩

private lemma node_16 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (24070280 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (14719494 : ℝ) with hle | hgt
  · exact node_12 ⟨hv.1, hle⟩
  · exact node_15 ⟨hgt.le, hv.2⟩

private lemma node_17 {v : ℝ} (hv : (24070280 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (33421066 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (28745673 : ℝ) with hle | hgt
  · exact sound_S18 ⟨hv.1, hle⟩
  · exact sound_S19 ⟨hgt.le, hv.2⟩

private lemma node_18 {v : ℝ} (hv : (33421066 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (42771852 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (38096459 : ℝ) with hle | hgt
  · exact sound_S20 ⟨hv.1, hle⟩
  · exact sound_S21 ⟨hgt.le, hv.2⟩

private lemma node_19 {v : ℝ} (hv : (24070280 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (42771852 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (33421066 : ℝ) with hle | hgt
  · exact node_17 ⟨hv.1, hle⟩
  · exact node_18 ⟨hgt.le, hv.2⟩

private lemma node_20 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (42771852 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (24070280 : ℝ) with hle | hgt
  · exact node_16 ⟨hv.1, hle⟩
  · exact node_19 ⟨hgt.le, hv.2⟩

private lemma node_21 {v : ℝ} (hv : (42771852 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (52122638 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (47447245 : ℝ) with hle | hgt
  · exact sound_S22 ⟨hv.1, hle⟩
  · exact sound_S23 ⟨hgt.le, hv.2⟩

private lemma node_22 {v : ℝ} (hv : (52122638 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (61473424 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (56798031 : ℝ) with hle | hgt
  · exact sound_S24 ⟨hv.1, hle⟩
  · exact sound_S25 ⟨hgt.le, hv.2⟩

private lemma node_23 {v : ℝ} (hv : (42771852 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (61473424 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (52122638 : ℝ) with hle | hgt
  · exact node_21 ⟨hv.1, hle⟩
  · exact node_22 ⟨hgt.le, hv.2⟩

private lemma node_24 {v : ℝ} (hv : (61473424 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (70824210 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (66148817 : ℝ) with hle | hgt
  · exact sound_S26 ⟨hv.1, hle⟩
  · exact sound_S27 ⟨hgt.le, hv.2⟩

private lemma node_25 {v : ℝ} (hv : (70824210 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (80174996 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (75499603 : ℝ) with hle | hgt
  · exact sound_S28 ⟨hv.1, hle⟩
  · exact sound_S29 ⟨hgt.le, hv.2⟩

private lemma node_26 {v : ℝ} (hv : (61473424 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (80174996 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (70824210 : ℝ) with hle | hgt
  · exact node_24 ⟨hv.1, hle⟩
  · exact node_25 ⟨hgt.le, hv.2⟩

private lemma node_27 {v : ℝ} (hv : (42771852 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (80174996 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (61473424 : ℝ) with hle | hgt
  · exact node_23 ⟨hv.1, hle⟩
  · exact node_26 ⟨hgt.le, hv.2⟩

private lemma node_28 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (80174996 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (42771852 : ℝ) with hle | hgt
  · exact node_20 ⟨hv.1, hle⟩
  · exact node_27 ⟨hgt.le, hv.2⟩

private lemma node_29 {v : ℝ} (hv : (80174996 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (89525781 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (84850388 : ℝ) with hle | hgt
  · exact sound_S30 ⟨hv.1, hle⟩
  · exact sound_S31 ⟨hgt.le, hv.2⟩

private lemma node_30 {v : ℝ} (hv : (89525781 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (98876567 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (94201174 : ℝ) with hle | hgt
  · exact sound_S32 ⟨hv.1, hle⟩
  · exact sound_S33 ⟨hgt.le, hv.2⟩

private lemma node_31 {v : ℝ} (hv : (80174996 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (98876567 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (89525781 : ℝ) with hle | hgt
  · exact node_29 ⟨hv.1, hle⟩
  · exact node_30 ⟨hgt.le, hv.2⟩

private lemma node_32 {v : ℝ} (hv : (98876567 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (108227353 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (103551960 : ℝ) with hle | hgt
  · exact sound_S34 ⟨hv.1, hle⟩
  · exact sound_S35 ⟨hgt.le, hv.2⟩

private lemma node_33 {v : ℝ} (hv : (108227353 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (117578139 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (112902746 : ℝ) with hle | hgt
  · exact sound_S36 ⟨hv.1, hle⟩
  · exact sound_S37 ⟨hgt.le, hv.2⟩

private lemma node_34 {v : ℝ} (hv : (98876567 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (117578139 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (108227353 : ℝ) with hle | hgt
  · exact node_32 ⟨hv.1, hle⟩
  · exact node_33 ⟨hgt.le, hv.2⟩

private lemma node_35 {v : ℝ} (hv : (80174996 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (117578139 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (98876567 : ℝ) with hle | hgt
  · exact node_31 ⟨hv.1, hle⟩
  · exact node_34 ⟨hgt.le, hv.2⟩

private lemma node_36 {v : ℝ} (hv : (117578139 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (126928925 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (122253532 : ℝ) with hle | hgt
  · exact sound_S38 ⟨hv.1, hle⟩
  · exact sound_S39 ⟨hgt.le, hv.2⟩

private lemma node_37 {v : ℝ} (hv : (126928925 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (136279711 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (131604318 : ℝ) with hle | hgt
  · exact sound_S40 ⟨hv.1, hle⟩
  · exact sound_S41 ⟨hgt.le, hv.2⟩

private lemma node_38 {v : ℝ} (hv : (117578139 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (136279711 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (126928925 : ℝ) with hle | hgt
  · exact node_36 ⟨hv.1, hle⟩
  · exact node_37 ⟨hgt.le, hv.2⟩

private lemma node_39 {v : ℝ} (hv : (136279711 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (145630497 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (140955104 : ℝ) with hle | hgt
  · exact sound_S42 ⟨hv.1, hle⟩
  · exact sound_S43 ⟨hgt.le, hv.2⟩

private lemma node_40 {v : ℝ} (hv : (145630497 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (150305890 : ℝ) with hle | hgt
  · exact sound_S44 ⟨hv.1, hle⟩
  · exact sound_S45 ⟨hgt.le, hv.2⟩

private lemma node_41 {v : ℝ} (hv : (136279711 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (145630497 : ℝ) with hle | hgt
  · exact node_39 ⟨hv.1, hle⟩
  · exact node_40 ⟨hgt.le, hv.2⟩

private lemma node_42 {v : ℝ} (hv : (117578139 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (136279711 : ℝ) with hle | hgt
  · exact node_38 ⟨hv.1, hle⟩
  · exact node_41 ⟨hgt.le, hv.2⟩

private lemma node_43 {v : ℝ} (hv : (80174996 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (117578139 : ℝ) with hle | hgt
  · exact node_35 ⟨hv.1, hle⟩
  · exact node_42 ⟨hgt.le, hv.2⟩

private lemma node_44 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (80174996 : ℝ) with hle | hgt
  · exact node_28 ⟨hv.1, hle⟩
  · exact node_43 ⟨hgt.le, hv.2⟩

private lemma t0_le : (5368709 : ℝ) ≤ (S_val : ℝ) * (1 / 50 : ℝ) := by
  unfold S_val; norm_num

private lemma t1_eq : (ivInv sq3IV).h = (154981283 : ℤ) := by decide

private lemma le_t1 {v : ℝ} (hv : v ≤ 1 / Real.sqrt 3) : (S_val : ℝ) * v ≤ (154981283 : ℝ) := by
  have hi := (inIV_inv inIV_sq3 (by unfold sq3IV S_val; decide)).2
  rw [t1_eq, ← one_div] at hi
  have hm : (S_val : ℝ) * v ≤ (S_val : ℝ) * (1 / Real.sqrt 3) := mul_le_mul_of_nonneg_left hv S_posR.le
  exact le_trans hm hi

theorem m813_tree_sound {v : ℝ} (hv : v ∈ Set.Icc (1 / 50 : ℝ) (1 / Real.sqrt 3)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  node_44 ⟨le_trans t0_le (mul_le_mul_of_nonneg_left hv.1 S_posR.le), le_t1 hv.2⟩

end Sphere.Work.M813
