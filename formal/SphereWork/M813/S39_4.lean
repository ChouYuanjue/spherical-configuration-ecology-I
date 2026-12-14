import SphereWork.M813.Core

namespace Sphere.Work.M813

def tree_S39_4 : MTree := (MTree.split (MTree.split (MTree.split (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)) (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf))) (MTree.split (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)) (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)))) (MTree.split (MTree.split (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)) (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf))) (MTree.split (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)) (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)))))

private theorem ok_S39_4 : checkMTree tree_S39_4 124591228 125175652 = true := by
  decide +kernel

theorem sound_S39_4 {v : ℝ} (hv : (124591228 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (125175652 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S39_4 hv

end Sphere.Work.M813
