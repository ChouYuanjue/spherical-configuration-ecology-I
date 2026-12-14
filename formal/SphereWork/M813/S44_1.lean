import SphereWork.M813.Core

namespace Sphere.Work.M813

def tree_S44_1 : MTree := (MTree.split (MTree.split (MTree.split (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)) (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf))) (MTree.split (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)) (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)))) (MTree.split (MTree.split (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)) (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf))) (MTree.split (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)) (MTree.split (MTree.split MTree.leaf MTree.leaf) (MTree.split MTree.leaf MTree.leaf)))))

private theorem ok_S44_1 : checkMTree tree_S44_1 146214921 146799345 = true := by
  decide +kernel

theorem sound_S44_1 {v : ℝ} (hv : (146214921 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (146799345 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  checkMTree_sound ok_S44_1 hv

end Sphere.Work.M813
