import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S62 : CTree := (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.hess (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 2 CTree.ord (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord)) (CTree.split 2 CTree.ord (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord))))) CTree.ord) (CTree.split 1 (CTree.hess (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 2 CTree.ord (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord)) (CTree.split 2 CTree.ord (CTree.leaf 0 0 0))))) CTree.ord))) CTree.ord) (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.hess (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord) (CTree.leaf 0 0 1502)))) CTree.ord) (CTree.split 1 (CTree.hess (CTree.split 0 (CTree.split 2 CTree.ord (CTree.leaf 0 0 0)) (CTree.leaf 0 0 2629))) CTree.ord))) CTree.ord))) CTree.ord) (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.leaf 0 0 3689)) CTree.ord) (CTree.split 1 (CTree.leaf 0 0 4346) CTree.ord)))) CTree.ord) (CTree.split 1 (CTree.hess (CTree.split 2 CTree.ord (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 4759) (CTree.leaf 0 0 4805)) CTree.ord))) CTree.ord))) CTree.ord))) CTree.ord) (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.hess (CTree.split 2 CTree.ord (CTree.split 1 (CTree.leaf 0 0 4319) CTree.ord))) CTree.ord) (CTree.split 1 (CTree.hess (CTree.split 2 CTree.ord (CTree.leaf 0 0 0))) CTree.ord))) CTree.ord) (CTree.split 1 (CTree.split 2 CTree.ord (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.leaf 0 0 0)) CTree.ord) (CTree.split 2 CTree.ord (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord))))) CTree.ord))) CTree.ord))

private def H_S62 : HMat := evalFullH (boxBall 0 2) (boxBall 1 2) (boxBall 0 2)

private theorem ok_S62 : checkCTree 0 2 1 2 0 2 H_S62 tree_S62 = true := by
  decide +kernel

theorem sound_S62 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 2 1 2 0 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S62 (by decide) (by decide) (by decide) ok_S62
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
