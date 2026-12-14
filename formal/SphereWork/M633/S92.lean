import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S92 : CTree := (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.hess (CTree.leaf 0 0 0))) CTree.ord) (CTree.split 1 (CTree.split 2 CTree.ord (CTree.hess (CTree.leaf 0 0 0))) CTree.ord))) CTree.ord) (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 CTree.ord CTree.ord) CTree.ord)) CTree.ord))) CTree.ord) (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 CTree.ord CTree.ord) CTree.ord)) CTree.ord))) CTree.ord) (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 CTree.ord CTree.ord) CTree.ord)) CTree.ord))

private def H_S92 : HMat := evalFullH (boxBall 1 2) (boxBall 1 2) (boxBall 0 2)

private theorem ok_S92 : checkCTree 1 2 1 2 0 2 H_S92 tree_S92 = true := by
  decide +kernel

theorem sound_S92 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 2 1 2 0 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S92 (by decide) (by decide) (by decide) ok_S92
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
