import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S31 : CTree := (CTree.split 2 (CTree.split 0 (CTree.split 1 CTree.ord (CTree.split 2 (CTree.split 0 CTree.geom CTree.ord) (CTree.split 0 (CTree.split 1 CTree.ord (CTree.split 2 CTree.geom (CTree.hess (CTree.leaf 150000 224875 0)))) CTree.ord))) CTree.ord) (CTree.split 0 (CTree.split 1 CTree.ord (CTree.split 2 (CTree.split 0 (CTree.hess (CTree.split 1 CTree.ord (CTree.split 2 (CTree.split 1 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord)) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) CTree.ord))))) CTree.ord) (CTree.split 0 (CTree.hess (CTree.split 1 CTree.ord (CTree.split 2 (CTree.split 1 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord)) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord))))) CTree.ord))) CTree.ord))

private def H_S31 : HMat := evalFullH (boxBall 1 8) (boxBall 0 8) (boxBall 2 4)

private theorem ok_S31 : checkCTree 1 8 0 8 2 4 H_S31 tree_S31 = true := by
  decide +kernel

theorem sound_S31 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 8 0 8 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S31 (by decide) (by decide) (by decide) ok_S31
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
