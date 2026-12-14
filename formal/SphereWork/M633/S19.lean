import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S19 : CTree := (CTree.split 2 CTree.ord (CTree.split 1 (CTree.split 0 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.hess (CTree.split 1 (CTree.split 0 (CTree.split 2 CTree.ord (CTree.leaf 0 0 0)) (CTree.split 2 CTree.ord (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord))) CTree.ord)) (CTree.split 1 (CTree.hess (CTree.split 0 (CTree.split 2 CTree.ord (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord)) (CTree.split 2 CTree.ord (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord)))) CTree.ord))) (CTree.split 2 CTree.ord (CTree.split 1 (CTree.split 0 (CTree.split 2 CTree.ord (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord) (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.split 2 CTree.ord (CTree.leaf 0 0 0))) CTree.ord)))) (CTree.split 2 CTree.ord (CTree.split 1 (CTree.split 0 (CTree.hess (CTree.split 0 (CTree.leaf 0 0 0) (CTree.split 2 CTree.ord (CTree.leaf 0 0 0)))) (CTree.split 2 CTree.ord (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord) (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord))))) CTree.ord))) CTree.ord))) CTree.ord))

private def H_S19 : HMat := evalFullH (boxBall 4 16) (boxBall 5 16) (boxBall 4 16)

private theorem ok_S19 : checkCTree 4 16 5 16 4 16 H_S19 tree_S19 = true := by
  decide +kernel

theorem sound_S19 {x : ℝ × ℝ × ℝ} (hx : InUBox 4 16 5 16 4 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S19 (by decide) (by decide) (by decide) ok_S19
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
