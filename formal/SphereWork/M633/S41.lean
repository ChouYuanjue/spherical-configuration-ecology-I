import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S41 : CTree := (CTree.split 1 (CTree.split 2 (CTree.hess (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) CTree.ord)) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord))) CTree.ord))) (CTree.hess (CTree.split 2 (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.split 1 CTree.ord (CTree.leaf 0 0 0)) (CTree.split 1 CTree.ord (CTree.leaf 0 0 0))) CTree.ord)) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.split 1 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord)) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord))) CTree.ord))))) (CTree.split 2 (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))))) (CTree.hess (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 1 (CTree.split 2 (CTree.leaf 0 219 0) (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))))))

private def H_S41 : HMat := evalFullH (boxBall 1 32) (boxBall 0 16) (boxBall 15 16)

private theorem ok_S41 : checkCTree 1 32 0 16 15 16 H_S41 tree_S41 = true := by
  decide +kernel

theorem sound_S41 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 32 0 16 15 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S41 (by decide) (by decide) (by decide) ok_S41
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
