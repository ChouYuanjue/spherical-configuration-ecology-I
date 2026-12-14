import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S82 : CTree := (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))) (CTree.hess (CTree.split 0 (CTree.split 2 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 2 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))))))) (CTree.hess (CTree.split 2 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) CTree.ord) (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) CTree.ord))) (CTree.split 2 (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))))) (CTree.split 1 (CTree.split 2 (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))))) (CTree.hess (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))))))) (CTree.hess (CTree.split 2 (CTree.split 2 CTree.ord (CTree.split 1 (CTree.split 0 (CTree.split 2 CTree.ord (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord)) (CTree.split 2 CTree.ord (CTree.split 1 (CTree.leaf 0 0 0) CTree.ord))) CTree.ord)) (CTree.split 2 (CTree.hess (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.hess (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))))))

private def H_S82 : HMat := evalFullH (boxBall 1 4) (boxBall 2 4) (boxBall 2 4)

private theorem ok_S82 : checkCTree 1 4 2 4 2 4 H_S82 tree_S82 = true := by
  decide +kernel

theorem sound_S82 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 2 4 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S82 (by decide) (by decide) (by decide) ok_S82
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
