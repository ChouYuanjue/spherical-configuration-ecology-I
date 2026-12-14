import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S26 : CTree := (CTree.hess (CTree.split 2 (CTree.split 2 CTree.ord (CTree.split 1 (CTree.split 0 (CTree.split 2 CTree.ord (CTree.split 1 (CTree.split 0 (CTree.hess (CTree.split 1 (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 1961) CTree.ord) (CTree.leaf 0 0 2840)) CTree.ord)) (CTree.hess (CTree.split 1 (CTree.leaf 0 0 3866) CTree.ord))) CTree.ord)) (CTree.hess (CTree.split 1 (CTree.split 0 (CTree.split 2 CTree.ord (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 4753) (CTree.leaf 0 0 0)) CTree.ord)) (CTree.split 2 CTree.ord (CTree.leaf 0 0 5974))) CTree.ord))) CTree.ord)) (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.hess (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 3807) (CTree.leaf 0 0 4047)) (CTree.leaf 0 0 4541))) (CTree.split 1 (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 0 (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)))) (CTree.split 0 (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 4378) (CTree.leaf 0 0 0)) CTree.ord) (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.leaf 0 0 5712) (CTree.leaf 0 0 0))))) (CTree.hess (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 5600) (CTree.leaf 0 0 6009)) CTree.ord))) (CTree.hess (CTree.split 1 (CTree.split 1 (CTree.split 0 (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 6209) (CTree.leaf 0 0 6200)) (CTree.leaf 0 0 6182))) (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 6056) (CTree.leaf 0 0 0)) CTree.ord)))) (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)))) (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)))) (CTree.split 1 (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))))))

private def H_S26 : HMat := evalFullH (boxBall 2 8) (boxBall 3 8) (boxBall 1 4)

private theorem ok_S26 : checkCTree 2 8 3 8 1 4 H_S26 tree_S26 = true := by
  decide +kernel

theorem sound_S26 {x : ℝ × ℝ × ℝ} (hx : InUBox 2 8 3 8 1 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S26 (by decide) (by decide) (by decide) ok_S26
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
