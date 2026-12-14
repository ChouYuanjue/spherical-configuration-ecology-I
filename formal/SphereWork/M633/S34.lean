import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S34 : CTree := (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.split 1 CTree.ord (CTree.split 2 (CTree.hess (CTree.leaf 150000 202996 0)) (CTree.hess (CTree.split 1 CTree.ord (CTree.split 1 CTree.ord (CTree.leaf 500000 686159 0)))))) CTree.ord) (CTree.split 0 (CTree.split 1 CTree.ord (CTree.split 2 (CTree.hess (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.split 1 CTree.ord (CTree.leaf 0 0 0)) (CTree.split 1 CTree.ord (CTree.leaf 0 0 0))) CTree.ord))) (CTree.hess (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) CTree.ord))))) CTree.ord)) (CTree.split 2 (CTree.split 0 (CTree.hess (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.geom (CTree.split 0 (CTree.leaf 5500 0 0) (CTree.leaf 4678 0 0))) (CTree.split 2 (CTree.leaf 4096 0 0) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 1 (CTree.split 2 (CTree.leaf 4096 0 0) (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.leaf 4478 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))))) (CTree.split 2 (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))) (CTree.hess (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))) (CTree.hess (CTree.split 1 (CTree.split 2 (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) CTree.ord)) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord))) (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))))))) (CTree.split 0 (CTree.hess (CTree.split 1 (CTree.split 2 (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)))) (CTree.split 2 (CTree.hess (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.hess (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))) (CTree.hess (CTree.split 1 (CTree.split 2 (CTree.split 1 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord)) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord))) (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))))))

private def H_S34 : HMat := evalFullH (boxBall 1 16) (boxBall 0 8) (boxBall 6 8)

private theorem ok_S34 : checkCTree 1 16 0 8 6 8 H_S34 tree_S34 = true := by
  decide +kernel

theorem sound_S34 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 16 0 8 6 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S34 (by decide) (by decide) (by decide) ok_S34
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
