import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S73 : CTree := (CTree.split 1 (CTree.split 0 (CTree.hess (CTree.split 0 (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))) (CTree.split 1 (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))))) (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))))))) (CTree.hess (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))) (CTree.split 0 (CTree.split 2 (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))))) (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 2 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))))) (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))))))) (CTree.hess (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))))))

private def H_S73 : HMat := evalFullH (boxBall 0 8) (boxBall 6 8) (boxBall 14 16)

private theorem ok_S73 : checkCTree 0 8 6 8 14 16 H_S73 tree_S73 = true := by
  decide +kernel

theorem sound_S73 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 6 8 14 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S73 (by decide) (by decide) (by decide) ok_S73
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
