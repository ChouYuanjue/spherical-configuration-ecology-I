import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S64 : CTree := (CTree.split 1 (CTree.hess (CTree.split 2 (CTree.split 0 (CTree.hess (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 1998) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 2719)))) (CTree.hess (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 3252)))) (CTree.split 0 (CTree.hess (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))) (CTree.hess (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) CTree.ord) (CTree.split 1 (CTree.split 2 CTree.ord (CTree.leaf 0 0 0)) CTree.ord)) (CTree.split 0 (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))))))

private def H_S64 : HMat := evalFullH (boxBall 1 16) (boxBall 4 8) (boxBall 4 8)

private theorem ok_S64 : checkCTree 1 16 4 8 4 8 H_S64 tree_S64 = true := by
  decide +kernel

theorem sound_S64 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 16 4 8 4 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S64 (by decide) (by decide) (by decide) ok_S64
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
