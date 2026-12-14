import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S37 : CTree := (CTree.split 1 (CTree.split 2 (CTree.hess (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.leaf 150000 188945 0) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.leaf 150000 188916 0) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.leaf 6572 0 0) (CTree.leaf 6283 0 0)) CTree.ord))) CTree.ord))) CTree.ord))) (CTree.hess (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.split 1 CTree.ord (CTree.split 2 (CTree.split 0 (CTree.split 2 (CTree.split 1 CTree.ord (CTree.split 0 (CTree.leaf 5995 0 0) CTree.ord)) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord))) CTree.ord) (CTree.split 0 (CTree.split 2 (CTree.split 1 CTree.ord (CTree.leaf 0 0 0)) (CTree.split 1 CTree.ord (CTree.leaf 0 0 0))) CTree.ord))) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.split 1 CTree.ord (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) CTree.ord))) CTree.ord)))) (CTree.split 2 (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.hess (CTree.split 2 (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.leaf 7288 0 0) (CTree.leaf 6448 0 0)) (CTree.split 1 (CTree.leaf 6448 0 0) (CTree.leaf 5673 0 0))) (CTree.split 0 (CTree.split 1 (CTree.leaf 6744 0 0) (CTree.leaf 5953 0 0)) (CTree.split 1 (CTree.leaf 5953 0 0) (CTree.leaf 0 0 0)))) (CTree.split 0 (CTree.split 2 (CTree.split 1 (CTree.split 2 (CTree.leaf 6340 0 0) (CTree.leaf 6074 0 0)) (CTree.leaf 2733 0 0)) (CTree.split 1 (CTree.split 2 (CTree.leaf 5809 0 0) (CTree.leaf 5546 0 0)) (CTree.leaf 0 0 0))) (CTree.split 1 (CTree.split 2 (CTree.leaf 2733 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))))) (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.leaf 5671 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)))) (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.split 1 CTree.ord (CTree.leaf 0 0 0)) CTree.ord) (CTree.split 0 (CTree.split 1 CTree.ord (CTree.leaf 0 0 0)) CTree.ord)) (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))) (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord) (CTree.split 0 (CTree.leaf 0 0 0) CTree.ord)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))))

private def H_S37 : HMat := evalFullH (boxBall 1 32) (boxBall 0 16) (boxBall 14 16)

private theorem ok_S37 : checkCTree 1 32 0 16 14 16 H_S37 tree_S37 = true := by
  decide +kernel

theorem sound_S37 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 32 0 16 14 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S37 (by decide) (by decide) (by decide) ok_S37
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
