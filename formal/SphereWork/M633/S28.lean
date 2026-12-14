import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S28 : CTree := (CTree.split 2 (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom CTree.geom))) (CTree.split 0 (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom (CTree.hess (CTree.split 2 CTree.geom (CTree.split 0 (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.leaf 4577 0 0))) (CTree.split 1 (CTree.split 2 CTree.geom (CTree.leaf 4651 0 0)) (CTree.split 2 (CTree.leaf 3629 0 0) (CTree.leaf 3114 0 0)))))))))) (CTree.split 1 (CTree.split 2 CTree.geom (CTree.split 0 CTree.geom CTree.ord)) (CTree.split 2 (CTree.split 0 (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.hess (CTree.split 1 CTree.geom (CTree.split 0 CTree.geom (CTree.leaf 2818 0 0)))))) (CTree.hess (CTree.split 1 (CTree.leaf 150000 218974 0) (CTree.split 2 (CTree.split 1 CTree.geom (CTree.split 0 CTree.geom (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.hess (CTree.split 0 (CTree.leaf 2138 0 0) (CTree.leaf 0 0 0))))))) (CTree.split 0 (CTree.hess (CTree.split 1 (CTree.split 2 CTree.geom (CTree.split 0 (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.split 0 CTree.geom (CTree.leaf 4285 0 0)))) (CTree.split 1 (CTree.leaf 150000 210654 0) (CTree.split 2 (CTree.leaf 3709 0 0) (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))) (CTree.split 2 (CTree.split 0 (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.leaf 2764 0 0))) (CTree.split 1 (CTree.split 2 CTree.geom (CTree.leaf 2806 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))) (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.leaf 3418 0 0) (CTree.leaf 0 0 0)) (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))))))) (CTree.hess (CTree.split 1 (CTree.split 2 (CTree.leaf 150000 213259 0) (CTree.split 1 CTree.ord (CTree.split 0 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) CTree.ord))) (CTree.split 2 (CTree.hess (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0))) (CTree.hess (CTree.split 0 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))))))))

private def H_S28 : HMat := evalFullH (boxBall 0 8) (boxBall 0 8) (boxBall 2 4)

private theorem ok_S28 : checkCTree 0 8 0 8 2 4 H_S28 tree_S28 = true := by
  decide +kernel

theorem sound_S28 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 0 8 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S28 (by decide) (by decide) (by decide) ok_S28
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
