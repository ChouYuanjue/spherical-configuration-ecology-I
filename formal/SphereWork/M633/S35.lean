import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S35 : CTree := (CTree.split 2 (CTree.hess (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.leaf 6674 0 0))))))))))) (CTree.hess (CTree.split 0 (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.split 1 CTree.geom (CTree.split 0 CTree.geom (CTree.hess (CTree.split 2 (CTree.split 0 CTree.geom (CTree.split 2 CTree.geom (CTree.leaf 6455 0 0))) (CTree.split 0 (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.leaf 5918 0 0))) (CTree.split 2 (CTree.split 1 CTree.geom (CTree.leaf 5918 0 0)) (CTree.split 1 (CTree.leaf 5919 0 0) (CTree.leaf 5569 0 0)))))))))) (CTree.split 1 (CTree.leaf 150000 184597 0) (CTree.split 2 (CTree.split 0 (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom (CTree.split 2 (CTree.split 0 CTree.geom (CTree.leaf 6424 0 0)) (CTree.split 0 (CTree.split 2 CTree.geom (CTree.leaf 6208 0 0)) (CTree.split 2 (CTree.leaf 6183 0 0) (CTree.leaf 6023 0 0)))))))) (CTree.hess (CTree.split 1 (CTree.leaf 150000 186711 0) (CTree.split 2 (CTree.split 2 (CTree.leaf 6766 0 0) (CTree.split 0 (CTree.leaf 6647 0 0) (CTree.leaf 6261 0 0))) (CTree.split 2 (CTree.split 0 (CTree.leaf 6329 0 0) (CTree.leaf 5957 0 0)) (CTree.split 0 (CTree.leaf 6012 0 0) (CTree.leaf 5653 0 0))))))) (CTree.split 0 (CTree.hess (CTree.split 2 (CTree.split 1 (CTree.split 0 CTree.geom (CTree.split 2 CTree.geom (CTree.split 1 CTree.geom (CTree.leaf 6268 0 0)))) (CTree.split 2 (CTree.split 0 (CTree.split 1 CTree.geom (CTree.leaf 6238 0 0)) (CTree.split 1 (CTree.leaf 6239 0 0) (CTree.leaf 5873 0 0))) (CTree.split 0 (CTree.split 1 (CTree.leaf 6268 0 0) (CTree.leaf 5902 0 0)) (CTree.split 1 (CTree.leaf 5903 0 0) (CTree.leaf 5552 0 0))))) (CTree.split 1 (CTree.split 0 (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.leaf 5919 0 0))) (CTree.split 2 (CTree.split 1 CTree.geom (CTree.leaf 5918 0 0)) (CTree.split 1 (CTree.leaf 5919 0 0) (CTree.leaf 5570 0 0)))) (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.leaf 5918 0 0) (CTree.leaf 5568 0 0)) (CTree.split 1 (CTree.leaf 5568 0 0) (CTree.leaf 0 0 0))) (CTree.split 0 (CTree.split 1 (CTree.split 2 (CTree.leaf 5657 0 0) (CTree.leaf 5483 0 0)) (CTree.leaf 5234 0 0)) (CTree.split 1 (CTree.leaf 5235 0 0) (CTree.leaf 0 0 0))))))) (CTree.hess (CTree.split 2 (CTree.split 1 (CTree.split 2 (CTree.leaf 150000 185688 0) (CTree.split 0 (CTree.split 1 CTree.ord (CTree.leaf 5903 0 0)) CTree.ord)) (CTree.split 2 (CTree.split 0 (CTree.split 1 (CTree.leaf 5873 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 5352 0 0)) (CTree.split 0 (CTree.split 1 (CTree.leaf 5552 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)))) (CTree.split 1 (CTree.split 2 (CTree.split 0 (CTree.split 1 CTree.ord (CTree.leaf 5568 0 0)) CTree.ord) (CTree.split 0 (CTree.split 1 CTree.ord (CTree.leaf 5235 0 0)) CTree.ord)) (CTree.split 0 (CTree.split 1 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0)))))))))))

private def H_S35 : HMat := evalFullH (boxBall 0 32) (boxBall 0 32) (boxBall 14 16)

private theorem ok_S35 : checkCTree 0 32 0 32 14 16 H_S35 tree_S35 = true := by
  decide +kernel

theorem sound_S35 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 32 0 32 14 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S35 (by decide) (by decide) (by decide) ok_S35
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
