import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S05 : CTree := (CTree.split 0 (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.hess (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom (CTree.leaf 1200000 0 0)))))) (CTree.split 1 (CTree.split 2 CTree.geom (CTree.hess (CTree.split 2 CTree.geom (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom (CTree.leaf 1998 0 0)))))))))))) (CTree.split 2 (CTree.hess (CTree.split 1 CTree.geom CTree.ord)) (CTree.hess (CTree.split 0 (CTree.split 1 (CTree.split 2 CTree.geom (CTree.split 0 CTree.geom (CTree.split 2 CTree.geom (CTree.split 1 CTree.geom (CTree.split 0 CTree.geom (CTree.leaf 150000 0 0)))))) (CTree.hess (CTree.split 2 (CTree.split 1 CTree.geom CTree.ord) (CTree.split 0 (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.leaf 1734 0 0))) (CTree.split 2 (CTree.split 1 (CTree.split 0 CTree.geom (CTree.leaf 2306 0 0)) (CTree.split 1 (CTree.leaf 1942 0 0) CTree.ord)) (CTree.split 1 (CTree.split 0 (CTree.leaf 1932 0 0) (CTree.leaf 1623 0 0)) (CTree.split 0 (CTree.leaf 1304 0 0) (CTree.leaf 0 0 0)))))))) (CTree.split 1 (CTree.split 2 (CTree.split 0 CTree.geom (CTree.split 2 CTree.geom (CTree.split 1 CTree.geom (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom (CTree.split 2 CTree.geom (CTree.leaf 2011 0 0))))))) (CTree.hess (CTree.split 0 (CTree.split 2 (CTree.split 1 CTree.geom (CTree.split 0 CTree.geom (CTree.leaf 2337 0 0))) (CTree.split 1 (CTree.split 0 CTree.geom (CTree.leaf 2331 0 0)) (CTree.split 0 (CTree.leaf 1966 0 0) (CTree.leaf 1655 0 0)))) (CTree.split 2 (CTree.split 1 (CTree.split 0 CTree.geom (CTree.split 2 CTree.geom (CTree.leaf 2180 0 0))) (CTree.split 0 (CTree.split 2 (CTree.leaf 2171 0 0) (CTree.leaf 1831 0 0)) (CTree.split 2 (CTree.leaf 1844 0 0) (CTree.leaf 1530 0 0)))) (CTree.split 1 (CTree.split 0 (CTree.split 2 (CTree.leaf 2166 0 0) (CTree.leaf 1824 0 0)) (CTree.split 2 (CTree.leaf 1839 0 0) (CTree.leaf 1523 0 0))) (CTree.split 0 (CTree.split 2 (CTree.leaf 1516 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)))))))) (CTree.hess (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.split 2 CTree.ord (CTree.split 1 CTree.geom CTree.ord)) (CTree.split 2 CTree.ord (CTree.split 1 (CTree.split 0 (CTree.leaf 2171 0 0) (CTree.leaf 1844 0 250)) CTree.ord))) CTree.ord) (CTree.split 0 (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.leaf 1969 0 0) (CTree.split 2 (CTree.leaf 1817 0 0) (CTree.leaf 1504 0 0))) (CTree.split 1 (CTree.leaf 0 0 2342) CTree.ord)) (CTree.split 1 (CTree.split 0 (CTree.leaf 1340 0 0) (CTree.leaf 1080 0 0)) (CTree.leaf 0 0 0))) (CTree.split 2 (CTree.split 1 (CTree.split 0 (CTree.split 2 (CTree.leaf 1518 0 0) (CTree.leaf 0 0 0)) (CTree.split 2 (CTree.leaf 1244 0 0) (CTree.leaf 0 0 0))) (CTree.leaf 0 0 1342)) (CTree.split 1 (CTree.split 2 (CTree.leaf 0 0 0) (CTree.leaf 0 0 0)) (CTree.leaf 0 0 0))))))))))))

private def H_S05 : HMat := evalFullH (boxBall 3 16) (boxBall 4 16) (boxBall 4 16)

private theorem ok_S05 : checkCTree 3 16 4 16 4 16 H_S05 tree_S05 = true := by
  decide +kernel

theorem sound_S05 {x : ℝ × ℝ × ℝ} (hx : InUBox 3 16 4 16 4 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S05 (by decide) (by decide) (by decide) ok_S05
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
