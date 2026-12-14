import SphereWork.M633.TreeCore

namespace Sphere.Work.M633

def tree_S01 : CTree := (CTree.split 0 (CTree.split 1 CTree.geom CTree.ord) (CTree.split 1 (CTree.split 2 CTree.ord (CTree.split 0 CTree.geom (CTree.split 1 CTree.geom CTree.ord))) CTree.ord))

private def H_S01 : HMat := evalFullH (boxBall 0 4) (boxBall 1 4) (boxBall 0 4)

private theorem ok_S01 : checkCTree 0 4 1 4 0 4 H_S01 tree_S01 = true := by
  decide +kernel

theorem sound_S01 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 1 4 0 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  checkCTree_sound tree_S01 (by decide) (by decide) (by decide) ok_S01
    (fun y hy => evalFullH_sound (inBall_boxBall (by decide) hy.1.1 hy.1.2)
      (inBall_boxBall (by decide) hy.2.1.1 hy.2.1.2) (inBall_boxBall (by decide) hy.2.2.1 hy.2.2.2))
    hx ho01 ho12 hgram

end Sphere.Work.M633
