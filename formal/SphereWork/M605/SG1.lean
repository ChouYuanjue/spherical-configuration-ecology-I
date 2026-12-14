import SphereWork.M605.SG1Meta
import SphereWork.M605.SG1Block0
import SphereWork.M605.SG1Block6
import SphereWork.M605.SG1Block12
import SphereWork.M605.SG1Block18
import SphereWork.M605.SG1Block24
import SphereWork.M605.SG1Block30
import SphereWork.M605.SG1Block36
import SphereWork.M605.SG1Block42
import SphereWork.M605.SG1Block48

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem SG1_rows_ok :
    rowBatchOK SG1_W SG1_Bs SG1_dk 0 SG1_Rs SG1_Bs = true :=
  (rowJoin (rowJoin (rowJoin SG1Block0Rows SG1Block6Rows) (rowJoin SG1Block12Rows SG1Block18Rows)) (rowJoin (rowJoin SG1Block24Rows SG1Block30Rows) (rowJoin SG1Block36Rows (rowJoin SG1Block42Rows SG1Block48Rows))))

private theorem SG1_parts : Piece SG1_cs SG1_Rs (List.range 50) [toSTreeM SG1Block0Q, toSTreeM SG1Block6Q, toSTreeM SG1Block12Q, toSTreeM SG1Block18Q, toSTreeM SG1Block24Q, toSTreeM SG1Block30Q, toSTreeM SG1Block36Q, toSTreeM SG1Block42Q, toSTreeM SG1Block48Q] :=
  (pieceJoin (pieceJoin (pieceJoin SG1Block0Poly SG1Block6Poly) (pieceJoin SG1Block12Poly SG1Block18Poly)) (pieceJoin (pieceJoin SG1Block24Poly SG1Block30Poly) (pieceJoin SG1Block36Poly (pieceJoin SG1Block42Poly SG1Block48Poly))))

private theorem SG1_poly_ok (u v t : ℝ) :
    polyEval u v t (congrUpperTree 50 SG1_cs SG1_Rs) = polyEval u v t (toSTreeM SG1_qs) :=
  pieceFinish SG1_parts (by decide) (by decide) (by decide +kernel) u v t

lemma SG1_nonneg (u v t : ℝ) : 0 ≤ evalMM u v t SG1_qs :=
  striped_nonneg (by decide) SG1_meta_ok SG1_rows_ok SG1_poly_ok u v t

end Sphere.Work.M605
