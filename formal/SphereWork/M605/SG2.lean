import SphereWork.M605.SG2Meta
import SphereWork.M605.SG2Block0
import SphereWork.M605.SG2Block6
import SphereWork.M605.SG2Block12
import SphereWork.M605.SG2Block18
import SphereWork.M605.SG2Block24
import SphereWork.M605.SG2Block30
import SphereWork.M605.SG2Block36
import SphereWork.M605.SG2Block42
import SphereWork.M605.SG2Block48

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem SG2_rows_ok :
    rowBatchOK SG2_W SG2_Bs SG2_dk 0 SG2_Rs SG2_Bs = true :=
  (rowJoin (rowJoin (rowJoin SG2Block0Rows SG2Block6Rows) (rowJoin SG2Block12Rows SG2Block18Rows)) (rowJoin (rowJoin SG2Block24Rows SG2Block30Rows) (rowJoin SG2Block36Rows (rowJoin SG2Block42Rows SG2Block48Rows))))

private theorem SG2_parts : Piece SG2_cs SG2_Rs (List.range 50) [toSTreeM SG2Block0Q, toSTreeM SG2Block6Q, toSTreeM SG2Block12Q, toSTreeM SG2Block18Q, toSTreeM SG2Block24Q, toSTreeM SG2Block30Q, toSTreeM SG2Block36Q, toSTreeM SG2Block42Q, toSTreeM SG2Block48Q] :=
  (pieceJoin (pieceJoin (pieceJoin SG2Block0Poly SG2Block6Poly) (pieceJoin SG2Block12Poly SG2Block18Poly)) (pieceJoin (pieceJoin SG2Block24Poly SG2Block30Poly) (pieceJoin SG2Block36Poly (pieceJoin SG2Block42Poly SG2Block48Poly))))

private theorem SG2_poly_ok (u v t : ℝ) :
    polyEval u v t (congrUpperTree 50 SG2_cs SG2_Rs) = polyEval u v t (toSTreeM SG2_qs) :=
  pieceFinish SG2_parts (by decide) (by decide) (by decide +kernel) u v t

lemma SG2_nonneg (u v t : ℝ) : 0 ≤ evalMM u v t SG2_qs :=
  striped_nonneg (by decide) SG2_meta_ok SG2_rows_ok SG2_poly_ok u v t

end Sphere.Work.M605
