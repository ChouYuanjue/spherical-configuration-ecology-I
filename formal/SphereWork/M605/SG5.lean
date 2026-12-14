import SphereWork.M605.SG5Meta
import SphereWork.M605.SG5Block0
import SphereWork.M605.SG5Block6
import SphereWork.M605.SG5Block12
import SphereWork.M605.SG5Block18
import SphereWork.M605.SG5Block24
import SphereWork.M605.SG5Block30
import SphereWork.M605.SG5Block36
import SphereWork.M605.SG5Block42
import SphereWork.M605.SG5Block48

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem SG5_rows_ok :
    rowBatchOK SG5_W SG5_Bs SG5_dk 0 SG5_Rs SG5_Bs = true :=
  (rowJoin (rowJoin (rowJoin SG5Block0Rows SG5Block6Rows) (rowJoin SG5Block12Rows SG5Block18Rows)) (rowJoin (rowJoin SG5Block24Rows SG5Block30Rows) (rowJoin SG5Block36Rows (rowJoin SG5Block42Rows SG5Block48Rows))))

private theorem SG5_parts : Piece SG5_cs SG5_Rs (List.range 50) [toSTreeM SG5Block0Q, toSTreeM SG5Block6Q, toSTreeM SG5Block12Q, toSTreeM SG5Block18Q, toSTreeM SG5Block24Q, toSTreeM SG5Block30Q, toSTreeM SG5Block36Q, toSTreeM SG5Block42Q, toSTreeM SG5Block48Q] :=
  (pieceJoin (pieceJoin (pieceJoin SG5Block0Poly SG5Block6Poly) (pieceJoin SG5Block12Poly SG5Block18Poly)) (pieceJoin (pieceJoin SG5Block24Poly SG5Block30Poly) (pieceJoin SG5Block36Poly (pieceJoin SG5Block42Poly SG5Block48Poly))))

private theorem SG5_poly_ok (u v t : ℝ) :
    polyEval u v t (congrUpperTree 50 SG5_cs SG5_Rs) = polyEval u v t (toSTreeM SG5_qs) :=
  pieceFinish SG5_parts (by decide) (by decide) (by decide +kernel) u v t

lemma SG5_nonneg (u v t : ℝ) : 0 ≤ evalMM u v t SG5_qs :=
  striped_nonneg (by decide) SG5_meta_ok SG5_rows_ok SG5_poly_ok u v t

end Sphere.Work.M605
