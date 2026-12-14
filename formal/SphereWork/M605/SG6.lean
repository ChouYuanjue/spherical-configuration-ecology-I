import SphereWork.M605.SG6Meta
import SphereWork.M605.SG6Block0
import SphereWork.M605.SG6Block6
import SphereWork.M605.SG6Block12
import SphereWork.M605.SG6Block18
import SphereWork.M605.SG6Block24
import SphereWork.M605.SG6Block30
import SphereWork.M605.SG6Block36
import SphereWork.M605.SG6Block42
import SphereWork.M605.SG6Block48

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem SG6_rows_ok :
    rowBatchOK SG6_W SG6_Bs SG6_dk 0 SG6_Rs SG6_Bs = true :=
  (rowJoin (rowJoin (rowJoin SG6Block0Rows SG6Block6Rows) (rowJoin SG6Block12Rows SG6Block18Rows)) (rowJoin (rowJoin SG6Block24Rows SG6Block30Rows) (rowJoin SG6Block36Rows (rowJoin SG6Block42Rows SG6Block48Rows))))

private theorem SG6_parts : Piece SG6_cs SG6_Rs (List.range 50) [toSTreeM SG6Block0Q, toSTreeM SG6Block6Q, toSTreeM SG6Block12Q, toSTreeM SG6Block18Q, toSTreeM SG6Block24Q, toSTreeM SG6Block30Q, toSTreeM SG6Block36Q, toSTreeM SG6Block42Q, toSTreeM SG6Block48Q] :=
  (pieceJoin (pieceJoin (pieceJoin SG6Block0Poly SG6Block6Poly) (pieceJoin SG6Block12Poly SG6Block18Poly)) (pieceJoin (pieceJoin SG6Block24Poly SG6Block30Poly) (pieceJoin SG6Block36Poly (pieceJoin SG6Block42Poly SG6Block48Poly))))

private theorem SG6_poly_ok (u v t : ℝ) :
    polyEval u v t (congrUpperTree 50 SG6_cs SG6_Rs) = polyEval u v t (toSTreeM SG6_qs) :=
  pieceFinish SG6_parts (by decide) (by decide) (by decide +kernel) u v t

lemma SG6_nonneg (u v t : ℝ) : 0 ≤ evalMM u v t SG6_qs :=
  striped_nonneg (by decide) SG6_meta_ok SG6_rows_ok SG6_poly_ok u v t

end Sphere.Work.M605
