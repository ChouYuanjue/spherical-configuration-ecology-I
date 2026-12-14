import SphereWork.M605.SG3Meta
import SphereWork.M605.SG3Block0
import SphereWork.M605.SG3Block6
import SphereWork.M605.SG3Block12
import SphereWork.M605.SG3Block18
import SphereWork.M605.SG3Block24
import SphereWork.M605.SG3Block30
import SphereWork.M605.SG3Block36
import SphereWork.M605.SG3Block42
import SphereWork.M605.SG3Block48

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem SG3_rows_ok :
    rowBatchOK SG3_W SG3_Bs SG3_dk 0 SG3_Rs SG3_Bs = true :=
  (rowJoin (rowJoin (rowJoin SG3Block0Rows SG3Block6Rows) (rowJoin SG3Block12Rows SG3Block18Rows)) (rowJoin (rowJoin SG3Block24Rows SG3Block30Rows) (rowJoin SG3Block36Rows (rowJoin SG3Block42Rows SG3Block48Rows))))

private theorem SG3_parts : Piece SG3_cs SG3_Rs (List.range 50) [toSTreeM SG3Block0Q, toSTreeM SG3Block6Q, toSTreeM SG3Block12Q, toSTreeM SG3Block18Q, toSTreeM SG3Block24Q, toSTreeM SG3Block30Q, toSTreeM SG3Block36Q, toSTreeM SG3Block42Q, toSTreeM SG3Block48Q] :=
  (pieceJoin (pieceJoin (pieceJoin SG3Block0Poly SG3Block6Poly) (pieceJoin SG3Block12Poly SG3Block18Poly)) (pieceJoin (pieceJoin SG3Block24Poly SG3Block30Poly) (pieceJoin SG3Block36Poly (pieceJoin SG3Block42Poly SG3Block48Poly))))

private theorem SG3_poly_ok (u v t : ℝ) :
    polyEval u v t (congrUpperTree 50 SG3_cs SG3_Rs) = polyEval u v t (toSTreeM SG3_qs) :=
  pieceFinish SG3_parts (by decide) (by decide) (by decide +kernel) u v t

lemma SG3_nonneg (u v t : ℝ) : 0 ≤ evalMM u v t SG3_qs :=
  striped_nonneg (by decide) SG3_meta_ok SG3_rows_ok SG3_poly_ok u v t

end Sphere.Work.M605
