import SphereWork.M605.SG4Meta
import SphereWork.M605.SG4Block0
import SphereWork.M605.SG4Block6
import SphereWork.M605.SG4Block12
import SphereWork.M605.SG4Block18
import SphereWork.M605.SG4Block24
import SphereWork.M605.SG4Block30
import SphereWork.M605.SG4Block36
import SphereWork.M605.SG4Block42
import SphereWork.M605.SG4Block48

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem SG4_rows_ok :
    rowBatchOK SG4_W SG4_Bs SG4_dk 0 SG4_Rs SG4_Bs = true :=
  (rowJoin (rowJoin (rowJoin SG4Block0Rows SG4Block6Rows) (rowJoin SG4Block12Rows SG4Block18Rows)) (rowJoin (rowJoin SG4Block24Rows SG4Block30Rows) (rowJoin SG4Block36Rows (rowJoin SG4Block42Rows SG4Block48Rows))))

private theorem SG4_parts : Piece SG4_cs SG4_Rs (List.range 50) [toSTreeM SG4Block0Q, toSTreeM SG4Block6Q, toSTreeM SG4Block12Q, toSTreeM SG4Block18Q, toSTreeM SG4Block24Q, toSTreeM SG4Block30Q, toSTreeM SG4Block36Q, toSTreeM SG4Block42Q, toSTreeM SG4Block48Q] :=
  (pieceJoin (pieceJoin (pieceJoin SG4Block0Poly SG4Block6Poly) (pieceJoin SG4Block12Poly SG4Block18Poly)) (pieceJoin (pieceJoin SG4Block24Poly SG4Block30Poly) (pieceJoin SG4Block36Poly (pieceJoin SG4Block42Poly SG4Block48Poly))))

private theorem SG4_poly_ok (u v t : ℝ) :
    polyEval u v t (congrUpperTree 50 SG4_cs SG4_Rs) = polyEval u v t (toSTreeM SG4_qs) :=
  pieceFinish SG4_parts (by decide) (by decide) (by decide +kernel) u v t

lemma SG4_nonneg (u v t : ℝ) : 0 ≤ evalMM u v t SG4_qs :=
  striped_nonneg (by decide) SG4_meta_ok SG4_rows_ok SG4_poly_ok u v t

end Sphere.Work.M605
