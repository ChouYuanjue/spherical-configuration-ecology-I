import SphereWork.M605.SG0Meta
import SphereWork.M605.SG0Block0
import SphereWork.M605.SG0Block6
import SphereWork.M605.SG0Block12
import SphereWork.M605.SG0Block18
import SphereWork.M605.SG0Block24
import SphereWork.M605.SG0Block30
import SphereWork.M605.SG0Block36
import SphereWork.M605.SG0Block42
import SphereWork.M605.SG0Block48
import SphereWork.M605.SG0Block54
import SphereWork.M605.SG0Block60
import SphereWork.M605.SG0Block66
import SphereWork.M605.SG0Block72

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem SG0_rows_ok :
    rowBatchOK SG0_W SG0_Bs SG0_dk 0 SG0_Rs SG0_Bs = true :=
  (rowJoin (rowJoin (rowJoin SG0Block0Rows (rowJoin SG0Block6Rows SG0Block12Rows)) (rowJoin SG0Block18Rows (rowJoin SG0Block24Rows SG0Block30Rows))) (rowJoin (rowJoin SG0Block36Rows (rowJoin SG0Block42Rows SG0Block48Rows)) (rowJoin (rowJoin SG0Block54Rows SG0Block60Rows) (rowJoin SG0Block66Rows SG0Block72Rows))))

private theorem SG0_parts : Piece SG0_cs SG0_Rs (List.range 78) [toSTreeM SG0Block0Q, toSTreeM SG0Block6Q, toSTreeM SG0Block12Q, toSTreeM SG0Block18Q, toSTreeM SG0Block24Q, toSTreeM SG0Block30Q, toSTreeM SG0Block36Q, toSTreeM SG0Block42Q, toSTreeM SG0Block48Q, toSTreeM SG0Block54Q, toSTreeM SG0Block60Q, toSTreeM SG0Block66Q, toSTreeM SG0Block72Q] :=
  (pieceJoin (pieceJoin (pieceJoin SG0Block0Poly (pieceJoin SG0Block6Poly SG0Block12Poly)) (pieceJoin SG0Block18Poly (pieceJoin SG0Block24Poly SG0Block30Poly))) (pieceJoin (pieceJoin SG0Block36Poly (pieceJoin SG0Block42Poly SG0Block48Poly)) (pieceJoin (pieceJoin SG0Block54Poly SG0Block60Poly) (pieceJoin SG0Block66Poly SG0Block72Poly))))

private theorem SG0_poly_ok (u v t : ℝ) :
    polyEval u v t (congrUpperTree 78 SG0_cs SG0_Rs) = polyEval u v t (toSTreeM SG0_qs) :=
  pieceFinish SG0_parts (by decide) (by decide) (by decide +kernel) u v t

lemma SG0_nonneg (u v t : ℝ) : 0 ≤ evalMM u v t SG0_qs :=
  striped_nonneg (by decide) SG0_meta_ok SG0_rows_ok SG0_poly_ok u v t

end Sphere.Work.M605
