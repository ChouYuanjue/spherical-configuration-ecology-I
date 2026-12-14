import SphereWork.M605.SB0Meta
import SphereWork.M605.SB0Block0
import SphereWork.M605.SB0Block6
import SphereWork.M605.SB0Block12
import SphereWork.M605.SB0Block18
import SphereWork.M605.SB0Block24
import SphereWork.M605.SB0Block30
import SphereWork.M605.SB0Block36
import SphereWork.M605.SB0Block42
import SphereWork.M605.SB0Block48
import SphereWork.M605.SB0Block54
import SphereWork.M605.SB0Block60
import SphereWork.M605.SB0Block66
import SphereWork.M605.SB0Block72

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem SB0_rows_ok :
    rowBatchOK SB0_W SB0_Bs SB0_dk 0 SB0_Rs SB0_Bs = true :=
  (rowJoin (rowJoin (rowJoin SB0Block0Rows (rowJoin SB0Block6Rows SB0Block12Rows)) (rowJoin SB0Block18Rows (rowJoin SB0Block24Rows SB0Block30Rows))) (rowJoin (rowJoin SB0Block36Rows (rowJoin SB0Block42Rows SB0Block48Rows)) (rowJoin (rowJoin SB0Block54Rows SB0Block60Rows) (rowJoin SB0Block66Rows SB0Block72Rows))))

private theorem SB0_parts : Piece SB0_cs SB0_Rs (List.range 78) [toSTreeM SB0Block0Q, toSTreeM SB0Block6Q, toSTreeM SB0Block12Q, toSTreeM SB0Block18Q, toSTreeM SB0Block24Q, toSTreeM SB0Block30Q, toSTreeM SB0Block36Q, toSTreeM SB0Block42Q, toSTreeM SB0Block48Q, toSTreeM SB0Block54Q, toSTreeM SB0Block60Q, toSTreeM SB0Block66Q, toSTreeM SB0Block72Q] :=
  (pieceJoin (pieceJoin (pieceJoin SB0Block0Poly (pieceJoin SB0Block6Poly SB0Block12Poly)) (pieceJoin SB0Block18Poly (pieceJoin SB0Block24Poly SB0Block30Poly))) (pieceJoin (pieceJoin SB0Block36Poly (pieceJoin SB0Block42Poly SB0Block48Poly)) (pieceJoin (pieceJoin SB0Block54Poly SB0Block60Poly) (pieceJoin SB0Block66Poly SB0Block72Poly))))

private theorem SB0_poly_ok (u v t : ℝ) :
    polyEval u v t (congrUpperTree 78 SB0_cs SB0_Rs) = polyEval u v t (toSTreeM SB0_qs) :=
  pieceFinish SB0_parts (by decide) (by decide) (by decide +kernel) u v t

lemma SB0_nonneg (u v t : ℝ) : 0 ≤ evalMM u v t SB0_qs :=
  striped_nonneg (by decide) SB0_meta_ok SB0_rows_ok SB0_poly_ok u v t

end Sphere.Work.M605
