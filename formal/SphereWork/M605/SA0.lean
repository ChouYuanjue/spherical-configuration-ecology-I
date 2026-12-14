import SphereWork.M605.SA0Meta
import SphereWork.M605.SA0Block0
import SphereWork.M605.SA0Block6
import SphereWork.M605.SA0Block12
import SphereWork.M605.SA0Block18
import SphereWork.M605.SA0Block24
import SphereWork.M605.SA0Block30
import SphereWork.M605.SA0Block36
import SphereWork.M605.SA0Block42
import SphereWork.M605.SA0Block48
import SphereWork.M605.SA0Block54
import SphereWork.M605.SA0Block60
import SphereWork.M605.SA0Block66
import SphereWork.M605.SA0Block72
import SphereWork.M605.SA0Block78

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem SA0_rows_ok :
    rowBatchOK SA0_W SA0_Bs SA0_dk 0 SA0_Rs SA0_Bs = true :=
  (rowJoin (rowJoin (rowJoin SA0Block0Rows (rowJoin SA0Block6Rows SA0Block12Rows)) (rowJoin (rowJoin SA0Block18Rows SA0Block24Rows) (rowJoin SA0Block30Rows SA0Block36Rows))) (rowJoin (rowJoin SA0Block42Rows (rowJoin SA0Block48Rows SA0Block54Rows)) (rowJoin (rowJoin SA0Block60Rows SA0Block66Rows) (rowJoin SA0Block72Rows SA0Block78Rows))))

private theorem SA0_parts : Piece SA0_cs SA0_Rs (List.range 82) [toSTreeM SA0Block0Q, toSTreeM SA0Block6Q, toSTreeM SA0Block12Q, toSTreeM SA0Block18Q, toSTreeM SA0Block24Q, toSTreeM SA0Block30Q, toSTreeM SA0Block36Q, toSTreeM SA0Block42Q, toSTreeM SA0Block48Q, toSTreeM SA0Block54Q, toSTreeM SA0Block60Q, toSTreeM SA0Block66Q, toSTreeM SA0Block72Q, toSTreeM SA0Block78Q] :=
  (pieceJoin (pieceJoin (pieceJoin SA0Block0Poly (pieceJoin SA0Block6Poly SA0Block12Poly)) (pieceJoin (pieceJoin SA0Block18Poly SA0Block24Poly) (pieceJoin SA0Block30Poly SA0Block36Poly))) (pieceJoin (pieceJoin SA0Block42Poly (pieceJoin SA0Block48Poly SA0Block54Poly)) (pieceJoin (pieceJoin SA0Block60Poly SA0Block66Poly) (pieceJoin SA0Block72Poly SA0Block78Poly))))

private theorem SA0_poly_ok (u v t : ℝ) :
    polyEval u v t (congrUpperTree 82 SA0_cs SA0_Rs) = polyEval u v t (toSTreeM SA0_qs) :=
  pieceFinish SA0_parts (by decide) (by decide) (by decide +kernel) u v t

lemma SA0_nonneg (u v t : ℝ) : 0 ≤ evalMM u v t SA0_qs :=
  striped_nonneg (by decide) SA0_meta_ok SA0_rows_ok SA0_poly_ok u v t

end Sphere.Work.M605
