import SphereTasks.Part5
import SphereWork.M544.Final

/-!
# M544：八点三指数手性半转的全局实现

按 M541，对小放宽量取严格正权 `w = mixW M`，混合原势的约束极小者在全等意义下唯一地是约束曲线
中点，类型 `C2 [2,2,2,2]`（M538）；M542 给出其正接触乘子与核上的正曲率。中点的活跃边是八条
步距二边与四条近端边：`curveV M` 是 `curveU M v = v` 的最小正根而 `curveU M 0 > 0`，由介值定理
中点处 `curveU M v > v`，四个高度严格有序，其余近端边严格小于 `M`。M534 的接触秩转移到中点得到
满行秩。一般的有限罚项延拓（截面坐标、M509 的相容向量、M512 的局部唯一性与非退化性、M507 的
全局定位、稳定子与 M501 的类型）改编自本人 M543 的交付（PR #831）。带罚项的势写成三项正指数加常数。
-/

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM544 (hM501 : M501) (hM507 : M507) (hM509 : M509) (hM512 : M512)
    (hM534 : M534) (hM538 : M538) (hM541 : M541) (hM542 : M542) : M544 :=
  Sphere.Work.M544.m544 hM501 hM507 hM509 hM512 hM534 hM538 hM541 hM542

end Sphere.Proofs
