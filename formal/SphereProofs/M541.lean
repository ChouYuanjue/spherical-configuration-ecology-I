import SphereTasks.Part5
import SphereWork.M541.Final

/-!
# M541：两个原子在曲线内部选取手性半转构型

混合势 `mixSoft w = softExp (1/10) + w·softExp 20` 的能量、一阶变分、二阶型和高度系数都
关于 `w` 仿射，故 M537 的半转位移估计与 M538 第三部分的曲线归约在含 `mixW0` 的正权闭区间
上一致成立（由 M519、M534、M535 与区间两端的检验得到；端点高度系数为负取自 M540）。
沿曲线的能量 `g` 关于参数为偶函数，四阶连续可微。两原子的一阶导数在中点都以 `V/2` 为
因子消失，由中值定理商趋于 `2·curveCoef 2 s`，故 `mixW (q + δ) → mixW0 > 0`。
`g''''` 在 `(q, 0)` 处为 `24(curveCoef 4 (1/10) + mixW0·curveCoef 4 20) > 0`，于是
`g''' > 0`、`t g'' - g' > 0`，`g'/t` 严格递增且在中点为零：以参数平方计 `g` 严格凸，
中点是曲线段上唯一最低点，且 `g''(V/2) > 0`。曲线段端点与可行性取自 M538。
本证明没有使用 M537 与 M539 的结论本身（M537 的论证按权一致地重做，见 `A/Fam.lean`）。
-/

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM541 (hM519 : M519) (hM534 : M534) (hM535 : M535) (_hM537 : M537)
    (hM538 : M538) (_hM539 : M539) (hM540 : M540) : M541 :=
  Sphere.Work.M541.m541 hM519 hM534 hM535 hM538 hM540

end Sphere.Proofs
