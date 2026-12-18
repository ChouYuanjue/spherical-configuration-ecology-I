import SphereTasks.Part5
import SphereWork.M537.Final

/-!
# M537：八点约束极小者的八个等式与半转

由 M519 与 M534 的增长估计，约束极小者在标号与旋转后离编码 `Cδ` 以内。
八个步距二接触行由整数见证独立，有限正谱的步距二乘子为正，于是八条步距二边都取 `M`。
以 `X₀ + X₄` 为竖轴标准化，上环成标准形；把下环绕水平轴转到竖直对称，得 `ring8` 形式的
中点 `Y`。沿转动路径能量二阶导数 `Ψ` 在编码处由 M535 的奇方向曲率为正，因而附近一致为正，
两端点与标准化点组全等，故 `Y` 的能量低 `m φ²/2`，跨环边至多超出 `φ²/2`。
沿 `inHalf` 族向中心回退二次小量即恢复可行性，能量代价多一个放宽量因子，
与极小性矛盾，故倾斜角为零。高度、两条跨环内积经局部 Lipschitz 的参数读出给出三个参数的
`O(δ)` 界。M519、M534、M535 只作显式形参使用。
-/

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM537 (hM519 : M519) (hM534 : M534) (hM535 : M535) : M537 :=
  Sphere.Work.M537.m537 hM519 hM534 hM535

end Sphere.Proofs
