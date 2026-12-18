import SphereTasks.Part5
import SphereTasks.Part6
import SphereWork.M618.Gauge

/-!
## M618　半转支的十二种内积与五个独立方向

* Gap、Align、Gauge：用能量上界排除碰撞，借 M606 定位到双锥附近。
  将半转固定点标为 2，再绕该轴转动，使逆立体投影与旋转方向正交。
  Slice、Stereo 把切向量写成正弦临界模和稳定分量之和，必要时反射取非负半径。
* Implicit、Hessian、Recovery：M612 给出的逐参数邻域可能大小不一。
  先用解析延拓在共同邻域恢复稳定驻点方程，再由 M610 的正定性得到局部唯一性。
  半转群不含双锥的五阶旋转，故半径严格为正。
* Ray、Edges、Distinct：按原点内积、跨极边一阶导数和 M615 的赤道二阶导数
  逐层分离代表边。Separation 用罗尔定理保证对参数和半径一致成立。
* Orbits、Rank：十二条代表边覆盖全部无序边。每对点保留一个三维速度，
  施加三个切向约束与一个轴向力矩约束，用 M503 得到分组秩下界。

本题保留六个原始输入。对 M102 和 M615 中辅助论证的改编见对应文件的来源说明。
-/

namespace Sphere.Proofs
open Sphere.Tasks M618Work

theorem verifiedM618 (hM615 : M615) (hM617 : M617) (hM503 : M503) (hM606 : M606)
    (hM612 : M612) (hM610 : M610) : M618 := by
  obtain ⟨W,hw⟩ := exists_reduced hM606 hM610 hM612
  have hc := hM606.2.1.1
  exact from_slice hM615 hM617 hM503 hM606 hw
    (slice_cover hc (aligned_cover hc)) (recover hw hM606 hM610)

end Sphere.Proofs
