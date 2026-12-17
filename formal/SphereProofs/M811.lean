import SphereTasks.Part1A
import SphereTasks.Part3
import SphereTasks.Part8AB
import SphereWork.M811.Frame

/-!
# M811 单固定点七点二设计的全部参数

第二部分：设计弧的投影严格落在单位圆盘内，七点两两不同，三对投影的和与二阶矩
给出二设计条件。第三部分：`v = 0` 时设计弧与 `reference7` 只差交换后两对的标号。
第一部分的反向由二设计在全等下不变得到；正向在镜面法向、唯一固定点及其叉积组成的
标架中，把二设计条件化为三组水平投影的方程，标准化后三点在单位圆上相差三分之一圈，
经循环重标号与反射对齐到设计弧，内积表相同，由 M101 得到全等。
-/

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Work.M811

theorem verifiedM811 (hM101 : M101) (_hM320 : M320) : M811 := by
  refine ⟨?_, fun v _ => ⟨arc_config v, arc_design v⟩, arc_zero⟩
  rintro X hc ⟨u, hm, hfix⟩
  exact ⟨fun hd => forward hM101 hc hm hfix hd,
    fun ⟨v, _, hs⟩ => design_of_shape (arc_design v) hs⟩

end Sphere.Proofs
