import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part8AB
import SphereWork.M802.Cube

/-!
# M802 内部平衡补集与立方体的不稳定性

把正四面体 `A` 归一到标架 `e_j = (√3/4) ∑ η_ij A_i`。M801 把补集点限制为六个轴端 `±e_j`
和四个反顶点 `-A_l`。驻点条件给出每个顶点所受的力沿径向；在顶点处取两个切向量，
得到关于各候选点重数的线性方程：四行平均后三轴占用数相同，比较不同符号行得 `u = 0`。
补集三点时无解；补集四点时只能取全部反顶点，即立方体。立方体两层正方形相对转动时，
能量的二阶导数为 `4((2/3)(g(-1) - g(1/3)) + (8/9) g'(-1/3))`，由 `g'` 严格凸知其为负。
-/

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Work.M802

theorem verifiedM802 (hM801 : M801) (_hM126 : M126) (hM201 : M201) (hM202 : M202) : M802 := by
  intro f hf
  refine ⟨?_, ?_, part_c hM201 hM202 f hf⟩
  · rintro X hc hst ⟨A, hA, hsub, hrad⟩
    exact (block_counts hM801 hM201 hM202 hf hc hst hA hsub hrad).1 rfl
  · intro X hc hst hb
    exact eight_cube hM801 hM201 hM202 hf hc hst hb

end Sphere.Proofs
