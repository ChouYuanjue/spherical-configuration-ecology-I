import SphereTasks.Part6

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Tasks

/-!
正文 9.2.1 的七点库仑势文献输入，依 Tran 公开工程的最小内积分区拆分。
https://github.com/huwngtran/thomson-n7-lean/tree/25f2fa53119273458cfbb3c4230904bffdd61e53
分支及证明位置见 info/THEOREM_MAP.md 和 paper/PAPER.md 第 5–7 节。
下列行号均指该提交的 formal/lean/ThomsonN7/Solution.lean。
原工程使用 Lean v4.34.1，复核办法见其 REPRODUCE.md。论文所附逆平方
证书无法核验这里的库仑势。三个题面均使用本项目的点序、内积核和全等类。
-/

-- TASK M636 | 库仑势在所有边内积不小于负十分之九时的严格界 | 9.2.1，Tran 工程第 5 节 | - | 大数值 | 核对 Tran 的 Solution.lean 第 10495 行 Case1.case1_margin 与三点正定核证书。将外部题面中先列赤道点的双锥重排为本项目的两极在前。由单位长度及互异性把弦长倒数化为指数为一的内积核，核对无序边只计一次。对每条边都满足下界的构型给出严格能量比较，不要求移植原证书给出的具体裕量。
def M636 : Prop :=
  ∀ X : Points 7, Configuration X → (∀ t ∈ InnerValues X, -9/10 ≤ t) →
    Energy (dot (rieszFamily 1)) bipyramid < Energy (dot (rieszFamily 1)) X

-- TASK M637 | 库仑势最小内积的五个中间区间 | 9.2.1，Tran 工程第 6、7.1 节 | - | 大数值 | 核对 Tran 的 Solution.lean 第 17863 行 Final.hslab 与第 12750 行 slabSpec_sound。先在二十一条边中选出达到最小内积的一条边，允许并列，按该边两端与其余五点分组。用负百分之九十九、九十八、九十六、九十四、九十三、九十这六个分点覆盖闭区间。各组核证书与单边下界合用后，交付按本项目双锥点序与势函数书写的严格比较。
def M637 : Prop :=
  ∀ X : Points 7, Configuration X → (∀ t ∈ InnerValues X, -99/100 ≤ t) →
    (∃ t ∈ InnerValues X, t ≤ -9/10) →
    Energy (dot (rieszFamily 1)) bipyramid < Energy (dot (rieszFamily 1)) X

-- TASK M638 | 库仑势近对跖区域的定位和局部唯一性 | 9.2.1，Tran 工程第 7.2 节 | - | 大数值 | 先验证本项目双锥合法。任取最小内积边作为第一组。核对 Tran 的 Solution.lean 第 17873 行 Final.hcap 和第 12729 行 capSpec_sound。若能量不高于双锥，用各类边的非负余量控制内积误差，再确定五边形的标号。最后通过正交对齐与第 9059 行的局部极小性证明非严格比较和取等全等。近对跖证书单独给出的下界略低于双锥能量，须补足上述解析步骤。
def M638 : Prop :=
  Configuration bipyramid ∧
  ∀ X : Points 7, Configuration X → (∃ t ∈ InnerValues X, t ≤ -99/100) →
    Energy (dot (rieszFamily 1)) bipyramid ≤ Energy (dot (rieszFamily 1)) X ∧
    (Energy (dot (rieszFamily 1)) X = Energy (dot (rieszFamily 1)) bipyramid →
      shape X = shape bipyramid)

end Sphere.Tasks
