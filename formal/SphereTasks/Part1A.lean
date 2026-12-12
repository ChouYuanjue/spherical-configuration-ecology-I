import SphereTasks.Common

noncomputable section
open scoped RealInnerProductSpace BigOperators
open MeasureTheory
namespace Sphere.Tasks

-- TASK M101 | Gram 矩阵与全等 | 2.1、2.3 | - | 普通 | 内积表是后文比较全等类和计算轨道的共同依据。先在列向量的线性张成空间上定义线性等距映射，用线性组合的平方范数证明它良定义，再把正交基补到三维。两组点必须共用一个置换，允许反射和秩不足三的情况。最后应用 shape_eq_iff，不能事先要求列线性无关。
def M101 : Prop := ∀ (n : ℕ) (X Y : Points n),
  (shape X = shape Y ↔ ∃ σ : Equiv.Perm (Fin n),
    ∀ i j, ⟪X i,X j⟫ = ⟪Y (σ i),Y (σ j)⟫) ∧
  (∀ σ : Equiv.Perm (Fin n), (∀ i j, ⟪X i,X j⟫ = ⟪Y (σ i),Y (σ j)⟫) →
    ∃ Q : O, ∀ i, X i = Q (Y (σ i)))

-- TASK M102 | 完整群及轨道在全等下不变 | 2.1、6.8 | - | 普通 | 以决定全等关系的同一个正交变换共轭全群，核对两个方向的点集保持性，再把轨道代表逐个送到像点。证明轨道基数不变和覆盖唯一性，特别处理列表中数值重复的项。对满秩情形另证两个相同顶点置换所对应的正交变换必相同，这给出忠实作用。
def M102 : Prop :=
  (∀ (n : ℕ) (X Y : Points n), shape X = shape Y →
    ∀ G L, HasType X G L ↔ HasType Y G L) ∧
  (∀ (n : ℕ) (X : Points n), FullRank X → ∀ A B : O, (∀ i, A (X i) = B (X i)) → A = B)

-- TASK M103 | 一般球面构型空间的维数界 | 2.1、11.1 | - | 普通 | 任取一对不平行的点，把第一点归到北极并把第二点的水平投影归到固定经线。这两个点只余一个参数，其余每点取两个球面坐标。由有限种标号和可数个避开坐标奇点的紧参数片覆盖，结合 shape_dist_le_iff 的距离界和 Lipschitz 像的维数上界。三点以上的互异条件保证存在所选点对。
def M103 : Prop := ∀ n : ℕ, 3 ≤ n →
  dimH (Shapes (fun _ : Points n => True)) ≤ ((2*n-3 : ℕ) : ENNReal)

-- TASK M104 | 单反射点群的固定点和唯一镜面 | 2.1、11.1 | M102 | 普通 | 把标准竖直反射共轭回给定构型，求法向量。将轨道大小为一与在给定镜面内逐点等同，用每个点的代表索引唯一性计算固定点数。若又有垂直反射，其在第一法向量和第二法向量上的作用都可显式计算，因而不同于原反射和恒等映射，得到矛盾。
def M104 : Prop := SingleMirrorGeometry

-- TASK M105 | 八点的半转与完整群判别 | 2.1、11.1 | M102 | 普通 | 在五种标准群中显式选取半转，将轴变换回来。区分同阶的 D₂ 和 C₂ᵥ 时比较保向性或反射的有无，其余群用元素数或元素阶区分。另需证明三维半转不可能为恒等。推出完整群恰为 C₂ᵥ 时，给定五行析取必选择四二二这一行。不得假设八点无平凡群。
def M105 : Prop := EightGeometry

-- TASK M106 | 五边形双锥的孤立性 | 6.8、11.1 | M102 | 普通 | 固定五重轴，分析两点轨道和五点轨道在五重转动下的周期。两点只能为轴两端，五点形成同一纬线的正五边形，水平反射迫使高度为零。用绕轴转动消去相位，得每个这样的构型都与 bipyramid 全等。由单点集的维数和相对拓扑给出该行上界及孤立性，出现性另证。
def M106 : Prop :=
  (∀ X : Points 7, Configuration X → HasType X D5h [2,5] → shape X = shape bipyramid) ∧
  UpperDim 7 D5h [2,5] 0 ∧ IsolatedD5h

-- TASK M107 | 单镜面与半转的参数上界 | 6.8，轴与镜面 | M102 | 普通 | 单镜面情形用镜面上各点的角和每一镜像对的两个自由参数，再去掉共同转角。半转情形先把轴固定，再用一对轴外点的方位消去共同旋转。把不同配对、符号、轴上点选择分成有限种。按紧子图估计参数化到形状空间的 Lipschitz 常数。上界不允许使用驻点或能量信息。
def M107 : Prop :=
  UpperDim 7 Cs [1,1,1,2,2] 6 ∧ UpperDim 7 C2 [1,2,2,2] 5 ∧
  UpperDim 8 C2 [2,2,2,2] 7 ∧ UpperDim 7 Cs [1,2,2,2] 6 ∧
  UpperDim 8 Cs [1,1,2,2,2] 7 ∧ UpperDim 8 Cs [1,1,1,1,2,2] 7

-- TASK M108 | 两个垂直镜面和二面体旋转的维数 | 6.8，低阶点群 | M102 | 普通 | 在标准坐标中分别枚举稳定子。C₂ᵥ 的单点在轴上，二点轨道有一个高度参数，四点轨道有两个参数。D₂ 每个四点轨道只需一个球面代表。D₂d 的四点轨道有非平凡稳定子，代表在镜面大圆或轴端。把有限并和紧子图上的维数估计写全，不要求轨道处在一般位置。
def M108 : Prop :=
  UpperDim 7 C2v [1,2,4] 3 ∧ UpperDim 8 C2v [4,2,2] 4 ∧
  UpperDim 8 D2 [4,4] 4 ∧ UpperDim 8 D2d [4,4] 2 ∧ UpperDim 8 C2v [2,2,2,2] 4

-- TASK M109 | 高阶轴对称构型的维数 | 6.8，高阶点群 | M102 | 普通 | C₃ᵥ 的单点为极点，两个三点轨道均有反射稳定子，各在有限条经线上取一个纬度。D₄d 的八点轨道由十六元群作用产生，其代表被某个非恒等变换固定。逐类检查固定空间至多为二维，球面交集至多一维。最后用闭弧参数和形状映射的距离界得到两个上界。
def M109 : Prop := UpperDim 7 C3v [1,3,3] 2 ∧ UpperDim 8 D4d [8] 1

-- TASK M110 | 定点置换与同类型局部截面 | 7.1，完整点群 | M101,M102 | 普通 | 先用有限个非零的 Gram 差给出统一邻域，使邻近构型的稳定置换群包含于原稳定置换群。满秩时，稳定置换和点群元素一一对应，同类型保证阶相同。最后给出同类型近点的反向包含。该命题只谈标号置换，后续在等变截面中再将它换为固定子空间条件。
def M110 : Prop := ∀ (n : ℕ) (X : Points n) G L,
  Configuration X → FullRank X → HasType X G L →
  ∃ ε : ℝ, 0 < ε ∧ ∀ Y : Points n, Configuration Y → FullRank Y →
    HasType Y G L → dist X Y < ε → ∀ σ : Equiv.Perm (Fin n),
    (∀ i j, ⟪Y (σ i),Y (σ j)⟫ = ⟪Y i,Y j⟫) ↔
    (∀ i j, ⟪X (σ i),X (σ j)⟫ = ⟪X i,X j⟫)

end Sphere.Tasks
