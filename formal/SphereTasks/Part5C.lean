import SphereTasks.Part5

noncomputable section
namespace Sphere.Tasks

def bestRieszHeight (p h : ℝ) : Prop :=
  h ∈ Set.Ioo (0 : ℝ) 1 ∧ Configuration (antiprism h) ∧
    ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      Energy (dot (rieszNormal p)) (antiprism h) ≤ Energy (dot (rieszNormal p)) (antiprism z)

-- TASK M592 | 幂律势与对数势在反棱柱族内的最低高度 | 8.9 | - | 普通 | 先写出四类内积与其重数，它们都是平方高度的仿射函数。核对数势与正参数归一化幂势的导数均正且严格递增，故能量对平方高度严格凸。验证左端的一侧导数为负、右端趋于碰撞，得开区间内唯一极小点。此步只比较同族，不使用全空间结论。
def M592 : Prop := ∀ p : ℝ, 0 ≤ p → ∃! h, bestRieszHeight p h

-- TASK M593 | 八点对数势的全局比较与刚性 | 8.9，对数端点 | - | 普通 | 处理端点参数的文献输入。平方弦长是二倍的一减内积，因此负对数弦长和题面核在正比例及常数调整后相同。对互异八点给出总体比较，检查等号构型的标号和镜像。此处不可通过直接对正参数作零代入来继承其等号分类。
def M593 : Prop := ∀ h, bestRieszHeight 0 h → ∀ X : Points 8, Configuration X →
  Energy (dot (rieszNormal 0)) (antiprism h) ≤ Energy (dot (rieszNormal 0)) X ∧
  (Energy (dot (rieszNormal 0)) (antiprism h) = Energy (dot (rieszNormal 0)) X →
    shape X = shape (antiprism h))

-- TASK M594 | 八点正 Riesz 指数的全局能量下界 | 8.9，正参数 | - | 普通 | 在弦长指数二倍于参数的约定下给出文献中非严格比较的形式证明。先把每一项归一化，再把全体无序边的共同常数消去。论域是任意正实参数和互异八点，不得附加中心化、最大边限制或固定点群。只需不等式，取等后恢复构型另行处理。
def M594 : Prop := ∀ p h, 0 < p → bestRieszHeight p h → ∀ X : Points 8, Configuration X →
  Energy (dot (rieszNormal p)) (antiprism h) ≤ Energy (dot (rieszNormal p)) X

-- TASK M595 | 八点正 Riesz 指数的等号构型 | 8.9，正参数等号 | M594,M101 | 普通 | 以全局比较为输入。能量相等时先获得全局最低性，再核对文献中等号条件对点集的约束和刚性。以同一个标号验证所有内积，再用 Gram 判据转回全等类。不允许从族内的高度唯一性直接推出全空间的构型唯一性。
def M595 : Prop := ∀ p h, 0 < p → bestRieszHeight p h → ∀ X : Points 8, Configuration X →
  Energy (dot (rieszNormal p)) (antiprism h) = Energy (dot (rieszNormal p)) X →
    shape X = shape (antiprism h)

end Sphere.Tasks
