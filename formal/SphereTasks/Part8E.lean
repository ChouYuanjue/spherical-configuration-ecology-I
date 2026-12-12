import SphereTasks.Part8AB

noncomputable section
open MeasureTheory
namespace Sphere.Tasks

-- TASK M829 | 跨越阈值的混合谱积分判据 | A.3，推论 A.2 后 | M201,M202 | 普通 | 从最大边中单独取出一条，其余边的和用质心平方非负估计。对余下各边应用 Jensen 不等式，再由导数递增性把选定边的内积降到给定阈值。对正谱逐项积分并利用指数平移恒等式，把所得严格差与参考构型的归一化能量比较。此处仅保证充分性，不要求所有支点都超过同一指数。
def M829 : Prop := ∀ (n : ℕ) (X Y : Points n) (r : ℝ) μ,
  3 ≤ n → Configuration X → Configuration Y → 0 < r → r < 1 →
  r ≤ maxDot X → PosMeasure μ →
  let p := (Nat.choose n 2 : ℝ)
  let u := (-(n:ℝ)/2-r)/(p-1)
  let R := fun s => Energy (dot (fun t => expPot s (t-r))) Y
  let d := fun s => expPot s r * (1 + (p-1)*expPot s (u-r) - R s)
  (∫ s, d s ∂μ) = marginA Y r (Laplace μ) ∧
  (0 < (∫ s, d s ∂μ) → Energy (dot (Laplace μ)) Y < Energy (dot (Laplace μ)) X)

-- TASK M830 | 闭区间测试函数及三阶导数的最小值 | B.1，定理 B.1 | M811,M814 | 普通 | 在两个端点以三阶 Taylor 多项式衔接三次连续可微延拓。闭区间具有唯一微分性质，故区间内三阶导数与延拓一致。用紧性取到最小值，再代入弧上的比较。零点的二阶导数取右侧导数，只需参数弧在零点的右邻域上取值合法。最后还需核对三阶矩差本身的二阶导数严格正。
def M830 : Prop := ∀ f : ℝ → ℝ,
  let I := Set.Icc (-1 : ℝ) 1
  let g := iteratedDerivWithin 3 f I
  ContDiffOn ℝ 3 f I → (∀ t ∈ I, 0 < g t) →
    ∃ z ∈ I, (∀ t ∈ I, g z ≤ g t) ∧
      (∀ v, arcRange v → 0 < v →
        let b := g z / 6 * (moment (designArc v) 3 - moment (designArc 0) 3)
        0 < b ∧ b ≤ Energy (dot f) (designArc v) - Energy (dot f) (designArc 0)) ∧
      0 < iteratedDerivWithin 2 (fun v => moment (designArc v) 3) (Set.Ici 0) 0 ∧
      0 < iteratedDerivWithin 2 (fun v => Energy (dot f) (designArc v)) (Set.Ici 0) 0

end Sphere.Tasks
