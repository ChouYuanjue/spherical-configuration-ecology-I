import SphereTasks.Common

noncomputable section
open scoped RealInnerProductSpace BigOperators
open MeasureTheory
namespace Sphere.Tasks

def IntervalOK (s l h : ℤ) (x : ℝ) := (l:ℝ) ≤ s*x ∧ s*x ≤ (h:ℝ)
def outward (s l h : ℤ) : ℤ × ℤ := (l/s, -((-h)/s))

-- TASK M881 | 有向取整的乘法与有理常数 | D.2，定点算术 | - | 普通 | 用正比例尺把有理常数化为向下整除与取负后向下整除。乘法只需四个端点积的最小和最大值，按同一比例尺再向外取整。证明时同时处理负数和穿过零的输入，明确 Lean 整除与某些外部语言的截断差别。输出端点必须解释为实数包含关系，不能以机器整数运算成功代替。
def M881 : Prop := ∀ s : ℤ, 0 < s →
  (∀ a d : ℤ, 0 < d →
    IntervalOK s (a*s/d) (-((-a*s)/d)) ((a:ℝ)/d)) ∧
  ∀ (l h u v : ℤ) (x y : ℝ), IntervalOK s l h x → IntervalOK s u v y →
    let z := outward s (min (min (l*u) (l*v)) (min (h*u) (h*v)))
      (max (max (l*u) (l*v)) (max (h*u) (h*v)))
    IntervalOK s z.1 z.2 (x*y)

-- TASK M882 | 倒数和平方根端点的实数解释 | D.2，根式与倒数 | - | 普通 | 同号且不含零的区间取倒数时交换端点，正负区间均从实数单调性出发确定方向。平方根的整数候选只需非负性和平方反验，分别推出上下界，允许输入在零点取等。外部试算所用的浮点平方根不进入数学条件。与乘法模块共用一个尺度和闭端点约定。
def M882 : Prop := ∀ (s l h : ℤ) (x : ℝ), 0 < s → IntervalOK s l h x →
  ((0 < l ∨ h < 0) → (s:ℝ)^2 / h ≤ s*x⁻¹ ∧ (s:ℝ)*x⁻¹ ≤ (s:ℝ)^2 / l) ∧
  ∀ a b : ℤ, 0 ≤ l → 0 ≤ a → 0 ≤ b → a*a ≤ l*s → h*s ≤ b*b →
    IntervalOK s a b (Real.sqrt x)

def expSum (m : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (m+1), x^j / (Nat.factorial j : ℝ)

-- TASK M883 | 缩放后的指数上下界 | D.2，指数尾项 | - | 普通 | 将非负参数除以二的幂至单位区间，对首个遗漏项后的比值使用几何级数上界。允许任意非负截断阶和缩放次数，回到原区间时按非负数幂的单调性反复平方。负参数由倒数模块恢复。交付针对实指数的一致界，原程序取四十阶只是一个实例。
def M883 : Prop := ∀ m k : ℕ, ∀ x ∈ Set.Icc (0:ℝ) 1,
  (expSum m x)^(2^k : ℕ) ≤ Real.exp ((2:ℝ)^k*x) ∧
  Real.exp ((2:ℝ)^k*x) ≤ (expSum m x + 2/(Nat.factorial (m+1) : ℝ))^(2^k : ℕ)

-- TASK M884 | 有限分支中含反射归约的全域覆盖 | D.2，有限树与对称条件 | - | 普通 | 根域先覆盖所有待证点。若某节点仍含反例，只允许移到严格较低层的节点，并给出仍是反例的点。普通分割沿用原点，反射归约允许换点。以自然数归纳排除反例，兼容叶子直接检查与空的可行域。具体任务须另证反射后的约束、符号和输入仍然合法。
def M884 : Prop := ∀ (X S : Type) (D : Set X) (P : X → Prop) (R : S → Set X) (h : S → ℕ),
  (∀ x ∈ D, ∃ s, x ∈ R s) →
  (∀ s, ∀ x ∈ R s, ¬ P x → ∃ t, h t < h s ∧ ∃ y ∈ R t, ¬ P y) →
  ∀ x ∈ D, P x

-- TASK M885 | 同级分割与反射分支的组合 | D.2，单子节点的对称覆盖 | M884 | 普通 | 给每个区域一种局部证明，或者本区结论成立，或者真子区并集覆盖本区，或者经保持目标真值的映射送入更低区域。普通分支和对称分支都要严格降低高度。在反射分支只需从像点的结论推回原点，无须假设对称会逐点固定。面向下游只提供根域上的实数性质。
def M885 : Prop := ∀ (X S : Type) (D : Set X) (P : X → Prop) (R : S → Set X) (h : S → ℕ),
  (∀ x ∈ D, ∃ s, x ∈ R s) →
  (∀ s, (∀ x ∈ R s, P x) ∨
    (∃ a b, h a < h s ∧ h b < h s ∧ R s ⊆ R a ∪ R b) ∨
    (∃ t, h t < h s ∧ ∃ f : X → X, ∀ x ∈ R s, f x ∈ R t ∧ (P (f x) → P x))) →
  ∀ x ∈ D, P x

end Sphere.Tasks
