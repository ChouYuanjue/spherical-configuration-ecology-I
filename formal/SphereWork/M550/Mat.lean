import SphereWork.M550.Sat

/-!
# M550：编码点处的探针矩阵

切向量取单点的竖直方向（`e_z` 的切向投影）与方位方向。在四个高度都为 `z`、`c = s = k`
的点组 `ring8 z z z z k k` 上，三组探针矩阵都是下三角的：对内弦只看到所在点的竖直方向，
方位方向与对径点正交；远端弦 `{0,7},{3,4}`、`{0,1},{4,5}` 与 `{2,7},{3,6}` 依次由
点 0、1、2 的方位方向区分。对角元为 `±z(1 + R(z)² - z²)`、`±z(1 - z² + 2R(z)²k²)`、
`-R(z)k`、`-R(z)`、`R(z)k`，均不为零，故行列式非零。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M550
open Sphere Sphere.Tasks

/-! ## 切向量 -/

def ez : E := xyz 0 0 1
def vert (i : Fin 8) : Points 8 → Points 8 := tvec i ez
def az0 : Points 8 → Points 8 := tvec 0 (xyz 0 1 0)
def az1 : Points 8 → Points 8 := tvec 1 (xyz (-1) 1 0)
def az2 : Points 8 → Points 8 := tvec 2 (xyz 1 0 0)

def leftT : Fin 4 → Points 8 → Points 8 := ![vert 0, vert 1, vert 2, az1]
def midT : Fin 7 → Points 8 → Points 8 := ![vert 0, vert 1, vert 2, vert 3, az0, az1, az2]
def rightT : Fin 4 → Points 8 → Points 8 := ![vert 0, vert 2, az1, az2]

theorem leftT_cont : ∀ k, Continuous (leftT k) := by
  intro k; fin_cases k <;> exact tvec_cont _ _
theorem midT_cont : ∀ k, Continuous (midT k) := by
  intro k; fin_cases k <;> exact tvec_cont _ _
theorem rightT_cont : ∀ k, Continuous (rightT k) := by
  intro k; fin_cases k <;> exact tvec_cont _ _

theorem edgeD_tvec {n : ℕ} (Y : Points n) (i₀ : Fin n) (w : E) (i j : Fin n) :
    edgeD Y (tvec i₀ w Y) i j =
      (if i = i₀ then ⟪w, Y j⟫ - ⟪w, Y i⟫ * ⟪Y i, Y j⟫ else 0) +
      (if j = i₀ then ⟪Y i, w⟫ - ⟪w, Y j⟫ * ⟪Y i, Y j⟫ else 0) := by
  unfold edgeD tvec
  split_ifs <;>
    simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]

/-! ## 下三角 -/

/-- 四个高度相同的点组。 -/
def Y0 (z k : ℝ) : Points 8 := ring8 z z z z k k

theorem mid_lower (z k : ℝ) :
    (probeMat (Y0 z k) midS (fun j => midT j (Y0 z k))).IsLowerTriangular := by
  intro m j hmj
  simp only [OrderDual.toDual_lt_toDual] at hmj
  fin_cases m <;> fin_cases j <;> simp at hmj <;>
    simp [probeMat, midS, midT, sA04, sA15, sA26, sA37, sF2, sF1, sN, vert, az0, az1, az2, ez,
      edgeD_tvec, Y0, ring8, inner_xyz]

theorem left_lower (z k : ℝ) :
    (probeMat (Y0 z k) leftS (fun j => leftT j (Y0 z k))).IsLowerTriangular := by
  intro m j hmj
  simp only [OrderDual.toDual_lt_toDual] at hmj
  fin_cases m <;> fin_cases j <;> simp at hmj <;>
    simp [probeMat, leftS, leftT, sA04, sA1537, sA26, sF, vert, az1, ez,
      edgeD_tvec, Y0, ring8, inner_xyz]

theorem right_lower (z k : ℝ) :
    (probeMat (Y0 z k) rightS (fun j => rightT j (Y0 z k))).IsLowerTriangular := by
  intro m j hmj
  simp only [OrderDual.toDual_lt_toDual] at hmj
  fin_cases m <;> fin_cases j <;> simp at hmj <;>
    simp [probeMat, rightS, rightT, sA0415, sA2637, sF1, sN, vert, az1, az2, ez,
      edgeD_tvec, Y0, ring8, inner_xyz]

/-! ## 对角元与行列式 -/

theorem diag_facts {z : ℝ} (k : ℝ) (hz : 0 < z) (hz1 : z ^ 2 < 1) :
    0 < R z ∧ 0 < z * (1 - z ^ 2 + R z * R z) ∧
      0 < z * (1 - z ^ 2 + 2 * (R z * k * (R z * k))) := by
  have hr : 0 < R z := R_pos hz1
  refine ⟨hr, mul_pos hz (by nlinarith [mul_self_nonneg (R z)]),
    mul_pos hz (by nlinarith [mul_self_nonneg (R z * k)])⟩

section det
variable {z k : ℝ} (hz : 0 < z) (hz1 : z ^ 2 < 1) (hk : 0 < k)
include hz hz1 hk

theorem mid_det : (probeMat (Y0 z k) midS (fun j => midT j (Y0 z k))).det ≠ 0 := by
  rw [(mid_lower z k).det_ne_zero_iff]
  obtain ⟨hr, h1, h2⟩ := diag_facts k hz hz1
  intro i
  fin_cases i <;>
    simp [Matrix.diag, probeMat, midS, midT, sA04, sA15, sA26, sA37, sF2, sF1, sN, vert, az0,
      az1, az2, ez, edgeD_tvec, Y0, ring8, inner_xyz] <;>
    first
    | exact ⟨hr.ne', hk.ne'⟩
    | exact hr.ne'
    | (apply ne_of_gt; nlinarith)
    | (apply ne_of_lt; nlinarith)

omit hk in
theorem left_det : (probeMat (Y0 z k) leftS (fun j => leftT j (Y0 z k))).det ≠ 0 := by
  rw [(left_lower z k).det_ne_zero_iff]
  obtain ⟨hr, h1, h2⟩ := diag_facts k hz hz1
  intro i
  fin_cases i <;>
    simp [Matrix.diag, probeMat, leftS, leftT, sA04, sA1537, sA26, sF, vert, az1, ez,
      edgeD_tvec, Y0, ring8, inner_xyz] <;>
    first
    | exact hr.ne'
    | (apply ne_of_gt; nlinarith)
    | (apply ne_of_lt; nlinarith)

theorem right_det : (probeMat (Y0 z k) rightS (fun j => rightT j (Y0 z k))).det ≠ 0 := by
  rw [(right_lower z k).det_ne_zero_iff]
  obtain ⟨hr, h1, h2⟩ := diag_facts k hz hz1
  intro i
  fin_cases i <;>
    simp [Matrix.diag, probeMat, rightS, rightT, sA0415, sA2637, sF1, sN, vert, az1, az2, ez,
      edgeD_tvec, Y0, ring8, inner_xyz] <;>
    first
    | exact ⟨hr.ne', hk.ne'⟩
    | exact hr.ne'
    | (apply ne_of_gt; nlinarith)

end det

/-! ## 编码点附近 -/

/-- 编码点：四个高度都为 `√q`，`θ = π/4`。 -/
def X0 : Points 8 := Y0 (Real.sqrt codeQ) (Real.sqrt 2 / 2)

theorem X0_eq : X0 = ring8 (hA base) (hB base) (hH base) (hE base) (hC base) (hS base) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := base_vals
  rw [e1, e2, e3, e4, e5, e6]; rfl

theorem X0_facts : 0 < Real.sqrt codeQ ∧ Real.sqrt codeQ ^ 2 < 1 ∧ 0 < Real.sqrt 2 / 2 := by
  refine ⟨sqrt_q_pos, ?_, by positivity⟩
  rw [sq_sqrt_q]; linarith [q_bounds.2]

theorem mid_near : ∀ᶠ Y in 𝓝 X0, (probeMat Y midS (fun j => midT j Y)).det ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := X0_facts
  exact (probeMat_det_cont midS midT midT_cont).continuousAt.eventually_ne (mid_det h1 h2 h3)

theorem left_near : ∀ᶠ Y in 𝓝 X0, (probeMat Y leftS (fun j => leftT j Y)).det ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := X0_facts
  exact (probeMat_det_cont leftS leftT leftT_cont).continuousAt.eventually_ne
    (left_det (k := Real.sqrt 2 / 2) h1 h2)

theorem right_near : ∀ᶠ Y in 𝓝 X0, (probeMat Y rightS (fun j => rightT j Y)).det ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := X0_facts
  exact (probeMat_det_cont rightS rightT rightT_cont).continuousAt.eventually_ne
    (right_det h1 h2 h3)

end Sphere.Work.M550
