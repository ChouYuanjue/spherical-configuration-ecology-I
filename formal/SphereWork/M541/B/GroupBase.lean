import SphereWork.M541.B.Basic

/-!
# M541（B）：完整群计算的公共部分

对满足数值界 `Good` 的 `ring8 a b h e c s`：点两两不同；保持点集的正交变换诱导下标置换，
保持内积表。用于识别竖轴的是对径边 `{0, 4}`：`a` 严格大于 `b, h, e` 时其内积 `2a² - 1`
不被其余点对取到（右端另有 `{1, 5}`），再按高度确定其余点。
线性等距的构造与按基向量展开的写法改编自已合并的 M805 证明。
本文件复制自本人已合并的 `SphereWork/M538/` 同名文件（PR #820）。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M541.B
open Sphere Sphere.Tasks

/-! ## 数值界 -/

/-- 曲线点附近成立的数值界。 -/
structure Good (a b h e c s : ℝ) : Prop where
  pa : 0 < a
  pb : 0 < b
  ph : 0 < h
  pe : 0 < e
  ua : a ^ 2 < 1 / 3
  ub : b ^ 2 < 1 / 3
  uh : h ^ 2 < 1 / 3
  ue : e ^ 2 < 1 / 3
  la : 0.19 < a ^ 2
  lb : 0.19 < b ^ 2
  lh : 0.19 < h ^ 2
  le : 0.19 < e ^ 2
  pc : 0 < c
  ps : 0 < s
  cs : c ^ 2 + s ^ 2 = 1
  q1 : -0.3 < Qp a b c
  q2 : -0.3 < Qp a e s
  q3 : -0.3 < Qp h b s
  q4 : -0.3 < Qp h e c
  m1 : Qm a b c < -0.65
  m2 : Qm a e s < -0.65
  m3 : Qm h b s < -0.65
  m4 : Qm h e c < -0.65

section good
variable {a b h e c s : ℝ}

theorem Good.sa (hG : Good a b h e c s) : a ^ 2 ≤ 1 := by linarith [hG.ua]
theorem Good.sb (hG : Good a b h e c s) : b ^ 2 ≤ 1 := by linarith [hG.ub]
theorem Good.sh (hG : Good a b h e c s) : h ^ 2 ≤ 1 := by linarith [hG.uh]
theorem Good.se (hG : Good a b h e c s) : e ^ 2 ≤ 1 := by linarith [hG.ue]

theorem Good.Ra (hG : Good a b h e c s) : 0 < R a := R_pos (by linarith [hG.ua])
theorem Good.Rb (hG : Good a b h e c s) : 0 < R b := R_pos (by linarith [hG.ub])
theorem Good.Rh (hG : Good a b h e c s) : 0 < R h := R_pos (by linarith [hG.uh])
theorem Good.Re (hG : Good a b h e c s) : 0 < R e := R_pos (by linarith [hG.ue])

theorem Good.ip (hG : Good a b h e c s) (i j : Fin 8) :
    ⟪ring8 a b h e c s i, ring8 a b h e c s j⟫ = tab a b h e c s i j :=
  ip_ring8 hG.sa hG.sb hG.sh hG.se hG.cs i j

theorem Good.norm (hG : Good a b h e c s) (i : Fin 8) : ‖ring8 a b h e c s i‖ = 1 :=
  ring8_norm hG.sa hG.sb hG.sh hG.se hG.cs i

theorem R_le_one (t : ℝ) : R t ≤ 1 := by
  unfold R
  rw [Real.sqrt_le_one]
  nlinarith [sq_nonneg t]

theorem Good.c_le (hG : Good a b h e c s) : c ≤ 1 := by nlinarith [hG.cs, sq_nonneg s]
theorem Good.s_le (hG : Good a b h e c s) : s ≤ 1 := by nlinarith [hG.cs, sq_nonneg c]

theorem Qp_lt_one {i j c : ℝ} (hi : 0 < i) (hj : 0 < j) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    Qp i j c < 1 := by
  unfold Qp
  have h1 := R_le_one i
  have h2 := R_le_one j
  have h3 := R_nonneg i
  have h4 := R_nonneg j
  have : R i * R j * c ≤ 1 := by
    calc R i * R j * c ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  nlinarith [mul_pos hi hj]

/-- 非对角内积都严格小于一。 -/
theorem Good.tab_lt (hG : Good a b h e c s) {i j : Fin 8} (hij : i ≠ j) :
    tab a b h e c s i j < 1 := by
  have := hG.pa; have := hG.pb; have := hG.ph; have := hG.pe
  have := hG.ua; have := hG.ub; have := hG.uh; have := hG.ue
  have qa := Qp_lt_one hG.pa hG.pb hG.pc.le hG.c_le
  have qb := Qp_lt_one hG.pa hG.pe hG.ps.le hG.s_le
  have qc := Qp_lt_one hG.ph hG.pb hG.ps.le hG.s_le
  have qd := Qp_lt_one hG.ph hG.pe hG.pc.le hG.c_le
  have mah : a * h < 1 := by nlinarith
  have mbe : b * e < 1 := by nlinarith
  have m1 := hG.m1; have m2 := hG.m2; have m3 := hG.m3; have m4 := hG.m4
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hij | (simp only [tab]; simp; linarith)

theorem Good.injective (hG : Good a b h e c s) : Function.Injective (ring8 a b h e c s) := by
  intro i j hij
  by_contra hne
  have h1 := hG.ip i j
  rw [hij, real_inner_self_eq_norm_sq, hG.norm j] at h1
  have := hG.tab_lt hne
  linarith

theorem Good.config (hG : Good a b h e c s) : Configuration (ring8 a b h e c s) :=
  ⟨hG.injective, hG.norm⟩

end good

/-! ## 线性等距 -/

theorem xyz_ext {x y z x' y' z' : ℝ} (h0 : x = x') (h1 : y = y') (h2 : z = z') :
    xyz x y z = xyz x' y' z' := by
  subst h0 h1 h2; rfl

def mkO (L : E →ₗ[ℝ] E) (hL : ∀ p, ‖L p‖ = ‖p‖) : O :=
  (LinearIsometry.mk L hL).toLinearIsometryEquiv rfl

theorem mkO_coe (L : E →ₗ[ℝ] E) (hL : ∀ p, ‖L p‖ = ‖p‖) : (mkO L hL : E → E) = L := rfl

theorem norm_of_sq {p q : E} (h : ⟪p, p⟫ = ⟪q, q⟫) : ‖p‖ = ‖q‖ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg p, norm_nonneg q, sq_nonneg (‖p‖ - ‖q‖), sq_nonneg (‖p‖ + ‖q‖)]

/-- 坐标翻转 `diag(e, d, 1)`。 -/
def diagFun (e d : ℝ) : E → E := fun p => xyz (e * p 0) (d * p 1) (p 2)
/-- 绕水平轴的半转：`θ` 的余弦、正弦为 `c, s`，轴在 `θ/2` 方向。 -/
def hturnFun (c s : ℝ) : E → E := fun p => xyz (c * p 0 + s * p 1) (s * p 0 - c * p 1) (-p 2)
/-- 绕竖轴的旋转。 -/
def rotFun (c s : ℝ) : E → E := fun p => xyz (c * p 0 - s * p 1) (s * p 0 + c * p 1) (p 2)

def diagLM (e d : ℝ) : E →ₗ[ℝ] E where
  toFun := diagFun e d
  map_add' p q := by ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring

def hturnLM (c s : ℝ) : E →ₗ[ℝ] E where
  toFun := hturnFun c s
  map_add' p q := by ext k; fin_cases k <;> simp [hturnFun, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [hturnFun, xyz] <;> ring

def rotLM (c s : ℝ) : E →ₗ[ℝ] E where
  toFun := rotFun c s
  map_add' p q := by ext k; fin_cases k <;> simp [rotFun, xyz] <;> ring
  map_smul' r p := by ext k; fin_cases k <;> simp [rotFun, xyz] <;> ring

theorem sign_sq {e : ℝ} (he : Sign e) : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num

theorem diagLM_norm {e d : ℝ} (he : Sign e) (hd : Sign d) (p : E) : ‖diagLM e d p‖ = ‖p‖ := by
  apply norm_of_sq
  conv_rhs => rw [xyz_eta p]
  change ⟪xyz (e * p 0) (d * p 1) (p 2), xyz (e * p 0) (d * p 1) (p 2)⟫ = _
  rw [inner_xyz, inner_xyz]
  linear_combination (p 0 * p 0) * sign_sq he + (p 1 * p 1) * sign_sq hd

theorem hturnLM_norm {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (p : E) : ‖hturnLM c s p‖ = ‖p‖ := by
  apply norm_of_sq
  conv_rhs => rw [xyz_eta p]
  change ⟪xyz (c * p 0 + s * p 1) (s * p 0 - c * p 1) (-p 2),
    xyz (c * p 0 + s * p 1) (s * p 0 - c * p 1) (-p 2)⟫ = _
  rw [inner_xyz, inner_xyz]
  linear_combination (p 0 * p 0 + p 1 * p 1) * hcs

theorem rotLM_norm {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (p : E) : ‖rotLM c s p‖ = ‖p‖ := by
  apply norm_of_sq
  conv_rhs => rw [xyz_eta p]
  change ⟪xyz (c * p 0 - s * p 1) (s * p 0 + c * p 1) (p 2),
    xyz (c * p 0 - s * p 1) (s * p 0 + c * p 1) (p 2)⟫ = _
  rw [inner_xyz, inner_xyz]
  linear_combination (p 0 * p 0 + p 1 * p 1) * hcs

def diagO {e d : ℝ} (he : Sign e) (hd : Sign d) : O := mkO (diagLM e d) (diagLM_norm he hd)
def hturnO {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : O := mkO (hturnLM c s) (hturnLM_norm hcs)
def rotO {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : O := mkO (rotLM c s) (rotLM_norm hcs)

theorem diagO_coe {e d : ℝ} (he : Sign e) (hd : Sign d) : (diagO he hd : E → E) = diagFun e d :=
  rfl
theorem hturnO_coe {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : (hturnO hcs : E → E) = hturnFun c s :=
  rfl
theorem rotO_coe {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : (rotO hcs : E → E) = rotFun c s := rfl

/-! ## 保持点集的变换 -/

/-- 由下标置换给出的保持。 -/
theorem preserves_of_perm {X : Points 8} (g : E → E) (π : Equiv.Perm (Fin 8))
    (hg : ∀ i, g (X i) = X (π i)) : Preserves X g := by
  ext x
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨π i, (hg i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨X (π.symm i), ⟨π.symm i, rfl⟩, by rw [hg, Equiv.apply_symm_apply]⟩

theorem perm_of_preserves {X : Points 8} (hX : Function.Injective X) (U : O)
    (hp : Preserves X U) : ∃ σ : Equiv.Perm (Fin 8), ∀ i, U (X i) = X (σ i) := by
  have hmem (i : Fin 8) : ∃ j, X j = U (X i) := by
    have : U (X i) ∈ Set.range X := by rw [← hp]; exact ⟨X i, ⟨i, rfl⟩, rfl⟩
    exact this
  choose f hf using hmem
  have hinj : Function.Injective f := by
    intro i j hij
    have : U (X i) = U (X j) := by rw [← hf, ← hf, hij]
    exact hX (U.injective this)
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj), fun i => (hf i).symm⟩

theorem height_map (U : O) (hU : U (xyz 0 0 1) = xyz 0 0 1) (p : E) : (U p) 2 = p 2 := by
  have h := U.inner_map_map p (xyz 0 0 1)
  rw [hU, ip, ip] at h
  simp only [xyz_apply0, xyz_apply1, xyz_apply2] at h
  linarith

theorem lin_ext (U : O) (a b c : E) (h1 : U (xyz 1 0 0) = a) (h2 : U (xyz 0 1 0) = b)
    (h3 : U (xyz 0 0 1) = c) (p : E) : U p = p 0 • a + p 1 • b + p 2 • c := by
  have hdec : xyz (p 0) (p 1) (p 2) = p 0 • xyz 1 0 0 + p 1 • xyz 0 1 0 + p 2 • xyz 0 0 1 := by
    ext k; fin_cases k <;> simp [xyz]
  conv_lhs => rw [xyz_eta p, hdec]
  rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]

/-- 竖轴不动、两水平基向量各自变号时的映射。 -/
theorem eq_diag (U : O) (e d : ℝ) (h3 : U (xyz 0 0 1) = xyz 0 0 1)
    (h1 : U (xyz 1 0 0) = xyz e 0 0) (h2 : U (xyz 0 1 0) = xyz 0 d 0) :
    (U : E → E) = diagFun e d := by
  funext p
  rw [lin_ext U _ _ _ h1 h2 h3 p]
  ext k; fin_cases k <;> simp [diagFun, xyz] <;> ring

end Sphere.Work.M541.B
