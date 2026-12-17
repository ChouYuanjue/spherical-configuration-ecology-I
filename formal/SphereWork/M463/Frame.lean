import SphereTasks.Part4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# M463 的群论部分

保向部分恰为绕竖直轴的半转 `hz` 时，每个保持点集的正交变换都与 `hz` 交换，
因此保持竖直轴和水平面。按行列式写出水平块与竖直分量，得到完整群的三种形式。
本文件还给出正交变换下完整群与轨道表的搬运。

行列式、共轭、轨道表搬运以及水平旋转 `rotZ` 的写法改写自基线 e134132 中已合并的
`SphereProofs/M465.lean`（同属本项目，CC BY-NC 4.0），这里重新陈述，不依赖该文件。
-/

noncomputable section
open scoped RealInnerProductSpace
open Real

namespace Sphere.Work.M463
open Sphere Sphere.Tasks

variable {n : ℕ}

/-! ## 行列式与共轭 -/

/-- 正交变换的行列式。 -/
def D (U : O) : ℝ := LinearMap.det U.toLinearEquiv.toLinearMap

theorem det_sign (U : O) : D U = 1 ∨ D U = -1 := by
  let b := EuclideanSpace.basisFun (ι := Fin 3) (𝕜 := ℝ)
  have h := b.det_to_matrix_orthonormalBasis_real (b.map U)
  have eq : b.toBasis.det (b.map U) = D U := by
    change b.toBasis.det (U.toLinearEquiv.toLinearMap ∘ b.toBasis) = _
    rw [b.toBasis.det_comp, b.toBasis.det_self, mul_one]
    rfl
  rwa [eq] at h

theorem d_mul (U V : O) : D (U * V) = D U * D V :=
  LinearMap.det_comp U.toLinearEquiv.toLinearMap V.toLinearEquiv.toLinearMap

theorem d_symm (U : O) : D U.symm = D U := by
  have eq : U * U.symm = 1 := by
    apply LinearIsometryEquiv.ext; intro x; exact U.apply_symm_apply x
  have h := congrArg D eq
  rw [show D 1 = 1 from LinearMap.det_id] at h
  rcases det_sign U with e | e <;> rw [d_mul, e] at h <;> linarith

theorem pres_mul {X : Points n} (U V : O) (hu : Preserves X U) (hv : Preserves X V) :
    Preserves X (U * V) := by
  change (fun x => U (V x)) '' Set.range X = _
  rw [← Set.image_image (U : E → E) (V : E → E) (Set.range X), hv, hu]

theorem pres_symm {X : Points n} (U : O) (hu : Preserves X U) : Preserves X U.symm := by
  calc
    U.symm '' Set.range X = U.symm '' (U '' Set.range X) :=
      congrArg (fun s => U.symm '' s) hu.symm
    _ = Set.range X := by
      rw [Set.image_image]
      simp [U.symm_apply_apply]

theorem pres_mem {X : Points n} {g : E → E} (hg : Preserves X g) {x : E}
    (hx : x ∈ Set.range X) : g x ∈ Set.range X :=
  hg ▸ Set.mem_image_of_mem g hx

theorem conj_pres {X : Points n} {U : O} (h : Preserves X U) (P : O) :
    Preserves (fun i => P (X i)) (P * U * P.symm) := by
  change (P * U * P.symm : O) '' _ = _
  have r : Set.range (fun i => P (X i)) = P '' Set.range X := Set.range_comp P X
  rw [r, Set.image_image]
  have eq : (fun x => (P * U * P.symm) (P x)) = fun x => P (U x) := by
    funext x
    change P (U (P.symm (P x))) = _
    rw [P.symm_apply_apply]
  rw [eq, ← Set.image_image (P : E → E) (U : E → E) (Set.range X), h]

theorem conj_inv_pres {X : Points n} (P U : O) (h : Preserves (fun i => P (X i)) U) :
    Preserves X (P.symm * U * P) := by
  have t := conj_pres h P.symm
  simpa only [P.symm_apply_apply, P.symm_symm] using t

/-- 用 `P` 共轭一个映射。 -/
def conj (P : O) (g : E → E) : E → E := fun x => P (g (P.symm x))

theorem conj_group {X : Points n} (P : O) :
    FullGroup (fun i => P (X i)) = conj P '' FullGroup X := by
  ext g
  constructor
  · rintro ⟨⟨U, rfl⟩, hp⟩
    refine ⟨(P.symm * U * P : O), ⟨⟨_, rfl⟩, conj_inv_pres P U hp⟩, ?_⟩
    funext x
    change P (P.symm (U (P (P.symm x)))) = _
    rw [P.apply_symm_apply, P.apply_symm_apply]
  · rintro ⟨v, ⟨⟨U, rfl⟩, hp⟩, rfl⟩
    exact ⟨⟨P * U * P.symm, rfl⟩, conj_pres hp P⟩

theorem rewrite_orbit (G : Set (E → E)) {X : Points n} (U : O)
    (h : FullGroup X = G) {x : E} :
    orbit (FullGroup (fun i => U (X i))) (U x) = U '' orbit G x := by
  rw [conj_group U, h]
  ext y
  constructor
  · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨f x, ⟨f, hf, rfl⟩, ?_⟩
    simp [conj]
  · rintro ⟨z, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨conj U f, ⟨f, hf, rfl⟩, ?_⟩
    simp [conj]

/-- 轨道表从旋转后的点集搬回原点集。 -/
theorem transport_sizes {X : Points n} (U : O) {L : List ℕ}
    (h : OrbitSizes (fun i => U (X i)) (FullGroup (fun i => U (X i))) L) :
    OrbitSizes X (FullGroup X) L := by
  obtain ⟨p, hp, h⟩ := h
  have aa (i : Fin L.length) : U.symm (p i) ∈ Set.range X := by
    obtain ⟨j, hj⟩ := (hp i).1
    exact ⟨j, by rw [← hj]; simp⟩
  have iv (i : Fin L.length) (x : E) :
      U x ∈ orbit (FullGroup (fun i => U (X i))) (p i) ↔
      x ∈ orbit (FullGroup X) (U.symm (p i)) := by
    have e := rewrite_orbit (FullGroup X) U rfl (x := U.symm (p i))
    rw [U.apply_symm_apply] at e
    rw [e]
    constructor
    · rintro ⟨y, hy, he⟩; exact (U.injective he) ▸ hy
    · intro hh; exact ⟨x, hh, rfl⟩
  refine ⟨fun i => U.symm (p i), fun i => ⟨aa i, ?_⟩, ?_⟩
  · have e := rewrite_orbit (FullGroup X) U rfl (x := U.symm (p i))
    rw [U.apply_symm_apply] at e
    have ed := congrArg Set.ncard e
    rw [Set.ncard_image_of_injective _ U.injective] at ed
    exact ed.symm.trans (hp i).2
  · intro x hx
    obtain ⟨i, hi, hu⟩ := h (U x) (by obtain ⟨j, rfl⟩ := hx; exact ⟨j, rfl⟩)
    exact ⟨i, (iv i x).mp hi, fun j hj => hu j ((iv j x).mpr hj)⟩

/-! ## 坐标 -/

/-- 标准基向量。 -/
def B (i : Fin 3) : E := EuclideanSpace.single i (1 : ℝ)

theorem B_apply (i j : Fin 3) : (B i) j = if j = i then 1 else 0 := by
  simp [B, EuclideanSpace.single]

theorem B_norm (i : Fin 3) : ‖B i‖ = 1 := by
  simp [B]

theorem ip (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, add_assoc, mul_comm]

theorem norm_sq_coord (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ip]; ring

theorem expand (x : E) : x = x 0 • B 0 + x 1 • B 1 + x 2 • B 2 := by
  apply PiLp.ext; intro i
  fin_cases i <;> simp [B_apply]

theorem xyz_apply0 (a b c : ℝ) : xyz a b c 0 = a := rfl
theorem xyz_apply1 (a b c : ℝ) : xyz a b c 1 = b := rfl
theorem xyz_apply2 (a b c : ℝ) : xyz a b c 2 = c := rfl

theorem ext3 {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  apply PiLp.ext; intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## 半转 -/

/-- 绕竖直轴的半转。 -/
def hz (x : E) : E := xyz (-x 0) (-x 1) (x 2)

theorem hz_hz (x : E) : hz (hz x) = x := by
  apply ext3 <;> simp [hz, xyz_apply0, xyz_apply1, xyz_apply2]

theorem hz_ne_id : hz ≠ id := by
  intro e
  have h := congrArg (fun v : E => v 0) (congrFun e (B 0))
  simp [hz, xyz_apply0, B_apply] at h
  linarith

theorem standard_C2 : C2 = {id, hz} := by
  have e0 : turn ((0 : ℕ) * π) 1 1 = id := by
    funext x; apply ext3 <;> simp [turn, xyz_apply0, xyz_apply1, xyz_apply2]
  have e1 : turn ((1 : ℕ) * π) 1 1 = hz := by
    funext x; apply ext3 <;> simp [turn, hz, xyz_apply0, xyz_apply1, xyz_apply2]
  ext g
  change (∃ j : Fin 2, g = turn (j.val * π) 1 1) ↔ g = id ∨ g = hz
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left; exact e0
    · right; exact e1
  · rintro (rfl | rfl)
    · exact ⟨0, e0.symm⟩
    · exact ⟨1, e1.symm⟩

theorem hz_proper {Y : Points n} (h : properPart Y = C2) :
    ∃ V : O, D V = 1 ∧ (V : E → E) = hz ∧ Preserves Y V := by
  have hm : hz ∈ properPart Y := by rw [h, standard_C2]; simp
  obtain ⟨V, hd, he, hp⟩ := hm
  exact ⟨V, hd, he.symm, he ▸ hp⟩

/-- 每个保持点集的正交变换都与唯一的半转交换。 -/
theorem commutes {Y : Points n} (h : properPart Y = C2) (U : O) (hu : Preserves Y U)
    (x : E) : U (hz x) = hz (U x) := by
  obtain ⟨V, dv, hV, hp⟩ := hz_proper h
  let W := U * V * U.symm
  have hW : (W : E → E) ∈ properPart Y := by
    refine ⟨W, ?_, rfl, pres_mul _ _ (pres_mul _ _ hu hp) (pres_symm U hu)⟩
    change D W = 1
    rcases det_sign U with e | e <;> simp [W, d_mul, d_symm, dv, e]
  rw [h, standard_C2] at hW
  rcases (show (W : E → E) = id ∨ (W : E → E) = hz from hW) with t | t
  · exfalso
    apply hz_ne_id
    funext y
    have q := congrFun t (U y)
    change U (V (U.symm (U y))) = U y at q
    rw [U.symm_apply_apply, hV] at q
    exact U.injective q
  · have q := congrFun t (U x)
    change U (V (U.symm (U x))) = hz (U x) at q
    rwa [U.symm_apply_apply, hV] at q

/-! ## 与半转交换的正交变换 -/

theorem column_flat (U : O) (hc : ∀ x, U (hz x) = hz (U x)) (i : Fin 3) (hi : i ≠ 2) :
    (U (B i)) 2 = 0 := by
  have hb : hz (B i) = -B i := by
    apply ext3 <;> fin_cases i <;> simp_all [hz, B_apply, xyz_apply0, xyz_apply1, xyz_apply2]
  have q := congrArg (fun v : E => v 2) (hc (B i))
  simp only [hb, map_neg] at q
  change -(U (B i)) 2 = (hz (U (B i))) 2 at q
  simp [hz, xyz_apply2] at q
  linarith

theorem column_axis (U : O) (hc : ∀ x, U (hz x) = hz (U x)) :
    (U (B 2)) 0 = 0 ∧ (U (B 2)) 1 = 0 := by
  have hb : hz (B 2) = B 2 := by
    apply ext3 <;> simp [hz, B_apply, xyz_apply0, xyz_apply1, xyz_apply2]
  have q := hc (B 2)
  rw [hb] at q
  have q0 := congrArg (fun v : E => v 0) q
  have q1 := congrArg (fun v : E => v 1) q
  simp [hz, xyz_apply0, xyz_apply1] at q0 q1
  constructor <;> linarith

theorem det_block (U : O) (h02 : (U (B 0)) 2 = 0) (h12 : (U (B 1)) 2 = 0)
    (h20 : (U (B 2)) 0 = 0) (h21 : (U (B 2)) 1 = 0) :
    D U = ((U (B 0)) 0 * (U (B 1)) 1 - (U (B 1)) 0 * (U (B 0)) 1) * (U (B 2)) 2 := by
  classical
  let b := (EuclideanSpace.basisFun (ι := Fin 3) (𝕜 := ℝ)).toBasis
  let F := U.toLinearEquiv.toLinearMap
  let M := F.toMatrix b b
  have repr (x : E) (i : Fin 3) : b.repr x i = x i := rfl
  have hb (i : Fin 3) : b i = B i := by simp [b, B, EuclideanSpace.basisFun_apply]
  have entry (i j : Fin 3) : M i j = (U (B j)) i := by
    rw [show M i j = _ from LinearMap.toMatrix_apply b b F i j]
    change b.repr (U (b j)) i = _
    rw [hb, repr]
  have detE : D U = M.det := (LinearMap.det_toMatrix b F).symm
  rw [detE, Matrix.det_fin_three, entry, entry, entry, entry, entry, entry, entry, entry, entry,
    h02, h12, h20, h21]
  ring

/-- 与半转交换的正交变换的块形式：水平部分为旋转（`s = 1`）或反射（`s = -1`），
竖直分量为 `ε`，行列式为 `ε * s`。 -/
theorem block (U : O) (hc : ∀ x, U (hz x) = hz (U x)) :
    ∃ a c s ε : ℝ, a ^ 2 + c ^ 2 = 1 ∧ Sign s ∧ Sign ε ∧ D U = ε * s ∧
      ∀ x, U x = xyz (a * x 0 - s * c * x 1) (c * x 0 + s * a * x 1) (ε * x 2) := by
  have h02 := column_flat U hc 0 (by decide)
  have h12 := column_flat U hc 1 (by decide)
  obtain ⟨h20, h21⟩ := column_axis U hc
  set a := (U (B 0)) 0 with ha
  set c := (U (B 0)) 1 with hcdef
  set b := (U (B 1)) 0 with hb
  set d := (U (B 1)) 1 with hd
  set ε := (U (B 2)) 2 with he
  have n0 : a ^ 2 + c ^ 2 = 1 := by
    have h := norm_sq_coord (U (B 0))
    rw [U.norm_map, B_norm, h02] at h
    nlinarith [h]
  have n1 : b ^ 2 + d ^ 2 = 1 := by
    have h := norm_sq_coord (U (B 1))
    rw [U.norm_map, B_norm, h12] at h
    nlinarith [h]
  have n2 : ε ^ 2 = 1 := by
    have h := norm_sq_coord (U (B 2))
    rw [U.norm_map, B_norm, h20, h21] at h
    nlinarith [h]
  have o01 : a * b + c * d = 0 := by
    have h := U.inner_map_map (B 0) (B 1)
    rw [ip, ip, h02, h12] at h
    simp [B_apply] at h
    linarith
  set s := a * d - b * c with hs
  have s2 : s ^ 2 = 1 := by
    have : s ^ 2 = (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) - (a * b + c * d) ^ 2 := by ring
    rw [this, n0, n1, o01]; ring
  have sb : b = -s * c := by
    have h1 : b * s = -c := by
      have : b * s = -c * (b ^ 2 + d ^ 2) + d * (a * b + c * d) := by ring
      rw [this, n1, o01]; ring
    have : b = b * s * s := by
      rw [mul_assoc, ← pow_two, s2, mul_one]
    rw [this, h1]; ring
  have sd : d = s * a := by
    have h1 : d * s = a := by
      have : d * s = a * (b ^ 2 + d ^ 2) - b * (a * b + c * d) := by ring
      rw [this, n1, o01]; ring
    have : d = d * s * s := by
      rw [mul_assoc, ← pow_two, s2, mul_one]
    rw [this, h1]; ring
  have sign_of (t : ℝ) (ht : t ^ 2 = 1) : Sign t := by
    have : (t - 1) * (t + 1) = 0 := by nlinarith [ht]
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  refine ⟨a, c, s, ε, n0, sign_of s s2, sign_of ε n2, ?_, ?_⟩
  · rw [det_block U h02 h12 h20 h21]
    rw [← ha, ← hcdef, ← hb, ← hd, ← he]
    ring
  · intro x
    have hx : U x = x 0 • U (B 0) + x 1 • U (B 1) + x 2 • U (B 2) := by
      conv_lhs => rw [expand x]
      simp only [map_add, map_smul]
    rw [hx]
    apply ext3
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xyz_apply0]
      rw [← ha, ← hb, h20, sb]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xyz_apply1]
      rw [← hcdef, ← hd, h21, sd]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xyz_apply2]
      rw [h02, h12, ← he]; ring


/-! ## 完整群的分类 -/

theorem id_full (Y : Points n) : id ∈ FullGroup Y :=
  ⟨⟨LinearIsometryEquiv.refl ℝ E, rfl⟩, by simp [Preserves]⟩

theorem proper_full {Y : Points n} {g : E → E} (hg : g ∈ properPart Y) : g ∈ FullGroup Y := by
  obtain ⟨Q, _, rfl, hp⟩ := hg
  exact ⟨⟨Q, rfl⟩, hp⟩

theorem pres_comp {Y : Points n} {g h : E → E} (hg : Preserves Y g) (hh : Preserves Y h) :
    Preserves Y (g ∘ h) := by
  change (g ∘ h) '' Set.range Y = Set.range Y
  rw [Set.image_comp, hh, hg]

theorem hz_pres {Y : Points n} (h : properPart Y = C2) : Preserves Y hz := by
  obtain ⟨V, _, hV, hp⟩ := hz_proper h
  exact hV ▸ hp

/-- 没有反向元素时完整群即为 `C2`；否则任取一个反向元素 `U`，完整群为
`{id, hz, U, hz ∘ U}`。 -/
theorem classify {Y : Points n} (h : properPart Y = C2) :
    FullGroup Y = C2 ∨
    ∃ U : O, Preserves Y U ∧ D U = -1 ∧ FullGroup Y = {id, hz, (U : E → E), hz ∘ U} := by
  obtain ⟨V, dv, hV, hpV⟩ := hz_proper h
  by_cases ex : ∃ U : O, Preserves Y U ∧ D U = -1
  · right
    obtain ⟨U, hu, du⟩ := ex
    refine ⟨U, hu, du, ?_⟩
    ext g
    constructor
    · rintro ⟨⟨W, rfl⟩, hw⟩
      rcases det_sign W with d | d
      · have hm : (W : E → E) ∈ properPart Y := ⟨W, d, rfl, hw⟩
        rw [h, standard_C2] at hm
        rcases (show (W : E → E) = id ∨ (W : E → E) = hz from hm) with e | e
        · rw [e]; simp
        · rw [e]; simp
      · let Z := W * U.symm
        have hm : (Z : E → E) ∈ properPart Y := by
          refine ⟨Z, ?_, rfl, pres_mul _ _ hw (pres_symm U hu)⟩
          change D Z = 1
          simp [Z, d_mul, d_symm, d, du]
        rw [h, standard_C2] at hm
        have eqW : (W : E → E) = (Z : E → E) ∘ U := by
          funext x; change W x = W (U.symm (U x)); rw [U.symm_apply_apply]
        rcases (show (Z : E → E) = id ∨ (Z : E → E) = hz from hm) with e | e
        · rw [eqW, e]; simp
        · rw [eqW, e]; simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact id_full Y
      · exact ⟨⟨V, hV⟩, hV ▸ hpV⟩
      · exact ⟨⟨U, rfl⟩, hu⟩
      · refine ⟨⟨V * U, ?_⟩, pres_comp (hz_pres h) hu⟩
        funext x; change V (U x) = hz (U x); rw [hV]
  · left
    ext g
    constructor
    · rintro ⟨⟨W, rfl⟩, hw⟩
      rcases det_sign W with d | d
      · rw [← h]; exact ⟨W, d, rfl, hw⟩
      · exact (ex ⟨W, hw, d⟩).elim
    · intro hg
      rw [← h] at hg
      exact proper_full hg

/-! ## 镜面情形：转到标准位置 -/

/-- 绕竖直轴的旋转，`p, q` 为余弦与正弦。 -/
def rotZ (p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) : O where
  toFun := fun v => xyz (p * v 0 - q * v 1) (q * v 0 + p * v 1) (v 2)
  invFun := fun v => xyz (p * v 0 + q * v 1) (-q * v 0 + p * v 1) (v 2)
  map_add' := fun x y => by
    apply ext3 <;> simp [xyz_apply0, xyz_apply1, xyz_apply2] <;> ring
  map_smul' := fun r x => by
    apply ext3 <;> simp [xyz_apply0, xyz_apply1, xyz_apply2] <;> ring
  left_inv := fun x => by
    apply ext3
    · simp only [xyz_apply0, xyz_apply1]
      linear_combination x 0 * hpq
    · simp only [xyz_apply0, xyz_apply1]
      linear_combination x 1 * hpq
    · rfl
  right_inv := fun x => by
    apply ext3
    · simp only [xyz_apply0, xyz_apply1]
      linear_combination x 0 * hpq
    · simp only [xyz_apply0, xyz_apply1]
      linear_combination x 1 * hpq
    · rfl
  norm_map' := fun x => by
    change ‖xyz (p * x 0 - q * x 1) (q * x 0 + p * x 1) (x 2)‖ = ‖x‖
    have h2 : ‖xyz (p * x 0 - q * x 1) (q * x 0 + p * x 1) (x 2)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_coord, norm_sq_coord, xyz_apply0, xyz_apply1, xyz_apply2]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * hpq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

theorem rotZ_apply (p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) (x : E) :
    rotZ p q hpq x = xyz (p * x 0 - q * x 1) (q * x 0 + p * x 1) (x 2) := rfl

theorem rotZ_hz (p q : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) (x : E) :
    rotZ p q hpq (hz x) = hz (rotZ p q hpq x) := by
  rw [rotZ_apply, rotZ_apply]
  apply ext3 <;> simp [hz, xyz_apply0, xyz_apply1, xyz_apply2] <;> ring

/-- 关于 `xz` 平面的反射。 -/
def flipY (x : E) : E := xyz (x 0) (-x 1) (x 2)

theorem standard_C2v : C2v = {id, hz, flipY, hz ∘ flipY} := by
  have e00 : turn ((0 : ℕ) * π) 1 1 = id := by
    funext x; apply ext3 <;> simp [turn, xyz_apply0, xyz_apply1, xyz_apply2]
  have e01 : turn ((0 : ℕ) * π) (-1) 1 = flipY := by
    funext x; apply ext3 <;> simp [turn, flipY, xyz_apply0, xyz_apply1, xyz_apply2]
  have e10 : turn ((1 : ℕ) * π) 1 1 = hz := by
    funext x; apply ext3 <;> simp [turn, hz, xyz_apply0, xyz_apply1, xyz_apply2]
  have e11 : turn ((1 : ℕ) * π) (-1) 1 = hz ∘ flipY := by
    funext x; apply ext3 <;> simp [turn, hz, flipY, xyz_apply0, xyz_apply1, xyz_apply2]
  ext g
  change (∃ j : Fin 2, ∃ s, Sign s ∧ g = turn (j.val * π) s 1) ↔
    g = id ∨ g = hz ∨ g = flipY ∨ g = hz ∘ flipY
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    fin_cases j <;> rcases hs with rfl | rfl
    · left; exact e00
    · right; right; left; exact e01
    · right; left; exact e10
    · right; right; right; exact e11
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, Or.inl rfl, e00.symm⟩
    · exact ⟨1, 1, Or.inl rfl, e10.symm⟩
    · exact ⟨0, -1, Or.inr rfl, e01.symm⟩
    · exact ⟨1, -1, Or.inr rfl, e11.symm⟩

theorem half_angle (a c : ℝ) (h : a ^ 2 + c ^ 2 = 1) :
    ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ p ^ 2 - q ^ 2 = a ∧ 2 * p * q = c := by
  by_cases ha : a = -1
  · have hc : c = 0 := by
      subst ha
      nlinarith [sq_nonneg c]
    exact ⟨0, 1, by norm_num, by rw [ha]; norm_num, by rw [hc]; norm_num⟩
  · have hge : -1 ≤ a := by nlinarith [sq_nonneg c, sq_nonneg (a + 1)]
    have hpos : 0 < 1 + a := by
      rcases lt_or_eq_of_le hge with h1 | h1
      · linarith
      · exact (ha h1.symm).elim
    set p := Real.sqrt ((1 + a) / 2) with hp
    have hp2 : p ^ 2 = (1 + a) / 2 := Real.sq_sqrt (by linarith)
    have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
    have hq2 : (c / (2 * p)) ^ 2 = c ^ 2 / (2 * (1 + a)) := by
      rw [div_pow, mul_pow, hp2]; ring
    refine ⟨p, c / (2 * p), ?_, ?_, ?_⟩
    · rw [hq2, hp2]
      field_simp
      linear_combination h
    · rw [hq2, hp2]
      field_simp
      linear_combination (-1) * h
    · field_simp

/-- 反向元素为竖直镜面时，转到标准坐标后完整群为 `C2v`。 -/
theorem to_C2v {Y : Points n} (U : O) (hg : FullGroup Y = {id, hz, (U : E → E), hz ∘ U})
    (a c : ℝ) (hac : a ^ 2 + c ^ 2 = 1)
    (hU : ∀ x, U x = xyz (a * x 0 + c * x 1) (c * x 0 - a * x 1) (x 2)) :
    ∃ P : O, FullGroup (fun i => P (Y i)) = C2v := by
  obtain ⟨p, q, h1, h2, h3⟩ := half_angle a c hac
  have hpq : p ^ 2 + (-q) ^ 2 = 1 := by linarith [neg_sq q]
  let P := rotZ p (-q) hpq
  have cU (x : E) : P (U x) = flipY (P x) := by
    change rotZ p (-q) hpq (U x) = flipY (rotZ p (-q) hpq x)
    rw [rotZ_apply, rotZ_apply, hU]
    apply ext3
    · simp only [flipY, xyz_apply0, xyz_apply1, xyz_apply2]
      rw [← h2, ← h3]
      linear_combination (p * x 0 + q * x 1) * h1
    · simp only [flipY, xyz_apply0, xyz_apply1, xyz_apply2]
      rw [← h2, ← h3]
      linear_combination (q * x 0 - p * x 1) * h1
    · simp [flipY, xyz_apply2]
  have cH (x : E) : P (hz x) = hz (P x) := rotZ_hz p (-q) hpq x
  refine ⟨P, ?_⟩
  rw [conj_group P, hg, standard_C2v]
  simp only [Set.image_insert_eq, Set.image_singleton]
  have i0 : conj P id = id := by funext x; simp [conj]
  have i1 : conj P hz = hz := by funext x; simp [conj, cH]
  have i2 : conj P U = flipY := by funext x; simp [conj, cU]
  have i3 : conj P (hz ∘ U) = hz ∘ flipY := by funext x; simp [conj, cH, cU]
  rw [i0, i1, i2, i3]

/-! ## 旋转反射情形 -/

theorem square_cases {Y : Points n} (h : properPart Y = C2) (U : O) (hu : Preserves Y U)
    (a c : ℝ) (hac : a ^ 2 + c ^ 2 = 1)
    (hU : ∀ x, U x = xyz (a * x 0 - c * x 1) (c * x 0 + a * x 1) (-x 2)) :
    (c = 0 ∧ (a = 1 ∨ a = -1)) ∨ (a = 0 ∧ (c = 1 ∨ c = -1)) := by
  let V := U * U
  have hm : (V : E → E) ∈ properPart Y := by
    refine ⟨V, ?_, rfl, pres_mul _ _ hu hu⟩
    change D (U * U) = 1
    rw [d_mul]
    rcases det_sign U with e | e <;> rw [e] <;> norm_num
  rw [h, standard_C2] at hm
  have hv : V (B 0) = xyz (a ^ 2 - c ^ 2) (2 * a * c) 0 := by
    change U (U (B 0)) = _
    have hb : U (B 0) = xyz a c 0 := by
      rw [hU]; apply ext3 <;> simp [B_apply, xyz_apply0, xyz_apply1, xyz_apply2]
    rw [hb, hU]
    apply ext3 <;> simp [xyz_apply0, xyz_apply1, xyz_apply2] <;> ring
  have sgn (t : ℝ) (ht : t ^ 2 = 1) : t = 1 ∨ t = -1 := by
    have : (t - 1) * (t + 1) = 0 := by nlinarith [ht]
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases (show (V : E → E) = id ∨ (V : E → E) = hz from hm) with e | e
  · have q := congrFun e (B 0)
    rw [hv] at q
    have q0 := congrArg (fun v : E => v 0) q
    simp [xyz_apply0, B_apply] at q0
    have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    left
    refine ⟨hc0, sgn a (by rw [hc0] at hac; linarith)⟩
  · have q := congrFun e (B 0)
    rw [hv] at q
    have q0 := congrArg (fun v : E => v 0) q
    simp [hz, xyz_apply0, B_apply] at q0
    have ha0 : a = 0 := by nlinarith [sq_nonneg a]
    right
    refine ⟨ha0, sgn c (by rw [ha0] at hac; linarith)⟩

/-- 四重旋转反射群中的两个非平凡反向元素。 -/
def t1 (x : E) : E := xyz (-x 1) (x 0) (-x 2)
def t3 (x : E) : E := xyz (x 1) (-x 0) (-x 2)

theorem standard_improper4 : improper4 = {id, hz, t1, t3} := by
  have c3 : Real.cos (3 * (π / 2)) = 0 := by
    rw [show 3 * (π / 2) = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have s3 : Real.sin (3 * (π / 2)) = -1 := by
    rw [show 3 * (π / 2) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have c2 : Real.cos (2 * (π / 2)) = -1 := by
    rw [show 2 * (π / 2) = π by ring, Real.cos_pi]
  have s2 : Real.sin (2 * (π / 2)) = 0 := by
    rw [show 2 * (π / 2) = π by ring, Real.sin_pi]
  have e0 : turn ((0 : ℕ) * (π / 2)) 1 ((-1) ^ (0 : ℕ)) = id := by
    funext x; apply ext3 <;> simp [turn, xyz_apply0, xyz_apply1, xyz_apply2]
  have e1 : turn ((1 : ℕ) * (π / 2)) 1 ((-1) ^ (1 : ℕ)) = t1 := by
    funext x; apply ext3 <;> simp [turn, t1, xyz_apply0, xyz_apply1, xyz_apply2]
  have e2 : turn ((2 : ℕ) * (π / 2)) 1 ((-1) ^ (2 : ℕ)) = hz := by
    funext x; apply ext3 <;> simp [turn, hz, c2, s2, xyz_apply0, xyz_apply1, xyz_apply2]
  have e3 : turn ((3 : ℕ) * (π / 2)) 1 ((-1) ^ (3 : ℕ)) = t3 := by
    funext x; apply ext3 <;> norm_num [turn, t3, c3, s3, xyz_apply0, xyz_apply1, xyz_apply2]
  ext g
  change (∃ j : Fin 4, g = turn (j.val * (π / 2)) 1 ((-1) ^ j.val)) ↔
    g = id ∨ g = hz ∨ g = t1 ∨ g = t3
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left; exact e0
    · right; right; left; exact e1
    · right; left; exact e2
    · right; right; right; exact e3
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, e0.symm⟩
    · exact ⟨2, e2.symm⟩
    · exact ⟨1, e1.symm⟩
    · exact ⟨3, e3.symm⟩

end Sphere.Work.M463
