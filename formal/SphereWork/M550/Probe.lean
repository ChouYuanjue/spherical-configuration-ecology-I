import SphereTasks.Part5
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix

/-!
# M550：分组秩的探针判据

`groupedD X v t` 把内积恰为 `t` 的边的一阶变化相加。若边集 `S m` 对 `X` 的内积饱和
（与 `S m` 中某条边内积相同的边都在 `S m` 里），则在 `S m` 的内积值上求和得到泛函
`v ↦ ∑_{p ∈ S m} edgeD X v p`；这些泛函在 `r` 个切向量上的矩阵非奇异时 `EdgeRank X r`。
饱和与行列式非零都在附近保持；分组秩在正交变换与重新标号下不变，故可经商距离转到
附近的形状。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M550
open Sphere Sphere.Tasks

variable {n : ℕ}

/-! ## 上三角和与重新标号 -/

/-- 对称函数的上三角和是全和减去对角和的一半。 -/
theorem two_mul_sum_lt (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F i j = F j i) :
    2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j =
      ∑ i, ∑ j, F i j - ∑ i, F i i := by
  have hA : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j =
      ∑ i, ∑ j, (if i < j then F i j else 0) := by
    simp only [Finset.sum_filter]
  have hB : ∑ i, ∑ j, (if j < i then F i j else 0) =
      ∑ i, ∑ j, (if i < j then F i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hF j i]
  have hC : ∑ i, ∑ j, (if i = j then F i j else 0) = ∑ i, F i i := by
    simp
  have hD : ∑ i, ∑ j, F i j = ∑ i, ∑ j, (if i < j then F i j else 0) +
      ∑ i, ∑ j, (if j < i then F i j else 0) + ∑ i, ∑ j, (if i = j then F i j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt, h.ne]
    · subst h; simp
    · simp [h, h.not_gt, h.ne']
  rw [hA, hD, hB, hC]
  ring

theorem sum_lt_perm (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F i j = F j i)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), F (σ i) (σ j) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j := by
  have h1 := two_mul_sum_lt (fun i j => F (σ i) (σ j)) (fun i j => hF _ _)
  have h2 := two_mul_sum_lt F hF
  have e1 : ∑ i, ∑ j, F (σ i) (σ j) = ∑ i, ∑ j, F i j := by
    rw [Equiv.sum_comp σ (fun i => ∑ j, F i (σ j))]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (F i)
  have e2 : ∑ i, F (σ i) (σ i) = ∑ i, F i i := Equiv.sum_comp σ (fun i => F i i)
  linarith

theorem edgeD_comm (X v : Points n) (i j : Fin n) : edgeD X v i j = edgeD X v j i := by
  unfold edgeD
  rw [real_inner_comm (v i), real_inner_comm (X i)]
  ring

theorem groupedD_eq (X v : Points n) (t : ℝ) : groupedD X v t =
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if ⟪X i, X j⟫ = t then edgeD X v i j else 0) := by
  unfold groupedD
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : ⟪X i, X j⟫ = t <;> simp [h1, h2]

/-- 正交变换与重新标号不改变分组一阶变化。 -/
theorem groupedD_comp (Q : O) (σ : Equiv.Perm (Fin n)) (X v : Points n) (t : ℝ) :
    groupedD (fun i => Q (X (σ i))) (fun i => Q (v (σ i))) t = groupedD X v t := by
  rw [groupedD_eq, groupedD_eq]
  set F : Fin n → Fin n → ℝ := fun i j => if ⟪X i, X j⟫ = t then edgeD X v i j else 0
  have hF : ∀ i j, F i j = F j i := by
    intro i j
    simp only [F, real_inner_comm (X i), edgeD_comm X v i j]
  rw [← sum_lt_perm F hF σ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [F, edgeD, LinearIsometryEquiv.inner_map_map]

theorem edgeRank_comp {X : Points n} {r : ℕ} (Q : O) (σ : Equiv.Perm (Fin n))
    (h : EdgeRank X r) : EdgeRank (fun i => Q (X (σ i))) r := by
  obtain ⟨v, hv, hli⟩ := h
  refine ⟨fun k i => Q (v k (σ i)), fun k i => ?_, ?_⟩
  · show ⟪Q (X (σ i)), Q (v k (σ i))⟫ = 0
    rw [LinearIsometryEquiv.inner_map_map]
    exact hv k (σ i)
  · have e : (fun k => groupedD (fun i => Q (X (σ i))) (fun i => Q (v k (σ i)))) =
        fun k => groupedD X (v k) := by
      funext k t
      exact groupedD_comp Q σ X (v k) t
    rw [e]
    exact hli

/-! ## 探针 -/

/-- 边集对内积饱和。 -/
def Sat (Y : Points n) (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, ∀ i j : Fin n, i < j → ⟪Y i, Y j⟫ = ⟪Y p.1, Y p.2⟫ → (i, j) ∈ S

/-- 探针矩阵：第 `m` 行在边集 `S m` 上求和，第 `k` 列用切向量 `v k`。 -/
def probeMat {r : ℕ} (Y : Points n) (S : Fin r → Finset (Fin n × Fin n))
    (v : Fin r → Points n) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun m k => ∑ p ∈ S m, edgeD Y (v k) p.1 p.2

theorem groupedD_pairs (Y w : Points n) (t : ℝ) : groupedD Y w t =
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ⟪Y p.1, Y p.2⟫ = t),
      edgeD Y w p.1 p.2 := by
  rw [groupedD_eq, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : ⟪Y i, Y j⟫ = t <;> simp [h1, h2]

theorem sum_groupedD {Y : Points n} {S : Finset (Fin n × Fin n)}
    (hS : ∀ p ∈ S, p.1 < p.2) (hsat : Sat Y S) (w : Points n) :
    ∑ t ∈ S.image (fun p => ⟪Y p.1, Y p.2⟫), groupedD Y w t = ∑ p ∈ S, edgeD Y w p.1 p.2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image (fun p => ⟪Y p.1, Y p.2⟫))
    (g := fun p => ⟪Y p.1, Y p.2⟫) (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [groupedD_pairs]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlt, hval⟩
    obtain ⟨p', hp', hp'val⟩ := Finset.mem_image.mp ht
    exact ⟨hsat p' hp' p.1 p.2 hlt (hval.trans hp'val.symm), hval⟩
  · rintro ⟨hp, hval⟩
    exact ⟨hS p hp, hval⟩

/-- 探针判据。 -/
theorem edgeRank_of_probe {Y : Points n} {r : ℕ} (S : Fin r → Finset (Fin n × Fin n))
    (v : Fin r → Points n) (hv : ∀ k, Tangent Y (v k)) (hS : ∀ m, ∀ p ∈ S m, p.1 < p.2)
    (hsat : ∀ m, Sat Y (S m)) (hdet : (probeMat Y S v).det ≠ 0) : EdgeRank Y r := by
  refine ⟨v, hv, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : (probeMat Y S v).mulVec g = 0 := by
    funext m
    have h1 := congrArg
      (fun f : ℝ → ℝ => ∑ t ∈ (S m).image (fun p => ⟪Y p.1, Y p.2⟫), f t) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Finset.sum_const_zero] at h1
    rw [Finset.sum_comm] at h1
    simp only [← Finset.mul_sum, sum_groupedD (hS m) (hsat m)] at h1
    simp only [Matrix.mulVec, dotProduct, probeMat, Matrix.of_apply, Pi.zero_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  exact fun k => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul) k

/-! ## 附近的点组 -/

theorem sat_eventually {P : Points n} {S : Finset (Fin n × Fin n)} (h : Sat P S) :
    ∀ᶠ Y in 𝓝 P, Sat Y S := by
  have key : ∀ p : Fin n × Fin n, ∀ i j : Fin n, ∀ᶠ Y in 𝓝 P,
      p ∈ S → i < j → (i, j) ∉ S → ⟪Y i, Y j⟫ ≠ ⟪Y p.1, Y p.2⟫ := by
    intro p i j
    by_cases hc : p ∈ S ∧ i < j ∧ (i, j) ∉ S
    · have hne : ⟪P i, P j⟫ - ⟪P p.1, P p.2⟫ ≠ 0 := fun he =>
        hc.2.2 (h p hc.1 i j hc.2.1 (sub_eq_zero.mp he))
      have hcont : Continuous (fun Y : Points n => ⟪Y i, Y j⟫ - ⟪Y p.1, Y p.2⟫) := by
        fun_prop
      filter_upwards [hcont.continuousAt.eventually_ne hne] with Y hY _ _ _ heq
      exact hY (sub_eq_zero.mpr heq)
    · exact Filter.Eventually.of_forall fun Y h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  have hall : ∀ᶠ Y in 𝓝 P, ∀ p : Fin n × Fin n, ∀ i j : Fin n,
      p ∈ S → i < j → (i, j) ∉ S → ⟪Y i, Y j⟫ ≠ ⟪Y p.1, Y p.2⟫ :=
    Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr fun j => key p i j
  filter_upwards [hall] with Y hY p hp i j hij heq
  by_contra hn
  exact hY p i j hp hij hn heq

/-- 只在第 `i₀` 点非零、方向为 `w` 在切平面上投影的切向量。 -/
def tvec (i₀ : Fin n) (w : E) (Y : Points n) : Points n :=
  fun i => if i = i₀ then w - ⟪w, Y i⟫ • Y i else 0

theorem tvec_tangent {Y : Points n} (hY : ∀ i, ‖Y i‖ = 1) (i₀ : Fin n) (w : E) :
    Tangent Y (tvec i₀ w Y) := by
  intro i
  unfold tvec
  split_ifs
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hY i,
      real_inner_comm]
    ring
  · simp

theorem tvec_cont (i₀ : Fin n) (w : E) : Continuous (tvec i₀ w) := by
  refine continuous_pi fun i => ?_
  unfold tvec
  split_ifs
  · fun_prop
  · exact continuous_const

theorem probeMat_det_cont {r : ℕ} (S : Fin r → Finset (Fin n × Fin n))
    (T : Fin r → Points n → Points n) (hT : ∀ k, Continuous (T k)) :
    Continuous (fun Y => (probeMat Y S (fun k => T k Y)).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro m k
  simp only [probeMat, Matrix.of_apply, edgeD]
  apply continuous_finsetSum
  intro p _
  exact (((continuous_apply p.1).comp (hT k)).inner (continuous_apply p.2)).add
    ((continuous_apply p.1).inner ((continuous_apply p.2).comp (hT k)))

/-- 由商距离接近转到同一标号下的接近。 -/
theorem edgeRank_of_shape {r : ℕ} {P : Points n} {ρ : ℝ}
    (hloc : ∀ Y : Points n, (∀ i, ‖Y i‖ = 1) → dist Y P < ρ → EdgeRank Y r)
    {X : Points n} (hX : ∀ i, ‖X i‖ = 1) (hd : dist (shape X) (shape P) < ρ) :
    EdgeRank X r := by
  obtain ⟨Q, σ, hQ⟩ := (shape_dist_le_iff X P dist_nonneg).mp le_rfl
  set Y : Points n := fun i => Q.symm (X (σ.symm i)) with hYdef
  have hYP : dist Y P < ρ := by
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr fun i => ?_) hd
    show dist (Q.symm (X (σ.symm i))) (P i) ≤ _
    rw [← Q.isometry.dist_eq, LinearIsometryEquiv.apply_symm_apply, dist_eq_norm]
    have := hQ (σ.symm i)
    simpa only [Equiv.apply_symm_apply] using this
  have hY : ∀ i, ‖Y i‖ = 1 := fun i => by
    simp only [hYdef, LinearIsometryEquiv.norm_map, hX]
  have hr := edgeRank_comp Q σ (hloc Y hY hYP)
  convert hr using 1
  funext i
  simp only [hYdef, Equiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]

end Sphere.Work.M550
