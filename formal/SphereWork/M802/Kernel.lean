import SphereTasks.Part2
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination

/-!
# M802：正谱核的导数

由 M201，正谱核在 `t < 1` 上等于常数加正测度的指数积分 `L`；由 M202，`L` 的各阶导数在
`t < 1` 上可微且为正。于是力函数 `g = f'` 为正、严格递增、严格凸，`g'` 也严格凸。
这里给出后文用到的两条不等式：凸组合上界，以及 `g'` 在 `[-1, 1/3]` 上的平均大于中点值。
-/

noncomputable section
open Real Filter Topology

namespace Sphere.Work.M802
open Sphere Sphere.Tasks

/-- `L` 的第 `k` 阶导数。 -/
abbrev D (L : ℝ → ℝ) (k : ℕ) : ℝ → ℝ := iteratedDeriv k L

/-- 指数积分在 `t < 1` 上的性质。 -/
def Good (L : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (t : ℝ), t < 1 → DifferentiableAt ℝ (iteratedDeriv k L) t ∧ 0 < iteratedDeriv k L t

theorem D_succ (L : ℝ → ℝ) (k : ℕ) : deriv (D L k) = D L (k + 1) := by
  simp only [D, iteratedDeriv_succ]

theorem hasDeriv_D {L : ℝ → ℝ} (hL : Good L) (k : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (D L k) (D L (k + 1) t) t := by
  have h := (hL k t ht).1.hasDerivAt
  rwa [show deriv (iteratedDeriv k L) t = D L (k + 1) t by rw [← D_succ]] at h

theorem D_pos {L : ℝ → ℝ} (hL : Good L) (k : ℕ) {t : ℝ} (ht : t < 1) : 0 < D L k t :=
  (hL k t ht).2

/-- 在 `t < 1` 的区间上 `D L k` 严格递增。 -/
theorem D_strictMono {L : ℝ → ℝ} (hL : Good L) (k : ℕ) :
    StrictMonoOn (D L k) (Set.Iio 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Iio 1)
  · intro x hx
    exact (hasDeriv_D hL k hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Iio] at hx
    rw [(hasDeriv_D hL k hx).deriv]
    exact D_pos hL (k + 1) hx

/-- `D L 1` 严格凸。 -/
theorem D1_convex {L : ℝ → ℝ} (hL : Good L) : StrictConvexOn ℝ (Set.Iio 1) (D L 1) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Iio 1)
  · intro x hx
    exact (hasDeriv_D hL 1 hx).continuousAt.continuousWithinAt
  · rw [interior_Iio]
    intro x hx y hy hxy
    rw [(hasDeriv_D hL 1 hx).deriv, (hasDeriv_D hL 1 hy).deriv]
    exact D_strictMono hL 2 hx hy hxy

/-- 凸组合上界：`g(1/3) ≤ p g(1/√3) + (1-p) g(-1/√3)`，`p = (1 + 1/√3)/2`。 -/
theorem convex_third {L : ℝ → ℝ} (hL : Good L) :
    D L 1 (1 / 3) ≤ (1 + 1 / √3) / 2 * D L 1 (1 / √3) +
      (1 - (1 + 1 / √3) / 2) * D L 1 (-(1 / √3)) := by
  have s3 : (1 : ℝ) < √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have i3 : 0 < 1 / √3 := by positivity
  have i3' : 1 / √3 < 1 := by rw [div_lt_one (by linarith)]; exact s3
  have hp0 : 0 ≤ (1 + 1 / √3) / 2 := by positivity
  have hp1 : 0 ≤ 1 - (1 + 1 / √3) / 2 := by linarith
  have hx : 1 / √3 ∈ Set.Iio (1 : ℝ) := i3'
  have hy : -(1 / √3) ∈ Set.Iio (1 : ℝ) := by show -(1 / √3) < 1; linarith
  have h := (D1_convex hL).convexOn.2 hx hy hp0 hp1 (by ring)
  have e : ((1 + 1 / √3) / 2) • (1 / √3) + (1 - (1 + 1 / √3) / 2) • -(1 / √3) = (1 : ℝ) / 3 := by
    simp only [smul_eq_mul]
    have : (1 / √3) * (1 / √3) = 1 / 3 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    linear_combination this
  rw [e] at h
  simpa only [smul_eq_mul] using h

/-- `g'` 在 `[-1, 1/3]` 上的平均大于中点值。 -/
theorem midpoint_gap {L : ℝ → ℝ} (hL : Good L) :
    4 / 3 * D L 2 (-1 / 3) < D L 1 (1 / 3) - D L 1 (-1) := by
  let m : ℝ := -1 / 3
  -- `K s = g'(m+s) + g'(m-s) - 2 g'(m)` 在 `(0, 2/3]` 上为正
  let K : ℝ → ℝ := fun s => D L 2 (m + s) + D L 2 (m - s) - 2 * D L 2 m
  have hK (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (2 / 3)) :
      HasDerivAt K (D L 3 (m + s) - D L 3 (m - s)) s := by
    have h1 : m + s < 1 := by simp only [m]; linarith [hs.2]
    have h2 : m - s < 1 := by simp only [m]; linarith [hs.1]
    have a := (hasDeriv_D hL 2 h1).comp s ((hasDerivAt_id s).const_add m)
    have b := (hasDeriv_D hL 2 h2).comp s ((hasDerivAt_id s).const_sub m)
    have := (a.add b).sub_const (2 * D L 2 m)
    convert this using 1
    · rfl
    · simp only [Nat.reduceAdd, mul_one, mul_neg]; ring
  have Kmono : StrictMonoOn K (Set.Icc 0 (2 / 3)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (2 / 3))
    · intro s hs; exact (hK s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hK s ⟨hs.1.le, hs.2.le⟩).deriv, sub_pos]
      apply D_strictMono hL 3
      · show m - s < 1; simp only [m]; linarith [hs.1]
      · show m + s < 1; simp only [m]; linarith [hs.2]
      · linarith [hs.1]
  have K0 : K 0 = 0 := by simp [K]; ring
  have Kpos (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) (2 / 3)) : 0 < K s := by
    have := Kmono ⟨le_refl 0, by norm_num⟩ ⟨hs.1.le, hs.2⟩ hs.1
    rwa [K0] at this
  -- `H s = g(m+s) - g(m-s) - 2 s g'(m)` 在 `[0, 2/3]` 上严格递增
  let H : ℝ → ℝ := fun s => D L 1 (m + s) - D L 1 (m - s) - 2 * s * D L 2 m
  have hH (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (2 / 3)) : HasDerivAt H (K s) s := by
    have h1 : m + s < 1 := by simp only [m]; linarith [hs.2]
    have h2 : m - s < 1 := by simp only [m]; linarith [hs.1]
    have a := (hasDeriv_D hL 1 h1).comp s ((hasDerivAt_id s).const_add m)
    have b := (hasDeriv_D hL 1 h2).comp s ((hasDerivAt_id s).const_sub m)
    have c := ((hasDerivAt_id s).const_mul 2).mul_const (D L 2 m)
    have := (a.sub b).sub c
    convert this using 1
    · funext x; simp [H]
    · simp [K]
  have Hmono : StrictMonoOn H (Set.Icc 0 (2 / 3)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (2 / 3))
    · intro s hs; exact (hH s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hH s ⟨hs.1.le, hs.2.le⟩).deriv]
      exact Kpos s ⟨hs.1, hs.2.le⟩
  have := Hmono ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num)
  simp only [H, m] at this
  norm_num at this ⊢
  linarith

/-! ## 正谱核 -/

/-- 正谱核在 `t < 1` 上的一、二阶导数。 -/
theorem spec_facts (hM201 : M201) (hM202 : M202) {f : ℝ → ℝ} (hf : Spectrum f) :
    ∃ L : ℝ → ℝ, Good L ∧ ∀ s, s < 1 →
      HasDerivAt f (D L 1 s) s ∧ HasDerivAt (deriv f) (D L 2 s) s ∧
      deriv f s = D L 1 s ∧ deriv (deriv f) s = D L 2 s := by
  obtain ⟨μ, c, hμ, hfc⟩ := (hM201 f).mp hf
  let L := Laplace μ
  have hL : Good L := fun k t ht => ⟨(hM202 μ hμ k t ht).1, (hM202 μ hμ k t ht).2.2⟩
  have d1 (s : ℝ) (hs : s < 1) : HasDerivAt f (D L 1 s) s := by
    have heq : f =ᶠ[𝓝 s] fun x => c + L x :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hs) fun x hx => hfc x hx
    have h0 := hasDeriv_D hL 0 hs
    simp only [D, iteratedDeriv_zero, zero_add] at h0
    exact (h0.const_add c).congr_of_eventuallyEq heq
  have dd (s : ℝ) (hs : s < 1) : deriv f s = D L 1 s := (d1 s hs).deriv
  have d2 (s : ℝ) (hs : s < 1) : HasDerivAt (deriv f) (D L 2 s) s := by
    have heq : deriv f =ᶠ[𝓝 s] D L 1 :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hs) fun x hx => dd x hx
    exact (hasDeriv_D hL 1 hs).congr_of_eventuallyEq heq
  exact ⟨L, hL, fun s hs => ⟨d1 s hs, d2 s hs, dd s hs, (d2 s hs).deriv⟩⟩

end Sphere.Work.M802
