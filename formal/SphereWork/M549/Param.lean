/- Adapted from SphereWork/M537/Param.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Repair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# M537：由不变量读出 `inHalf` 参数

高度参数 `u = log a - log √M`；扭角参数 `ψ = arctan((s - c)/(s + c))`，
其中 `c`、`s` 由两条跨环边的内积与高度解出。两者在编码处光滑、取零，因而局部 Lipschitz。
满足 `c² + s² = 1`、`s + c > 0` 时 `cos(π/4 + ψ) = c`、`sin(π/4 + ψ) = s`，
于是 `ring8 a b (M/a) (M/b) c s` 就是 `inHalf M u v ψ`。
-/

noncomputable section
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 高度参数 -/

/-- 高度参数。 -/
def parU (z : ℝ × ℝ) : ℝ := Real.log z.2 - Real.log (Real.sqrt z.1)

theorem cd_parU : ContDiffAt ℝ 1 parU (codeQ, Real.sqrt codeQ) := by
  unfold parU
  have h1 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => Real.log z.2) (codeQ, Real.sqrt codeQ) :=
    contDiffAt_snd.log sqrt_q_pos.ne'
  have h2 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => Real.log (Real.sqrt z.1))
      (codeQ, Real.sqrt codeQ) :=
    (contDiffAt_fst.sqrt q_pos.ne').log sqrt_q_pos.ne'
  exact h1.sub h2

theorem parU_base : parU (codeQ, Real.sqrt codeQ) = 0 := by simp [parU]

theorem exp_parU {M a : ℝ} (hM : 0 < M) (ha : 0 < a) :
    Real.sqrt M * Real.exp (parU (M, a)) = a ∧
      Real.sqrt M * Real.exp (-parU (M, a)) = M / a := by
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  unfold parU
  simp only
  rw [neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hs]
  constructor
  · field_simp
  · rw [← mul_div_assoc, Real.mul_self_sqrt hM.le]

theorem lip_parU : ∃ K : ℝ, 0 ≤ K ∧ ∃ r > 0, ∀ M a : ℝ, |M - codeQ| < r →
    |a - Real.sqrt codeQ| < r → |parU (M, a)| ≤ K * max |M - codeQ| |a - Real.sqrt codeQ| := by
  obtain ⟨K, t, ht, hL⟩ := cd_parU.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨K, K.2, r, hr, fun M a hM ha => ?_⟩
  have hmem : (M, a) ∈ t := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hM ha)
  have hmem0 : (codeQ, Real.sqrt codeQ) ∈ t := hball (Metric.mem_ball_self hr)
  have := hL.dist_le_mul _ hmem _ hmem0
  rw [parU_base, Real.dist_eq, sub_zero, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at this
  exact this

/-! ## 扭角参数 -/

/-- 五个不变量：`(M, a, b, ⟪Y₀,Y₁⟫, ⟪Y₁,Y₂⟫)`。 -/
abbrev P5 := ℝ × ℝ × ℝ × ℝ × ℝ

def cosOf (z : P5) : ℝ := (z.2.2.2.1 + z.2.1 * z.2.2.1) / (R z.2.1 * R z.2.2.1)
def sinOf (z : P5) : ℝ :=
  (z.2.2.2.2 + z.1 / z.2.1 * z.2.2.1) / (R (z.1 / z.2.1) * R z.2.2.1)

/-- 扭角参数。 -/
def parPsi (z : P5) : ℝ := Real.arctan ((sinOf z - cosOf z) / (sinOf z + cosOf z))

/-- 编码处的不变量。 -/
def z0 : P5 := (codeQ, Real.sqrt codeQ, Real.sqrt codeQ, codeQ, codeQ)

theorem cdR {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → ℝ} {x : V}
    (hg : ContDiffAt ℝ 1 g x) (h : g x ^ 2 < 1) : ContDiffAt ℝ 1 (fun y => R (g y)) x := by
  unfold R
  exact (contDiffAt_const.sub (hg.pow 2)).sqrt (sub_pos.mpr h).ne'

theorem Rzq_sq' : R (Real.sqrt codeQ) * R (Real.sqrt codeQ) = 1 - codeQ := by
  rw [← sq, Rq_sq]

theorem q_div_sqrt : codeQ / Real.sqrt codeQ = Real.sqrt codeQ := Real.div_sqrt

theorem sq_sqrt_q_lt : Real.sqrt codeQ ^ 2 < 1 := by
  rw [sq_sqrt_q]; linarith [q_bounds.2]

theorem cos_sin_z0 : cosOf z0 = Real.sqrt 2 / 2 ∧ sinOf z0 = Real.sqrt 2 / 2 := by
  have hq := q_half
  have h1 : Real.sqrt codeQ * Real.sqrt codeQ = codeQ := Real.mul_self_sqrt q_pos.le
  have hR := Rzq_sq'
  have hq1 : (1 : ℝ) - codeQ ≠ 0 := by linarith [q_bounds.2]
  have key : (codeQ + Real.sqrt codeQ * Real.sqrt codeQ) /
      (R (Real.sqrt codeQ) * R (Real.sqrt codeQ)) = Real.sqrt 2 / 2 := by
    rw [h1, hR, div_eq_iff hq1]
    linarith
  unfold cosOf sinOf z0
  simp only
  rw [q_div_sqrt]
  exact ⟨key, key⟩

theorem cd_parPsi : ContDiffAt ℝ 1 parPsi z0 := by
  have p1 : ContDiffAt ℝ 1 (fun z : P5 => z.1) z0 := contDiffAt_fst
  have p2 : ContDiffAt ℝ 1 (fun z : P5 => z.2.1) z0 := contDiffAt_snd.fst
  have p3 : ContDiffAt ℝ 1 (fun z : P5 => z.2.2.1) z0 := contDiffAt_snd.snd.fst
  have p4 : ContDiffAt ℝ 1 (fun z : P5 => z.2.2.2.1) z0 := contDiffAt_snd.snd.snd.fst
  have p5 : ContDiffAt ℝ 1 (fun z : P5 => z.2.2.2.2) z0 := contDiffAt_snd.snd.snd.snd
  have hz2 : z0.2.1 = Real.sqrt codeQ := rfl
  have hz3 : z0.2.2.1 = Real.sqrt codeQ := rfl
  have hz1 : z0.1 = codeQ := rfl
  have hRpos : 0 < R (Real.sqrt codeQ) := R_pos sq_sqrt_q_lt
  have ph : ContDiffAt ℝ 1 (fun z : P5 => z.1 / z.2.1) z0 :=
    p1.div p2 (by rw [hz2]; exact sqrt_q_pos.ne')
  have ha : ContDiffAt ℝ 1 (fun z : P5 => R z.2.1) z0 :=
    cdR p2 (by rw [hz2]; exact sq_sqrt_q_lt)
  have hb : ContDiffAt ℝ 1 (fun z : P5 => R z.2.2.1) z0 :=
    cdR p3 (by rw [hz3]; exact sq_sqrt_q_lt)
  have hh : ContDiffAt ℝ 1 (fun z : P5 => R (z.1 / z.2.1)) z0 :=
    cdR ph (by rw [hz1, hz2, q_div_sqrt]; exact sq_sqrt_q_lt)
  have hcos : ContDiffAt ℝ 1 cosOf z0 :=
    (p4.add (p2.mul p3)).div (ha.mul hb) (by
      show R z0.2.1 * R z0.2.2.1 ≠ 0
      rw [hz2, hz3]; positivity)
  have hsin : ContDiffAt ℝ 1 sinOf z0 :=
    (p5.add (ph.mul p3)).div (hh.mul hb) (by
      show R (z0.1 / z0.2.1) * R z0.2.2.1 ≠ 0
      rw [hz1, hz2, hz3, q_div_sqrt]; positivity)
  obtain ⟨c0, s0⟩ := cos_sin_z0
  have hne : sinOf z0 + cosOf z0 ≠ 0 := by
    rw [c0, s0]; positivity
  exact ((hsin.sub hcos).div (hsin.add hcos) hne).arctan

theorem parPsi_z0 : parPsi z0 = 0 := by
  obtain ⟨c0, s0⟩ := cos_sin_z0
  unfold parPsi
  rw [c0, s0, sub_self, zero_div, Real.arctan_zero]

theorem lip_parPsi : ∃ K : ℝ, 0 ≤ K ∧ ∃ r > 0, ∀ z : P5, dist z z0 < r →
    |parPsi z| ≤ K * dist z z0 := by
  obtain ⟨K, t, ht, hL⟩ := cd_parPsi.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨K, K.2, r, hr, fun z hz => ?_⟩
  have := hL.dist_le_mul _ (hball hz) _ (hball (Metric.mem_ball_self hr))
  rwa [parPsi_z0, Real.dist_eq, sub_zero] at this

theorem dist_z0_le {M a b g1 g2 r : ℝ} (h1 : |M - codeQ| ≤ r) (h2 : |a - Real.sqrt codeQ| ≤ r)
    (h3 : |b - Real.sqrt codeQ| ≤ r) (h4 : |g1 - codeQ| ≤ r) (h5 : |g2 - codeQ| ≤ r) :
    dist ((M, a, b, g1, g2) : P5) z0 ≤ r := by
  simp only [z0, Prod.dist_eq, Real.dist_eq]
  exact max_le h1 (max_le h2 (max_le h3 (max_le h4 h5)))

/-! ## 三角恒等式与 `inHalf` -/

theorem trig_param {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hpos : 0 < s + c) :
    Real.cos (Real.pi / 4 + Real.arctan ((s - c) / (s + c))) = c ∧
      Real.sin (Real.pi / 4 + Real.arctan ((s - c) / (s + c))) = s := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  have hne : s + c ≠ 0 := hpos.ne'
  have hsq : Real.sqrt (1 + ((s - c) / (s + c)) ^ 2) = Real.sqrt 2 / (s + c) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    nlinarith [hcs, h2]
  rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_arctan,
    Real.sin_arctan, hsq]
  constructor
  · field_simp
    nlinarith [h2]
  · field_simp
    nlinarith [h2]

theorem ring8_inHalf {M a b c s : ℝ} (hM : 0 < M) (ha : 0 < a) (hb : 0 < b)
    (hcs : c ^ 2 + s ^ 2 = 1) (hpos : 0 < s + c) :
    ring8 a b (M / a) (M / b) c s =
      inHalf M (parU (M, a)) (parU (M, b)) (Real.arctan ((s - c) / (s + c))) := by
  rw [inHalf_ring8]
  obtain ⟨ea, eh⟩ := exp_parU hM ha
  obtain ⟨eb, ee⟩ := exp_parU hM hb
  obtain ⟨ec, es⟩ := trig_param hcs hpos
  rw [ea, eh, eb, ee, ec, es]

theorem cos_sin_of {M a b c s : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hh : (M / a) ^ 2 < 1) :
    cosOf (M, a, b, Qp a b c, Qp (M / a) b s) = c ∧
      sinOf (M, a, b, Qp a b c, Qp (M / a) b s) = s := by
  have hRa := R_pos ha
  have hRb := R_pos hb
  have hRh := R_pos hh
  unfold cosOf sinOf Qp
  simp only
  constructor
  · field_simp
    ring
  · field_simp
    ring

end Sphere.Proofs.M549Work
