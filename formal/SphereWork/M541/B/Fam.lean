import SphereWork.M541.B.Active
import SphereWork.M541.B.Root

/-!
# M541（B）：曲线归约对混合权一致

`inHalf` 的能量 `F (mixSoft w) = F f₁ + w F f₂` 关于 `w` 仿射，故两个高度方向的二阶导数为负
在正权闭区间两端成立时在整个区间成立。由此 M538 第三部分的局部条件 `LocalOK` 对区间一致，
再按原证明把受限最低者归约到约束曲线上。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M541.B
open Sphere Sphere.Tasks

abbrev f1 : ℝ → ℝ := softExp (1 / 10)
abbrev f2 : ℝ → ℝ := softExp 20

theorem F_mix (w : ℝ) (p : P4) : F (mixSoft w) p = F f1 p + w * F f2 p := by
  unfold F Energy dot mixSoft
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

theorem softExp_smooth (s : ℝ) : ∀ t < 1, ContDiffAt ℝ 2 (softExp s) t := by
  intro t _
  unfold softExp
  fun_prop

theorem mix_smooth (w : ℝ) : ∀ t < 1, ContDiffAt ℝ 2 (mixSoft w) t := by
  intro t _
  unfold mixSoft softExp
  fun_prop

theorem F_contDiff {f : ℝ → ℝ} {ε : ℝ}
    (hgood : ∀ p, dist p base < ε → Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
    (hf : ∀ t < 1, ContDiffAt ℝ 2 f t) : ContDiffOn ℝ 2 (F f) (Metric.ball base ε) := by
  intro p hp
  have hG := hgood p hp
  have h1 : ContDiffAt ℝ 2 (Fc f) p := cd_Fc hf hG
  have h2 : F f =ᶠ[𝓝 p] Fc f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
    exact F_eq_Fc f (hgood q hq)
  exact (h1.congr_of_eventuallyEq h2).contDiffWithinAt

/-- 混合能量二阶导数的线性。 -/
theorem D2_mix_apply {ε : ℝ}
    (hgood : ∀ p, dist p base < ε → Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
    (w : ℝ) {x : P4} (hx : x ∈ Metric.ball base ε) (u : P4) :
    fderiv ℝ (fderiv ℝ (F (mixSoft w))) x u u =
      fderiv ℝ (fderiv ℝ (F f1)) x u u + w * fderiv ℝ (fderiv ℝ (F f2)) x u u := by
  have h1 := F_contDiff hgood (softExp_smooth (1 / 10))
  have h2 := F_contDiff hgood (softExp_smooth 20)
  have hU : IsOpen (Metric.ball base ε) := Metric.isOpen_ball
  have d1 : ∀ p ∈ Metric.ball base ε, DifferentiableAt ℝ (F f1) p := fun p hp =>
    ((h1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num))
  have d2 : ∀ p ∈ Metric.ball base ε, DifferentiableAt ℝ (F f2) p := fun p hp =>
    ((h2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num))
  have e1 : ContDiffOn ℝ 1 (fderiv ℝ (F f1)) (Metric.ball base ε) :=
    h1.fderiv_of_isOpen hU (by norm_num)
  have e2 : ContDiffOn ℝ 1 (fderiv ℝ (F f2)) (Metric.ball base ε) :=
    h2.fderiv_of_isOpen hU (by norm_num)
  have dd1 : DifferentiableAt ℝ (fderiv ℝ (F f1)) x :=
    (e1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have dd2 : DifferentiableAt ℝ (fderiv ℝ (F f2)) x :=
    (e2.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hfun : F (mixSoft w) = fun p => F f1 p + w * F f2 p := funext (F_mix w)
  have hev : fderiv ℝ (F (mixSoft w)) =ᶠ[𝓝 x]
      fun p => fderiv ℝ (F f1) p + w • fderiv ℝ (F f2) p := by
    filter_upwards [hU.mem_nhds hx] with p hp
    rw [hfun, fderiv_fun_add (d1 p hp) ((d2 p hp).const_mul w), fderiv_const_mul (d2 p hp)]
  have dd2' : DifferentiableAt ℝ (fun y => w • fderiv ℝ (F f2) y) x := dd2.const_smul w
  rw [hev.fderiv_eq, fderiv_fun_add dd1 dd2', fderiv_fun_const_smul dd2]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- 高度系数关于权仿射。 -/
theorem heightCoef_mix (w : ℝ) :
    heightCoef (mixSoft w) codeQ = heightCoef f1 codeQ + w * heightCoef f2 codeQ := by
  obtain ⟨ε, hε, hgood⟩ := good_ball
  have hb : base ∈ Metric.ball base ε := Metric.mem_ball_self hε
  have hU : IsOpen (Metric.ball base ε) := Metric.isOpen_ball
  rw [← (base_D2 hU (F_contDiff hgood (mix_smooth w)) hb).1,
    ← (base_D2 hU (F_contDiff hgood (softExp_smooth (1 / 10))) hb).1,
    ← (base_D2 hU (F_contDiff hgood (softExp_smooth 20)) hb).1]
  exact D2_mix_apply hgood w hb wx

theorem affine_lt {a b m w w1 w2 : ℝ} (hw : w ∈ Set.Icc w1 w2) (h1 : a + w1 * b < m)
    (h2 : a + w2 * b < m) : a + w * b < m := by
  rcases le_or_gt 0 b with hb | hb
  · nlinarith [hw.2]
  · nlinarith [hw.1]

/-- 局部条件对区间一致。 -/
theorem localOK_fam {w1 w2 : ℝ}
    (hn1 : heightCoef (mixSoft w1) codeQ < 0) (hn2 : heightCoef (mixSoft w2) codeQ < 0) :
    ∃ ε, ∀ w ∈ Set.Icc w1 w2, LocalOK (mixSoft w) ε := by
  obtain ⟨ε1, h1⟩ := localOK_exists (mix_smooth w1) hn1
  obtain ⟨ε2, h2⟩ := localOK_exists (mix_smooth w2) hn2
  have he1 := h1.pos
  have he2 := h2.pos
  refine ⟨min ε1 ε2, fun w hw => ⟨lt_min he1 he2, (min_le_left _ _).trans h1.le, ?_, ?_, ?_, ?_⟩⟩
  · exact fun p hp => h1.good p (lt_of_lt_of_le hp (min_le_left _ _))
  · exact F_contDiff (fun p hp => h1.good p (lt_of_lt_of_le hp (min_le_left _ _))) (mix_smooth w)
  · intro p hp
    have hp1 : p ∈ Metric.ball base ε1 := lt_of_lt_of_le hp (min_le_left _ _)
    have hp2 : p ∈ Metric.ball base ε2 := lt_of_lt_of_le hp (min_le_right _ _)
    have a1 := h1.negx p hp1
    have a2 := h2.negx p hp2
    rw [D2_mix_apply h1.good w1 hp1] at a1
    rw [D2_mix_apply h2.good w2 hp2] at a2
    rw [D2_mix_apply h1.good w hp1]
    generalize fderiv ℝ (fderiv ℝ (F f1)) p wx wx = A at a1 a2 ⊢
    generalize fderiv ℝ (fderiv ℝ (F f2)) p wx wx = B at a1 a2 ⊢
    exact affine_lt hw a1 a2
  · intro p hp
    have hp1 : p ∈ Metric.ball base ε1 := lt_of_lt_of_le hp (min_le_left _ _)
    have hp2 : p ∈ Metric.ball base ε2 := lt_of_lt_of_le hp (min_le_right _ _)
    have a1 := h1.negy p hp1
    have a2 := h2.negy p hp2
    rw [D2_mix_apply h1.good w1 hp1] at a1
    rw [D2_mix_apply h2.good w2 hp2] at a2
    rw [D2_mix_apply h1.good w hp1]
    generalize fderiv ℝ (fderiv ℝ (F f1)) p wy wy = A at a1 a2 ⊢
    generalize fderiv ℝ (fderiv ℝ (F f2)) p wy wy = B at a1 a2 ⊢
    exact affine_lt hw a1 a2

/-- 受限最低者落在曲线上（对区间内的权一致）。 -/
theorem part3_fam {w1 w2 : ℝ} (hw12 : w1 ≤ w2)
    (hfam : ∃ C2 : ℝ, 0 < C2 ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ w ∈ Set.Icc w1 w2,
      ∀ X : Points 8, capMin (mixSoft w) (codeQ + δ) X → ∃ u v ψ : ℝ,
        |u| + |v| + |ψ| ≤ C2 * δ ∧ shape X = shape (inHalf (codeQ + δ) u v ψ))
    (hn1 : heightCoef (mixSoft w1) codeQ < 0) (hn2 : heightCoef (mixSoft w2) codeQ < 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ w ∈ Set.Icc w1 w2, ∀ X : Points 8,
      capMin (mixSoft w) (codeQ + δ) X →
      ∃ v, 0 ≤ v ∧ v ≤ curveV (codeQ + δ) ∧ shape X = shape (alongCurve (codeQ + δ) v) := by
  obtain ⟨ε, hLf⟩ := localOK_fam hn1 hn2
  have hε := (hLf w1 ⟨le_rfl, hw12⟩).pos
  obtain ⟨C, hC, hev⟩ := hfam
  obtain ⟨η, hη, hb⟩ := box_exists (show (0 : ℝ) < 1 / 2 by norm_num)
  have hm : 0 < min (ε / 8) η := lt_min (by positivity) hη
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < ε / 8 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ < min (ε / 8) η := by
    have ht : Tendsto (fun δ : ℝ => C * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (fun δ : ℝ => C * δ) (𝓝 (0 : ℝ)) (𝓝 (C * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ht.eventually (eventually_lt_nhds hm)
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [hev, h1, h2, h3, root_spec (by norm_num) le_rfl hη hb] with δ hX hδ1 hδ2 hδ0
    hroot
  intro w hw X hXmin
  have hL := hLf w hw
  obtain ⟨u, v, ψ, hsum, hshape⟩ := hX w hw X hXmin
  obtain ⟨u', v', ψ', hv0, hvu, hsum', hshape'⟩ := reduce (codeQ + δ) u v ψ
  have hYmin : capMin (mixSoft w) (codeQ + δ) (inHalf (codeQ + δ) u' v' ψ') :=
    capMin_shape hXmin (hshape.trans hshape')
  have hsmall : |u'| + |v'| + |ψ'| < ε / 8 := by
    rw [hsum']; linarith [min_le_left (ε / 8) η]
  have hsmallη : |u'| + |v'| + |ψ'| < η := by
    rw [hsum']; linarith [min_le_right (ε / 8) η]
  have a1 := abs_nonneg u'; have a2 := abs_nonneg v'; have a3 := abs_nonneg ψ'
  have hu : |u'| < ε / 8 := by linarith
  have hv : |v'| < ε / 8 := by linarith
  have hψ : |ψ'| < ε / 8 := by linarith
  have hM : |codeQ + δ - codeQ| < ε / 8 := by
    rw [add_sub_cancel_left, abs_of_pos hδ0]; exact hδ1
  have c1 := active_x hL hM hu hv hψ hv0 hvu hYmin
  have c2 := active_y hL hM hu hv hψ hv0 hvu hYmin
  have hG := hL.good (codeQ + δ, u', v', ψ') (p_dist hε hM hψ
    (by rw [abs_lt] at hu ⊢; constructor <;> linarith)
    (by rw [abs_lt] at hv ⊢; constructor <;> linarith))
  obtain ⟨hU, hΨ⟩ := solve_curve hG (by linarith [hL.le]) c1 c2
  obtain ⟨hV0, hVη, hgV, -, -, hMbox⟩ := hroot
  have hanti := g_strictAnti (by norm_num) hb hMbox
  have hvη : v' < η := by
    have : v' = |v'| := (abs_of_nonneg hv0).symm
    linarith
  have hvV : v' ≤ curveV (codeQ + δ) := by
    by_contra hlt
    rw [not_le] at hlt
    have := hanti ⟨hV0.le, hVη⟩ ⟨hv0, hvη⟩ hlt
    simp only [gfun] at this hgV
    rw [← hU] at this
    linarith
  refine ⟨v', hv0, hvV, ?_⟩
  rw [hshape, hshape']
  unfold alongCurve
  rw [← hU, ← hΨ]

end Sphere.Work.M541.B
