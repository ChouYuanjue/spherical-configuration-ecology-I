import SphereWork.M538.Active
import SphereWork.M538.Part2

/-!
# M538：受限最低者落在曲线上

由 M537 把受限最低者写成 `inHalf M u v ψ`，参数之和不超过 `Cδ`；用三个对称换成
`u ≥ v ≥ 0` 的代表。高度二次系数为负时两条近端边都取等，解出 `u = curveU M v`、
`ψ = curvePsi M v`；`u ≥ v` 又给出 `v ≤ curveV M`。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M538
open Sphere Sphere.Tasks

theorem part3 (hM537 : M537) : ∀ (k : ℕ) (f : ℝ → ℝ), FiniteSpectrum f k →
    heightCoef f codeQ < 0 →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X : Points 8, capMin f (codeQ + δ) X →
      ∃ v, 0 ≤ v ∧ v ≤ curveV (codeQ + δ) ∧ shape X = shape (alongCurve (codeQ + δ) v) := by
  intro k f hspec hneg
  have hf := smooth_of_spec hspec
  obtain ⟨ε, hL⟩ := localOK_exists hf hneg
  have hε := hL.pos
  obtain ⟨C, hC, hev⟩ := hM537 k f hspec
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
  intro X hXmin
  obtain ⟨u, v, ψ, hsum, hshape⟩ := hX X hXmin
  obtain ⟨u', v', ψ', hv0, hvu, hsum', hshape'⟩ := reduce (codeQ + δ) u v ψ
  have hYmin : capMin f (codeQ + δ) (inHalf (codeQ + δ) u' v' ψ') :=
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

end Sphere.Work.M538
