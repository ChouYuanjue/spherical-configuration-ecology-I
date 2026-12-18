import SphereWork.M541.A.Fam
import SphereWork.M541.B.Fam
import SphereWork.M541.C.MidMain

/-!
# M541：两个原子在曲线内部选取手性半转构型

取含 `mixW0` 的正权闭区间 `[w₁, w₂]`，使两端的高度系数仍为负（M540 的最后一项）。
`A/Fam` 对区间内的权一致地给出 M537 的半转位移估计，`B/Fam` 再一致地把受限最低者
归约到约束曲线上（M538 第三部分的论证）。`C/MidMain` 给出 `mixW (q + δ) → mixW0`，
中点二阶导数为正，以及混合势沿曲线的能量在中点取唯一最低值。由于 `mixW (q + δ)` 最终
落在区间内，受限最低者必是曲线中点；反向由紧性存在最低者，再用全等不变性。

存在性 `capMin_exists` 与 `curveV_to_zero` 取自本人已合并的 `SphereWork/M539/`
（PR #821）中 `Exist.lean` 与 `CaseCurve.lean` 的同名引理。
-/

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace

namespace Sphere.Work.M541
open Sphere Sphere.Tasks

/-! ## 存在与端点参数 -/

theorem energy_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun Z : Points 8 => Energy (dot f) Z) := by
  unfold Energy dot
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact hf.comp ((continuous_apply i).inner (continuous_apply j))

theorem capMin_exists {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : M < 1) {Y : Points 8}
    (hY : Configuration Y) (hYM : MaxLe Y M) : ∃ Z : Points 8, capMin f M Z := by
  set K : Set (Points 8) := {Z | (∀ i, ‖Z i‖ = 1) ∧ MaxLe Z M} with hK
  have hclosed : IsClosed K := by
    have h1 : IsClosed {Z : Points 8 | ∀ i, ‖Z i‖ = 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_eq ((continuous_apply i).norm) continuous_const
    have h2 : IsClosed {Z : Points 8 | MaxLe Z M} := by
      simp only [MaxLe, Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le ((continuous_apply i).inner (continuous_apply j)) continuous_const
    exact h1.inter h2
  have hsub : K ⊆ Metric.closedBall 0 1 := by
    intro Z hZ
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [hZ.1 i]
  have hcpt : IsCompact K := (isCompact_closedBall 0 1).of_isClosed_subset hclosed hsub
  have hne : K.Nonempty := ⟨Y, hY.2, hYM⟩
  obtain ⟨Z, hZK, hZmin⟩ := hcpt.exists_isMinOn hne (energy_continuous hf).continuousOn
  refine ⟨Z, ⟨fun i j hij => ?_, hZK.1⟩, hZK.2, fun W hW hWM => hZmin ⟨hW.2, hWM⟩⟩
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with h | h
  · have := hZK.2 i j h
    rw [hij, real_inner_self_eq_norm_sq, hZK.1 j] at this
    linarith
  · have := hZK.2 j i h
    rw [← hij, real_inner_self_eq_norm_sq, hZK.1 i] at this
    linarith

theorem curveV_to_zero
    (hT : Tendsto (fun δ => curveV (codeQ + δ) / δ) (𝓝[>] (0 : ℝ)) (𝓝 eightL)) :
    Tendsto (fun δ => curveV (codeQ + δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h2 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hT.mul h2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  field_simp

theorem mixSoft_continuous (w : ℝ) : Continuous (mixSoft w) := by
  unfold mixSoft softExp
  fun_prop

/-! ## 高度系数 -/

theorem heightCoef_alpha (s : ℝ) : heightCoef (softExp s) codeQ = eightAlpha s * codeQ / 2 := by
  have hq := C.q_pos
  unfold eightAlpha
  field_simp

theorem heightCoef_mix_alpha (w : ℝ) :
    heightCoef (mixSoft w) codeQ = codeQ / 2 * (eightAlpha (1 / 10) + w * eightAlpha 20) := by
  rw [B.heightCoef_mix]
  have h1 := heightCoef_alpha (1 / 10)
  have h2 := heightCoef_alpha 20
  generalize heightCoef (softExp (1 / 10)) codeQ = a at h1 ⊢
  generalize heightCoef (softExp 20) codeQ = b at h2 ⊢
  rw [h1, h2]
  ring

/-! ## 主定理 -/

theorem m541 (hM519 : M519) (hM534 : M534) (hM535 : M535) (hM538 : M538) (hM540 : M540) :
    M541 := by
  obtain ⟨-, -, -, -, h5, -, -, -, -, -, hw0, hc4, hα⟩ := hM540
  obtain ⟨hT, hev2, -⟩ := hM538
  have hV0 := curveV_to_zero hT
  have hVpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < curveV (codeQ + δ) := hev2.mono fun δ h => h.1
  obtain ⟨hlim, hmain⟩ := C.mid_main hV0 hVpos (by linarith) (by linarith)
  -- 含 `mixW0` 的权区间
  set ρ0 := min (mixW0 / 2) (1 / 10 / (|eightAlpha 20| + 1)) with hρ0
  have hρa : 0 < |eightAlpha 20| + 1 := by positivity
  have hρpos : 0 < ρ0 := lt_min (by linarith) (by positivity)
  have hρ1 : ρ0 ≤ mixW0 / 2 := min_le_left _ _
  have hρ2 : ρ0 * (|eightAlpha 20| + 1) ≤ 1 / 10 := by
    have := min_le_right (mixW0 / 2) (1 / 10 / (|eightAlpha 20| + 1))
    rw [← hρ0] at this
    rwa [le_div_iff₀ hρa] at this
  have hw1 : 0 < mixW0 - ρ0 := by linarith
  have hw12 : mixW0 - ρ0 ≤ mixW0 + ρ0 := by linarith
  have hn : ∀ w, |w - mixW0| ≤ ρ0 → heightCoef (mixSoft w) codeQ < 0 := by
    intro w hw
    rw [heightCoef_mix_alpha]
    have hq := C.q_pos
    have h1 : |(w - mixW0) * eightAlpha 20| ≤ ρ0 * |eightAlpha 20| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    have h2 := le_abs_self ((w - mixW0) * eightAlpha 20)
    have h3 : eightAlpha (1 / 10) + w * eightAlpha 20 < 0 := by nlinarith
    nlinarith
  have hn1 := hn (mixW0 - ρ0) (by rw [show mixW0 - ρ0 - mixW0 = -ρ0 by ring, abs_neg,
    abs_of_pos hρpos])
  have hn2 := hn (mixW0 + ρ0) (by rw [show mixW0 + ρ0 - mixW0 = ρ0 by ring, abs_of_pos hρpos])
  have hp3 := B.part3_fam hw12 (A.m537_fam hM519 hM534 hM535 hw1 hw12) hn1 hn2
  refine ⟨hlim, ?_⟩
  have hwI : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |mixW (codeQ + δ) - mixW0| < ρ0 := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds mixW0 hρpos)] with δ h
    rwa [Real.dist_eq] at h
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [hmain, hp3, hev2, hwI, hsmall, self_mem_nhdsWithin] with δ hm h3 h2 hw hδ
    (hδ0 : 0 < δ)
  dsimp only
  obtain ⟨hpos2, hmin⟩ := hm
  obtain ⟨hVp, -, hfeas⟩ := h2
  have hwmem : mixW (codeQ + δ) ∈ Set.Icc (mixW0 - ρ0) (mixW0 + ρ0) := by
    rw [abs_lt] at hw
    exact ⟨by linarith, by linarith⟩
  have hY := hfeas (curveV (codeQ + δ) / 2) (by linarith) (by linarith)
  have hYc : Configuration (alongCurve (codeQ + δ) (curveV (codeQ + δ) / 2)) := hY.1
  have hYM : MaxLe (alongCurve (codeQ + δ) (curveV (codeQ + δ) / 2)) (codeQ + δ) := hY.2.1
  -- 受限最低者必是曲线中点
  have fwd : ∀ X : Points 8, capMin (mixSoft (mixW (codeQ + δ))) (codeQ + δ) X →
      shape X = shape (alongCurve (codeQ + δ) (curveV (codeQ + δ) / 2)) := by
    intro X hX
    obtain ⟨v, hv0, hvV, hsh⟩ := h3 _ hwmem X hX
    have hle := hX.2.2 _ hYc hYM
    rw [C.energy_shape _ hsh] at hle
    by_contra hne
    have hvne : v ≠ curveV (codeQ + δ) / 2 := fun h => hne (by rw [hsh, h])
    have hlt := hmin v ⟨hv0, hvV⟩ hvne
    unfold curveEnergy at hlt
    linarith
  refine ⟨by linarith [hwmem.1], hpos2, fun X hX => ⟨fwd X, fun hsh => ?_⟩⟩
  have hq := C.q_bounds
  obtain ⟨Z, hZ⟩ := capMin_exists (mixSoft_continuous (mixW (codeQ + δ)))
    (show codeQ + δ < 1 by linarith) hYc hYM
  exact C.capMin_shape hZ ((fwd Z hZ).trans hsh.symm)

end Sphere.Work.M541
