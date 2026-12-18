import SphereWork.M541.C.Mid

/-!
# M541（C）：混合权的极限与曲线中点

把 `Mid.lean` 的一维分析应用到 `g(t) = E₁(M, t) + w·E₂(M, t)`，其中 `w = mixW M`。
所需的曲线输入只有：端点参数 `curveV (q + δ)` 为正且趋于零。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M541.C
open Sphere Sphere.Tasks

theorem fact2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
theorem fact4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]

theorem curveEnergy_fun (f : ℝ → ℝ) (M : ℝ) :
    curveEnergy f M = fun v => vdn 0 (EE f) (M, v) := rfl

/-- 权的极限、中点二阶导数为正与中点唯一最低。 -/
theorem mid_main (hV : Tendsto (fun δ => curveV (codeQ + δ)) (𝓝[>] 0) (𝓝 0))
    (hVpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < curveV (codeQ + δ))
    (hc2 : 0 < curveCoef 2 20) (hc4 : 0 < curveCoef 4 (1 / 10) + mixW0 * curveCoef 4 20) :
    Tendsto (fun δ => mixW (codeQ + δ)) (𝓝[>] 0) (𝓝 mixW0) ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < iteratedDeriv 2 (curveEnergy (mixSoft (mixW (codeQ + δ))) (codeQ + δ))
        (curveV (codeQ + δ) / 2) ∧
      ∀ t ∈ Set.Icc 0 (curveV (codeQ + δ)), t ≠ curveV (codeQ + δ) / 2 →
        curveEnergy (mixSoft (mixW (codeQ + δ))) (codeQ + δ) (curveV (codeQ + δ) / 2) <
          curveEnergy (mixSoft (mixW (codeQ + δ))) (codeQ + δ) t := by
  obtain ⟨r, hr, hball⟩ := curve_ball
  have S1 : Smooth4 E1 (Metric.ball (codeQ, 0) r) := EE_smooth hball (softExp_smooth4 _)
  have S2 : Smooth4 E2 (Metric.ball (codeQ, 0) r) := EE_smooth hball (softExp_smooth4 _)
  have hUo : IsOpen (Metric.ball ((codeQ, 0) : ℝ × ℝ) r) := Metric.isOpen_ball
  have hU : Metric.ball ((codeQ, 0) : ℝ × ℝ) r ∈ 𝓝 ((codeQ, 0) : ℝ × ℝ) :=
    Metric.ball_mem_nhds _ hr
  -- 编码点处的值
  have v2a : vdn 2 E1 (codeQ, 0) = 2 * curveCoef 2 (1 / 10) := by
    rw [EE_base hr S1 (by norm_num), curveCoef, fact2]; ring
  have v2b : vdn 2 E2 (codeQ, 0) = 2 * curveCoef 2 20 := by
    rw [EE_base hr S2 (by norm_num), curveCoef, fact2]; ring
  have v4a : vdn 4 E1 (codeQ, 0) = 24 * curveCoef 4 (1 / 10) := by
    rw [EE_base hr S1 (by norm_num), curveCoef, fact4]; ring
  have v4b : vdn 4 E2 (codeQ, 0) = 24 * curveCoef 4 20 := by
    rw [EE_base hr S2 (by norm_num), curveCoef, fact4]; ring
  -- 奇数阶导数在 `v = 0` 处为零
  have odd1 : ∀ M, ((M, 0) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r →
      vdn 1 E1 (M, 0) = 0 ∧ vdn 3 E1 (M, 0) = 0 := fun M hM => EE_odd hball S1 hM
  have odd2 : ∀ M, ((M, 0) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r →
      vdn 1 E2 (M, 0) = 0 ∧ vdn 3 E2 (M, 0) = 0 := fun M hM => EE_odd hball S2 hM
  -- 中点处的斜率
  have ha : Tendsto (fun δ => curveV (codeQ + δ) / 2) (𝓝[>] 0) (𝓝 0) := by
    have := hV.div_const 2
    rwa [zero_div] at this
  have hapos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < curveV (codeQ + δ) / 2 :=
    hVpos.mono fun δ h => by linarith
  have L1 := slope_lim (A := vdn 1 E1) (B := vdn 2 E1) hU (fun M t ht => S1.d1 ht)
    (fun M hM => (odd1 M hM).1) (S1.c2.continuousOn.continuousAt hU) ha hapos
  have L2 := slope_lim (A := vdn 1 E2) (B := vdn 2 E2) hU (fun M t ht => S2.d1 ht)
    (fun M hM => (odd2 M hM).1) (S2.c2.continuousOn.continuousAt hU) ha hapos
  have hc2' : curveCoef 2 20 ≠ 0 := hc2.ne'
  have hlim0 : Tendsto (fun δ => -(vdn 1 E1 (codeQ + δ, curveV (codeQ + δ) / 2) /
      (curveV (codeQ + δ) / 2)) / (vdn 1 E2 (codeQ + δ, curveV (codeQ + δ) / 2) /
      (curveV (codeQ + δ) / 2))) (𝓝[>] 0) (𝓝 mixW0) := by
    have h := L1.neg.div L2 (by rw [v2b]; positivity)
    have hval : -vdn 2 E1 (codeQ, 0) / vdn 2 E2 (codeQ, 0) = mixW0 := by
      rw [v2a, v2b, mixW0]; field_simp
    rw [hval] at h
    exact h
  have mixW_eq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), mixW (codeQ + δ) =
      -(vdn 1 E1 (codeQ + δ, curveV (codeQ + δ) / 2) / (curveV (codeQ + δ) / 2)) /
        (vdn 1 E2 (codeQ + δ, curveV (codeQ + δ) / 2) / (curveV (codeQ + δ) / 2)) := by
    filter_upwards [seg_near hU ha, hapos] with δ hseg hpos
    have hm := hseg (curveV (codeQ + δ) / 2) (le_of_eq (abs_of_pos hpos))
    have e1 : deriv (curveEnergy (softExp (1 / 10)) (codeQ + δ)) (curveV (codeQ + δ) / 2) =
        vdn 1 E1 (codeQ + δ, curveV (codeQ + δ) / 2) := by
      rw [curveEnergy_fun]; exact (S1.d0 hm).deriv
    have e2 : deriv (curveEnergy (softExp 20) (codeQ + δ)) (curveV (codeQ + δ) / 2) =
        vdn 1 E2 (codeQ + δ, curveV (codeQ + δ) / 2) := by
      rw [curveEnergy_fun]; exact (S2.d0 hm).deriv
    rw [mixW, e1, e2, neg_div, neg_div, div_div_div_cancel_right₀ hpos.ne']
  have hlim : Tendsto (fun δ => mixW (codeQ + δ)) (𝓝[>] 0) (𝓝 mixW0) :=
    hlim0.congr' (mixW_eq.mono fun δ h => h.symm)
  refine ⟨hlim, ?_⟩
  -- 第二个原子的斜率为正
  have e_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < vdn 1 E2 (codeQ + δ, curveV (codeQ + δ) / 2) /
      (curveV (codeQ + δ) / 2) :=
    L2.eventually (lt_mem_nhds (by rw [v2b]; positivity))
  -- 四阶导数
  obtain ⟨ρ, hρ, hpos⟩ := pos_near (w0 := mixW0) (S1.c4.continuousAt hU)
    (S2.c4.continuousAt hU) (by rw [v4a, v4b]; linarith)
  have hw : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |mixW (codeQ + δ) - mixW0| < ρ := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds mixW0 hρ)] with δ h
    rwa [Real.dist_eq] at h
  have hN : Metric.ball ((codeQ, 0) : ℝ × ℝ) (min r ρ) ∈ 𝓝 ((codeQ, 0) : ℝ × ℝ) :=
    Metric.ball_mem_nhds _ (lt_min hr hρ)
  filter_upwards [seg_near hN hV, hVpos, hw, e_pos, mixW_eq] with δ hseg hVp hwδ hep hmw
  generalize codeQ + δ = M at hseg hVp hwδ hep hmw ⊢
  generalize curveV M = V at hseg hVp hep hmw ⊢
  generalize mixW M = w at hwδ hmw ⊢
  have hin : ∀ t ∈ Set.Icc 0 V, ((M, t) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r :=
    fun t ht => Metric.ball_subset_ball (min_le_left r ρ)
      (hseg t (by rw [abs_of_nonneg ht.1]; exact ht.2))
  have hnear : ∀ t ∈ Set.Icc 0 V, dist ((M, t) : ℝ × ℝ) (codeQ, 0) < ρ := fun t ht =>
    lt_of_lt_of_le (hseg t (by rw [abs_of_nonneg ht.1]; exact ht.2)) (min_le_right r ρ)
  have h0in := hin 0 ⟨le_rfl, hVp.le⟩
  have hmin := hin (V / 2) ⟨by linarith, by linarith⟩
  have hV2 : 0 < V / 2 := by linarith
  have hy : vdn 1 E2 (M, V / 2) ≠ 0 := by
    have := mul_pos hep hV2
    rw [div_mul_cancel₀ _ hV2.ne'] at this
    exact this.ne'
  have hmid : Dm 1 w (M, V / 2) = 0 := by
    unfold Dm
    rw [hmw]
    field_simp
    ring
  have key := mid_unique (g0 := fun t => Dm 0 w (M, t)) (g1 := fun t => Dm 1 w (M, t))
    (g2 := fun t => Dm 2 w (M, t)) (g3 := fun t => Dm 3 w (M, t))
    (g4 := fun t => Dm 4 w (M, t)) hVp
    (fun t ht => (S1.d0 (hin t ht)).add ((S2.d0 (hin t ht)).const_mul w))
    (fun t ht => (S1.d1 (hin t ht)).add ((S2.d1 (hin t ht)).const_mul w))
    (fun t ht => (S1.d2 (hin t ht)).add ((S2.d2 (hin t ht)).const_mul w))
    (fun t ht => (S1.d3 (hin t ht)).add ((S2.d3 (hin t ht)).const_mul w))
    (by simp only [Dm, (odd1 M h0in).1, (odd2 M h0in).1]; ring)
    (by simp only [Dm, (odd1 M h0in).2, (odd2 M h0in).2]; ring)
    (fun t ht => hpos w hwδ (M, t) (hnear t ht)) hmid
  obtain ⟨k1, k2⟩ := key
  have hfun : curveEnergy (mixSoft w) M = fun t => Dm 0 w (M, t) :=
    funext (curveEnergy_mix w M)
  refine ⟨?_, fun t ht hne => ?_⟩
  · rw [hfun]
    have s0 : ∀ t, ((M, t) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r →
        iteratedDeriv 0 (fun t => Dm 0 w (M, t)) t = Dm 0 w (M, t) := fun t _ => rfl
    have s1 := fun t (ht : ((M, t) : ℝ × ℝ) ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) r) =>
      iter_step (A := Dm 0 w) (B := Dm 1 w) hUo s0
        (fun t ht => (S1.d0 ht).add ((S2.d0 ht).const_mul w)) ht
    have s2 := iter_step (A := Dm 1 w) (B := Dm 2 w) hUo s1
      (fun t ht => (S1.d1 ht).add ((S2.d1 ht).const_mul w)) hmin
    have s2' : iteratedDeriv 2 (fun t => Dm 0 w (M, t)) (V / 2) = Dm 2 w (M, V / 2) := s2
    rw [s2']
    exact k1
  · rw [hfun]
    exact k2 t ht hne

end Sphere.Work.M541.C
