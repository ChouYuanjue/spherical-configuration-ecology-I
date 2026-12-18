import SphereWork.M543.Cases

/-!
# M543：小放宽量时三个基点的性质

对足够小的正放宽量 `δ`，记 `M = q + δ`。三个基点都接近 `optEight`，满足数值界 `Good`，
是满秩构型；其活跃边与 M534 的行集合相符，由此得到满行秩（左端、反棱柱）或满列秩（右端）。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M543
open Sphere Sphere.Tasks

theorem inHalf_tendsto {p : ℝ → P4} (hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 base)) :
    Tendsto (fun δ => inHalf (p δ).1 (p δ).2.1 (p δ).2.2.1 (p δ).2.2.2) (𝓝[>] (0 : ℝ))
      (𝓝 optEight) := by
  have h := (inHalf_continuous.tendsto base).comp hp
  simp only [base] at h
  rw [inHalf_base] at h
  exact h

/-- 行在编码点附近保持满射。 -/
theorem rows_eventually {S : Set (Fin 8 × Fin 8)} [Fintype S] [DecidableEq S]
    (hsurj : ∀ t : S → ℝ, ∃ u, Tangent optEight u ∧ ∀ q : S, edgeD optEight u q.1.1 q.1.2 = t q)
    {Z : ℝ → Points 8} (hZ : Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 optEight)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), UnitPoints (Z δ) →
      ∀ t : S → ℝ, ∃ v, Tangent (Z δ) v ∧ ∀ q : S, edgeD (Z δ) v q.1.1 q.1.2 = t q :=
  hZ.eventually (rows_near (fun q : S => q.1) hsurj)

theorem M_lt_one : ∀ᶠ δ in 𝓝[>] (0 : ℝ), codeQ + δ < 1 := by
  have hq := q_bounds
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 - codeQ := eventually_lt_nhds (by linarith)
  filter_upwards [nhdsWithin_le_nhds h] with δ hδ
  linarith

/-! ## 反棱柱 -/

theorem good_C : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Good (hA (codeQ + δ, 0, 0, 0)) (hB (codeQ + δ, 0, 0, 0))
    (hH (codeQ + δ, 0, 0, 0)) (hE (codeQ + δ, 0, 0, 0)) (hC (codeQ + δ, 0, 0, 0))
      (hS (codeQ + δ, 0, 0, 0)) := by
  have ht : Tendsto (fun δ : ℝ => ((codeQ + δ, 0, 0, 0) : P4)) (𝓝[>] (0 : ℝ)) (𝓝 base) := by
    have h : Continuous (fun δ : ℝ => ((codeQ + δ, 0, 0, 0) : P4)) := by fun_prop
    have := h.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ht.eventually good_near

/-- 反棱柱的跨环近端边严格小于 `M`。 -/
theorem anti_Qp_lt {M : ℝ} (hM : codeQ < M) (hM1 : M < 1) :
    Qp (Real.sqrt M) (Real.sqrt M) (Real.sqrt 2 / 2) < M := by
  have hq := q_pos
  have hM0 : 0 < M := lt_trans hq hM
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hRR : R (Real.sqrt M) * R (Real.sqrt M) = 1 - M := by
    rw [← sq, R_sq (by rw [Real.sq_sqrt hM0.le]; linarith), Real.sq_sqrt hM0.le]
  unfold Qp
  rw [hRR, ← sq, Real.sq_sqrt hM0.le]
  have h := q_half
  nlinarith

theorem facts_C (hM501 : M501) (hM534 : M534) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (inHalf (codeQ + δ) 0 0 0) ∧
      FullRank (inHalf (codeQ + δ) 0 0 0) ∧ codeQ + δ < 1 ∧
      HasType (inHalf (codeQ + δ) 0 0 0) D4d [8] ∧
      RowFull (inHalf (codeQ + δ) 0 0 0) (codeQ + δ) := by
  let _ : Fintype (Srows ∅) := Fintype.ofFinset S8 (fun p => (mem_S8 p).symm)
  have hcard : Fintype.card (Srows ∅) = 8 := by
    rw [Fintype.card_ofFinset, card_S8]
  have hsurj := surj_full hcard hM534.2.2.1
  have hZt : Tendsto (fun δ : ℝ => inHalf (codeQ + δ) 0 0 0) (𝓝[>] (0 : ℝ)) (𝓝 optEight) := by
    have ht : Tendsto (fun δ : ℝ => ((codeQ + δ, 0, 0, 0) : P4)) (𝓝[>] (0 : ℝ)) (𝓝 base) := by
      have h : Continuous (fun δ : ℝ => ((codeQ + δ, 0, 0, 0) : P4)) := by fun_prop
      have := h.tendsto 0
      simp only [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := inHalf_tendsto ht
    exact h2
  filter_upwards [good_C, rows_eventually hsurj hZt, M_lt_one, antiprism_type hM501 hM534,
    self_mem_nhdsWithin] with δ hG hrows hM1 htype hδ
  have hδ0 : 0 < δ := hδ
  set M := codeQ + δ with hMdef
  have hM : codeQ < M := by rw [hMdef]; linarith
  have hM0 : 0 < M := lt_trans q_pos hM
  have vA : hA (M, 0, 0, 0) = Real.sqrt M := by simp [hA]
  have vB : hB (M, 0, 0, 0) = Real.sqrt M := by simp [hB]
  have vH : hH (M, 0, 0, 0) = Real.sqrt M := by simp [hH]
  have vE : hE (M, 0, 0, 0) = Real.sqrt M := by simp [hE]
  have vC : hC (M, 0, 0, 0) = Real.sqrt 2 / 2 := by simp [hC]
  have vS : hS (M, 0, 0, 0) = Real.sqrt 2 / 2 := by simp [hS]
  rw [vA, vB, vH, vE, vC, vS] at hG
  rw [inHalf_zero] at htype hrows ⊢
  have hah : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0.le
  have hlt := anti_Qp_lt hM hM1
  exact ⟨hG.config, fullRank_ring8 hG, hM1, htype,
    rowFull_of (hrows hG.norm) (actS_C hG hah hah) (actA_C hG hM0 hlt hlt hlt hlt)⟩

/-! ## 曲线端点 -/

theorem curveV_zero (hM538 : M538) :
    Tendsto (fun δ => curveV (codeQ + δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h2 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hM538.1.mul h2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  field_simp

theorem pair_tendsto {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun δ => ((codeQ + δ, g δ) : ℝ × ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (codeQ, 0)) := by
  have h1 : Tendsto (fun δ : ℝ => codeQ + δ) (𝓝[>] (0 : ℝ)) (𝓝 codeQ) := by
    have hc : Continuous (fun δ : ℝ => codeQ + δ) := continuous_const.add continuous_id
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact h1.prodMk_nhds hg

/-- 曲线点上的数值界、定义域、近端边与编码点附近的行满射。 -/
theorem curve_point_facts {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Good (hA (cpt (codeQ + δ) (g δ))) (hB (cpt (codeQ + δ) (g δ)))
      (hH (cpt (codeQ + δ) (g δ))) (hE (cpt (codeQ + δ) (g δ))) (hC (cpt (codeQ + δ) (g δ)))
      (hS (cpt (codeQ + δ) (g δ))) ∧ 0 < codeQ + δ ∧ 0 < cr (codeQ + δ) (g δ) ∧
      0 < cd (codeQ + δ) (g δ) := by
  have ht := pair_tendsto hg
  filter_upwards [ht.eventually curve_good, ht.eventually curve_dom] with δ h1 h2
  exact ⟨h1, h2⟩

theorem curve_tendsto {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun δ => alongCurve (codeQ + δ) (g δ)) (𝓝[>] (0 : ℝ)) (𝓝 optEight) := by
  have hp : Tendsto (fun δ => cpt (codeQ + δ) (g δ)) (𝓝[>] (0 : ℝ)) (𝓝 base) :=
    cpt_tendsto.comp (pair_tendsto hg)
  have h2 := inHalf_tendsto hp
  exact h2

theorem facts_B (hM534 : M534) (hM538 : M538) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (alongCurve (codeQ + δ) 0) ∧
      FullRank (alongCurve (codeQ + δ) 0) ∧ codeQ + δ < 1 ∧
      HasType (alongCurve (codeQ + δ) 0) C2v [4, 2, 2] ∧
      RowFull (alongCurve (codeQ + δ) 0) (codeQ + δ) := by
  let _ : Fintype (Srows {1, 2, 5, 6}) := Fintype.ofFinset S12 (fun p => (mem_S12 p).symm)
  have hcard : Fintype.card (Srows {1, 2, 5, 6}) = 12 := by
    rw [Fintype.card_ofFinset, card_S12]
  have hsurj := surj_full hcard hM534.2.2.2.2.1
  have hg : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
  filter_upwards [curve_point_facts hg, rows_eventually hsurj (curve_tendsto hg), M_lt_one,
    hM538.2.1, self_mem_nhdsWithin] with δ hpt hrows hM1 h538 hδ
  have hδ0 : 0 < δ := hδ
  obtain ⟨hG, hM0, hr, hd⟩ := hpt
  set M := codeQ + δ with hMdef
  have hqM : codeQ < M := by rw [hMdef]; linarith
  obtain ⟨hV0, -, hcurve⟩ := h538
  obtain ⟨hcfg, -, htype, -, -⟩ := hcurve 0 le_rfl hV0.le
  set p := cpt M 0 with hp
  have hX : alongCurve M 0 = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := along_eq M 0
  obtain ⟨c1, c2⟩ := curve_contacts hG hM0 hr hd
  have hah : hA p * hH p = M := hAH p hM0.le
  have hbe : hB p * hE p = M := hBE p hM0.le
  have hBE' : hB p = hE p := by rw [hB_cpt, hE_cpt, cb_zero, ce_zero]
  have hHlt : hH p < Real.sqrt M := by rw [hH_cpt hM0 hd]; exact cd_lt_sqrt hqM
  have hsM := Real.mul_self_sqrt hM0.le
  have hHA : hH p < hA p := by
    have hpH := hG.ph
    have hpA := hG.pa
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [Real.sqrt_nonneg M]
  have hA1 : hA p ^ 2 < 1 := by linarith [hG.ua]
  have h1 : Qp (hA p) (hB p) (hC p) < M := by
    have := Qp_lt hG.ph hHA hA1 hG.pb hG.pc.le
    rw [hBE'] at this ⊢
    linarith [c1]
  have h4 : Qp (hA p) (hE p) (hS p) < M := by
    have := Qp_lt hG.ph hHA hA1 hG.pe hG.ps.le
    rw [← hBE'] at this ⊢
    linarith [c2]
  rw [hX] at hcfg htype hrows ⊢
  exact ⟨hcfg, fullRank_ring8 hG, hM1, htype rfl,
    rowFull_of (hrows hG.norm) (actS_B hG hah hbe c2 c1) (actA_B hG hM0 h1 h4)⟩

theorem facts_A (hM534 : M534) (hM538 : M538) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (alongCurve (codeQ + δ) (curveV (codeQ + δ))) ∧
      FullRank (alongCurve (codeQ + δ) (curveV (codeQ + δ))) ∧ codeQ + δ < 1 ∧
      HasType (alongCurve (codeQ + δ) (curveV (codeQ + δ))) D2 [4, 4] ∧
      ColFull (alongCurve (codeQ + δ) (curveV (codeQ + δ))) (codeQ + δ) := by
  classical
  obtain ⟨κ, hκ, a, hcard, hsurj⟩ := surj_sub (I := {1, 2, 3, 5, 6, 7}) (r := 13)
    hM534.2.2.2.2.2.1
  have hg := curveV_zero hM538
  have hrowsev := (curve_tendsto hg).eventually (rows_near (fun k => (a k).1) hsurj)
  filter_upwards [curve_point_facts hg, hrowsev, M_lt_one, hM538.2.1, self_mem_nhdsWithin] with
    δ hpt hrows hM1 h538 hδ
  obtain ⟨hG, hM0, hr, hd⟩ := hpt
  set M := codeQ + δ with hMdef
  obtain ⟨hV0, hUV, hcurve⟩ := h538
  set V := curveV M with hVdef
  obtain ⟨hcfg, -, -, htype, -⟩ := hcurve V hV0.le le_rfl
  set p := cpt M V with hp
  have hX : alongCurve M V = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := along_eq M V
  obtain ⟨c1, c2⟩ := curve_contacts hG hM0 hr hd
  have hah : hA p * hH p = M := hAH p hM0.le
  have hbe : hB p * hE p = M := hBE p hM0.le
  have hAB : hA p = hB p := by simp only [hA, hB, hp, cpt]; rw [hUV]
  have hHE : hH p = hE p := by simp only [hH, hE, hp, cpt]; rw [hUV]
  have c3 : Qp (hA p) (hE p) (hS p) = M := by
    rw [hAB, ← hHE]
    unfold Qp at c2 ⊢
    linarith [c2]
  rw [hX] at hcfg htype hrows ⊢
  have hfull := fullRank_ring8 hG
  refine ⟨hcfg, hfull, hM1, htype rfl,
    colFull_of hcfg hfull (fun k => (a k).1) hcard (hrows hG.norm) (fun k => ?_)⟩
  obtain ⟨hne, he⟩ := actS_A hG hah hbe c2 c1 c3 (a k).1 (a k).2
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨h, he⟩
  · exact Or.inr ⟨h, by rw [real_inner_comm]; exact he⟩

end Sphere.Work.M543
