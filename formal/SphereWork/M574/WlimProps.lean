import SphereWork.M574.Orthogonal

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574

open Sphere Sphere.Tasks
open Sphere.Work.M574.ParityEdge

/-- The limiting offset of a near-cube configuration family is a cube velocity. -/
lemma Wlim_cubeVel
    (Y P W : ℕ → Points 8) (Wlim : Points 8) (ε : ℕ → ℝ) {C : ℝ}
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hCpos : 0 < C) (hr' : ∀ n, C * Real.sqrt (ε n) ≤ 1 / 10)
    (hPdef : ∀ n, parityProjection (Y n) = P n)
    (hY : ∀ n i, Y n i = P n i + ε n • W n i)
    (hPlim : ∀ i : Fin 8, Tendsto (fun n => P n i) atTop (𝓝 (cubeRep i)))
    (hWlim : ∀ i : Fin 8, Tendsto (fun n => W n i) atTop (𝓝 (Wlim i)))
    (hunitY : ∀ n, UnitPoints (Y n))
    (hdist : ∀ n, dist (Y n) cubeRep < C * Real.sqrt (ε n))
    (hcentY : ∀ n, Centered (Y n))
    (hsecY : ∀ n, cubeSection (Y n)) :
    cubeVel Wlim := by
  have hPunit : ∀ n, UnitPoints (P n) := by
    intro n
    rw [← hPdef n]
    have hden0 : parityDen (Y n) 0 ≠ 0 :=
      ne_of_gt (ParityAlg.parityDen_pos_of_nearCube
        (mul_pos hCpos (Real.sqrt_pos.mpr (hε0 n))) (hr' n) (hdist n) 0)
    have hden1 : parityDen (Y n) 1 ≠ 0 :=
      ne_of_gt (ParityAlg.parityDen_pos_of_nearCube
        (mul_pos hCpos (Real.sqrt_pos.mpr (hε0 n))) (hr' n) (hdist n) 1)
    exact ParityAlg.unitPoints_parityProjection (Y n) hden0 hden1
  have hPcent : ∀ n, Centered (P n) := by
    intro n
    rw [← hPdef n]
    exact ParityAlg.centered_parityProjection (Y n)
  have hPsec : ∀ n, cubeSection (P n) := by
    intro n
    rw [← hPdef n]
    exact ParityAlg.cubeSection_parityProjection (Y n)
  -- Tangent condition at the cube
  have htan : Tangent cubeRep Wlim := by
    intro i
    -- inner products with P tend to the desired limit
    have hinner : Tendsto (fun n => ⟪P n i, W n i⟫) atTop
        (𝓝 (⟪cubeRep i, Wlim i⟫)) := (hPlim i).inner (hWlim i)
    -- unit norm identity gives inner product = -ε/2 * ||W||^2
    have hinner_eq : ∀ n, ⟪P n i, W n i⟫ =
        - (ε n / 2) * ‖W n i‖ ^ 2 := by
      intro n
      have hεn := hε0 n
      have hnormP := hPunit n i
      have hnormY := hunitY n i
      have hdecomp : Y n i = P n i + ε n • W n i := hY n i
      have hsq := norm_add_sq_real (P n i) (ε n • W n i)
      rw [← hdecomp] at hsq
      rw [hnormY, hnormP] at hsq
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hεn, smul_eq_mul] at hsq
      -- hsq : 1 = 1 + 2 * inner P (ε W) + (ε * ||W||)^2
      have hinner_smul : ⟪P n i, ε n • W n i⟫ = ε n * ⟪P n i, W n i⟫ := by
        rw [inner_smul_right]
      rw [hinner_smul] at hsq
      nlinarith [sq_nonneg ‖W n i‖, hεn, hsq]
    have hlim0 : Tendsto (fun n => -(ε n / 2) * ‖W n i‖ ^ 2) atTop (𝓝 0) := by
      have hbdd : Tendsto (fun n => ‖W n i‖ ^ 2) atTop (𝓝 (‖Wlim i‖ ^ 2)) :=
        (hWlim i).norm.pow 2
      have h := (hε.div_const 2).neg.mul hbdd
      simpa using h
    have hcongr : (fun n => ⟪P n i, W n i⟫) =
        (fun n => -(ε n / 2) * ‖W n i‖ ^ 2) := funext hinner_eq
    have hinner' : Tendsto (fun n => ⟪P n i, W n i⟫) atTop (𝓝 0) := by
      rw [hcongr]; exact hlim0
    exact tendsto_nhds_unique hinner hinner'
  -- Centered
  have hcent : Centered Wlim := by
    have hsum : ∀ n, (∑ i : Fin 8, W n i) = 0 := by
      intro n
      have hYsum : (∑ i : Fin 8, Y n i) = 0 := hcentY n
      have hPsum : (∑ i : Fin 8, P n i) = 0 := hPcent n
      have hdiff : (∑ i : Fin 8, (Y n i - P n i)) = 0 := by
        rw [Finset.sum_sub_distrib, hYsum, hPsum, sub_zero]
      have hWdef : ∀ i : Fin 8, W n i = (ε n)⁻¹ • (Y n i - P n i) := by
        intro i
        have hsub : Y n i - P n i = ε n • W n i := by
          rw [hY n i]; abel
        rw [hsub, smul_smul, inv_mul_cancel₀ (hε0 n).ne', one_smul]
      have hW : (∑ i : Fin 8, W n i) =
          (ε n)⁻¹ • (∑ i : Fin 8, (Y n i - P n i)) := by
        calc (∑ i : Fin 8, W n i)
            = ∑ i : Fin 8, (ε n)⁻¹ • (Y n i - P n i) := by
                apply Finset.sum_congr rfl; intro i _; exact hWdef i
          _ = (ε n)⁻¹ • (∑ i : Fin 8, (Y n i - P n i)) := by
                rw [Finset.smul_sum]
      rw [hW, hdiff, smul_zero]
    have hlim : Tendsto (fun n => ∑ i : Fin 8, W n i) atTop
        (𝓝 (∑ i : Fin 8, Wlim i)) := by
      have hterm : ∀ i : Fin 8, Tendsto (fun n => W n i) atTop (𝓝 (Wlim i)) :=
        fun i => hWlim i
      have := tendsto_sum_finset (s := (Finset.univ : Finset (Fin 8)))
        (f := fun i n => W n i) (a := fun i => Wlim i) (fun i _ => hterm i)
      simpa using this
    have h0 : Tendsto (fun n => ∑ i : Fin 8, W n i) atTop (𝓝 0) := by
      have : (fun n => ∑ i : Fin 8, W n i) = fun _ => 0 := funext hsum
      rw [this]; exact tendsto_const_nhds
    have heq := tendsto_nhds_unique hlim h0
    simpa [Centered] using heq
  -- cubeSection
  have hsec : cubeSection Wlim := by
    intro a b
    have hterm : ∀ n, (∑ i : Fin 8,
        cubeSigns i a * W n i b) = (∑ i : Fin 8, cubeSigns i b * W n i a) := by
      intro n
      have hYsec := hsecY n a b
      have hPsecn := hPsec n a b
      have hdiff : (∑ i : Fin 8, (cubeSigns i a * (Y n i b - P n i b))) =
          (∑ i : Fin 8, (cubeSigns i b * (Y n i a - P n i a))) := by
        have h1 : (∑ i : Fin 8, cubeSigns i a * (Y n i b - P n i b)) =
            (∑ i : Fin 8, cubeSigns i a * Y n i b) -
              (∑ i : Fin 8, cubeSigns i a * P n i b) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        have h2 : (∑ i : Fin 8, cubeSigns i b * (Y n i a - P n i a)) =
            (∑ i : Fin 8, cubeSigns i b * Y n i a) -
              (∑ i : Fin 8, cubeSigns i b * P n i a) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [h1, h2, hYsec, hPsecn]
      have hWn : ∀ i, Y n i b - P n i b = ε n * W n i b ∧
          Y n i a - P n i a = ε n * W n i a := by
        intro i
        constructor
        · have := congrArg (fun x : E => x b) (hY n i)
          simp [PiLp.smul_apply, smul_eq_mul] at this ⊢
          linarith
        · have := congrArg (fun x : E => x a) (hY n i)
          simp [PiLp.smul_apply, smul_eq_mul] at this ⊢
          linarith
      have hfac : (∑ i : Fin 8, cubeSigns i a * (Y n i b - P n i b)) =
          ε n * (∑ i : Fin 8, cubeSigns i a * W n i b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [(hWn i).1]; ring
      have hfac2 : (∑ i : Fin 8, cubeSigns i b * (Y n i a - P n i a)) =
          ε n * (∑ i : Fin 8, cubeSigns i b * W n i a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [(hWn i).2]; ring
      have hεne : ε n ≠ 0 := (hε0 n).ne'
      have := hdiff
      rw [hfac, hfac2] at this
      exact mul_left_cancel₀ hεne this
    have hlim1 : Tendsto (fun n => ∑ i : Fin 8, cubeSigns i a * W n i b) atTop
        (𝓝 (∑ i : Fin 8, cubeSigns i a * Wlim i b)) := by
      have hterm : ∀ i : Fin 8, Tendsto (fun n => cubeSigns i a * W n i b) atTop
          (𝓝 (cubeSigns i a * Wlim i b)) := by
        intro i
        have hcont : Continuous (fun x : E => x b) :=
          PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) b
        exact (tendsto_const_nhds).mul (Tendsto.comp (hcont.tendsto (Wlim i)) (hWlim i))
      have := tendsto_sum_finset (Finset.univ : Finset (Fin 8)) (fun i _ => hterm i)
      simpa using this
    have hlim2 : Tendsto (fun n => ∑ i : Fin 8, cubeSigns i b * W n i a) atTop
        (𝓝 (∑ i : Fin 8, cubeSigns i b * Wlim i a)) := by
      have hterm : ∀ i : Fin 8, Tendsto (fun n => cubeSigns i b * W n i a) atTop
          (𝓝 (cubeSigns i b * Wlim i a)) := by
        intro i
        have hcont : Continuous (fun x : E => x a) :=
          PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) a
        exact (tendsto_const_nhds).mul (Tendsto.comp (hcont.tendsto (Wlim i)) (hWlim i))
      have := tendsto_sum_finset (Finset.univ : Finset (Fin 8)) (fun i _ => hterm i)
      simpa using this
    have hcongr : (fun n => ∑ i : Fin 8, cubeSigns i a * W n i b) =
        (fun n => ∑ i : Fin 8, cubeSigns i b * W n i a) := funext hterm
    have hlim2' : Tendsto (fun n => ∑ i : Fin 8, cubeSigns i a * W n i b) atTop
        (𝓝 (∑ i : Fin 8, cubeSigns i b * Wlim i a)) := by
      rw [hcongr]; exact hlim2
    exact tendsto_nhds_unique hlim1 hlim2'
  exact ⟨htan, hcent, hsec⟩

/-- Under the two vanishing row directions and vanishing frame derivative, the
limiting offset is fixed; orthogonality to fixed velocities forces it to be zero. -/
theorem Wlim_eq_zero
    (hM572 : M572) (Wlim : Points 8)
    (hvel : cubeVel Wlim)
    (hrows : ∃ a b : Fin 3, a ≠ b ∧
      (∀ i : Fin 4, cubeRow a Wlim i = 0) ∧
      (∀ i : Fin 4, cubeRow b Wlim i = 0))
    (hframe : ∀ a b : Fin 3, a ≠ b →
      (∑ i : Fin 8, (cubeRep i a * Wlim i b + Wlim i a * cubeRep i b)) = 0)
    (horth : ∀ w : Points 8, cubeFixedV w →
      (∑ i : Fin 8, ⟪Wlim i, w i⟫) = 0) :
    Wlim = 0 := by
  obtain ⟨a, b, hab, ha, hb⟩ := hrows
  -- pick the third coordinate k
  have hk : ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by
    fin_cases a <;> fin_cases b <;> simp_all <;>
      first
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  obtain ⟨k, hka, hkb⟩ := hk
  have hrow : ∀ c : Fin 3, c ≠ k → ∀ i : Fin 4,
      cubeRow c Wlim i = cubeRow c Wlim 0 := by
    intro c hck i
    have hca : c = a ∨ c = b := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases k <;> simp_all
    rcases hca with rfl | rfl
    · rw [ha i, ha 0]
    · rw [hb i, hb 0]
  have hframe' : ∀ c d : Fin 3, c ≠ d →
      (∑ i : Fin 8, (cubeRep i c * Wlim i d + Wlim i c * cubeRep i d)) = 0 :=
    hframe
  have hfix : cubeFixedV Wlim := by
    intro i j hij c
    unfold signedCoordV
    exact hM572.2 Wlim k hvel hrow hframe' i j hij c
  have horthW := horth Wlim hfix
  have hnorm : (∑ i : Fin 8, ‖Wlim i‖ ^ 2) = 0 := by
    have hpt : ∀ i : Fin 8, ⟪Wlim i, Wlim i⟫ = ‖Wlim i‖ ^ 2 := by
      intro i; rw [real_inner_self_eq_norm_sq]
    calc (∑ i : Fin 8, ‖Wlim i‖ ^ 2)
        = ∑ i : Fin 8, ⟪Wlim i, Wlim i⟫ := by
          apply Finset.sum_congr rfl; intro i _; rw [hpt i]
      _ = 0 := horthW
  have hzero : ∀ i : Fin 8, Wlim i = 0 := by
    intro i
    have hi : ‖Wlim i‖ ^ 2 = 0 := by
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 8)), 0 ≤ ‖Wlim j‖ ^ 2 :=
        fun j _ => sq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hnorm i (Finset.mem_univ i)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hi
    exact norm_eq_zero.mp this
  funext i
  exact hzero i

end Sphere.Work.M574
