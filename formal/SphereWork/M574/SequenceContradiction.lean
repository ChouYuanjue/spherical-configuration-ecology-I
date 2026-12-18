import SphereWork.M574.WlimProps
import SphereWork.M574.SeqAux

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574

open Sphere Sphere.Tasks
open Sphere.Work.M574.ParityEdge
open Sphere.Work.M574.M2

/-- Eventual vanishing of a function which is eventually zero. -/
lemma seq_tendsto_zero_of_eventually {f : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, f n = 0) : Tendsto f atTop (𝓝 0) := by
  have h' : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] f := h.mono (fun n hn => hn.symm)
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' h'

/-- Coordinates of `parityProjection` tend to the cube if `cubeA`, `cubeD` are `o(1)`. -/
lemma seq_parityProjection_tendsto_cubeRep
    (Y : ℕ → Points 8) (ε : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hε : Tendsto ε atTop (𝓝 0))
    (hA : ∀ n, ‖cubeA (Y n)‖ ≤ C * ε n)
    (hD : ∀ n, ‖cubeD (Y n)‖ ≤ C * Real.sqrt (ε n)) :
    ∀ i : Fin 8, Tendsto (fun n => parityProjection (Y n) i) atTop (𝓝 (cubeRep i)) := by
  have hsqrt : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hε
    simpa [Function.comp_def] using h
  have hboundlim : Tendsto (fun n => 3 * (C * ε n + C * Real.sqrt (ε n)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => C * ε n) atTop (𝓝 (C * 0)) := hε.const_mul C
    have h2 : Tendsto (fun n => C * Real.sqrt (ε n)) atTop (𝓝 (C * 0)) := hsqrt.const_mul C
    have := (h1.add h2).const_mul 3
    simpa using this
  have hdistlim : Tendsto (fun n => dist (parityProjection (Y n)) cubeRep) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ hboundlim
    refine Eventually.of_forall (fun n => ?_)
    calc dist (parityProjection (Y n)) cubeRep
        ≤ 3 * (‖cubeA (Y n)‖ + ‖cubeD (Y n)‖) :=
          ParityAlg.dist_parityProjection_cubeRep_le (Y n)
      _ ≤ 3 * (C * ε n + C * Real.sqrt (ε n)) := by
          have := hA n; have := hD n
          gcongr
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hdistlim
  refine Eventually.of_forall (fun n => ?_)
  have h1 : ‖parityProjection (Y n) i - cubeRep i‖ =
      dist (parityProjection (Y n) i) (cubeRep i) := by
    rw [dist_eq_norm]
  rw [h1]
  exact dist_le_pi_dist (parityProjection (Y n)) cubeRep i

/-- `parityR` is invariant under `parityProjection`. -/
lemma seq_parityR_parityProjection (X : Points 8) (q : ℝ) (a : Fin 3)
    (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    parityR q (parityProjection X) a = parityR q X a := by
  unfold parityR parityP
  rw [ParityAlg.paritySq_parityProjection X 0 h0,
    ParityAlg.paritySq_parityProjection X 1 h1]

/-- Main sequence contradiction with all limits already extracted. -/
theorem seq_contradiction_of_limits
    (hM572 : M572)
    (ε : ℕ → ℝ) (Y : ℕ → Points 8) {C K3 η0 : ℝ}
    (hCpos : 0 < C) (hK3 : 0 ≤ K3) (hη0 : 0 < η0)
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hr' : ∀ n, C * Real.sqrt (ε n) ≤ 1 / 10)
    (hunit : ∀ n, UnitPoints (Y n))
    (hcent : ∀ n, Centered (Y n))
    (hsec : ∀ n, cubeSection (Y n))
    (hnear : ∀ n, dist (Y n) cubeRep < C * Real.sqrt (ε n))
    (hmax : ∀ n, MaxLe (Y n) (1 / 3 - ε n))
    (hdistP : ∀ n, dist (Y n) (parityProjection (Y n)) ≤ C * ε n)
    (hDnorm : ∀ n, ‖cubeD (Y n)‖ ≤ C * Real.sqrt (ε n))
    (hAnorm : ∀ n, ‖cubeA (Y n)‖ ≤ C * ε n)
    (hbad : ∀ n, η0 * ε n ≤ dist (Y n) (parityProjection (Y n)))
    (Ainf Dinf : Fin 3 → ℝ) (Winf : Points 8)
    (hAlim : ∀ a : Fin 3,
      Tendsto (fun n => cubeA (Y n) a / ε n) atTop (𝓝 (Ainf a)))
    (hDlim : ∀ a : Fin 3,
      Tendsto (fun n => cubeD (Y n) a / Real.sqrt (ε n)) atTop (𝓝 (Dinf a)))
    (hWlim : ∀ i : Fin 8,
      Tendsto (fun n => (ε n)⁻¹ • (Y n i - parityProjection (Y n) i))
        atTop (𝓝 (Winf i)))
    (hSum6 : ∀ η > 0, ∀ᶠ n in atTop,
      |(∑ a : Fin 3, (cubeA (Y n) a / ε n) ^ 2) - 6| < η)
    (hOff : ∀ᶠ n in atTop, offDiagSq (Y n) ≤ K3 * (ε n) ^ 3) :
    False := by
  classical
  let P : ℕ → Points 8 := fun n => parityProjection (Y n)
  let W : ℕ → Points 8 := fun n => (ε n)⁻¹ • (Y n - P n)
  have hPdef : ∀ n, parityProjection (Y n) = P n := fun n => rfl
  have hWcoord : ∀ n i, W n i = (ε n)⁻¹ • (Y n i - P n i) := by
    intro n i
    simp [W, PiLp.smul_apply]
  have hYdef : ∀ n i, Y n i = P n i + ε n • W n i := by
    intro n i
    have hεn := hε0 n
    rw [hWcoord]
    rw [smul_smul, mul_inv_cancel₀ hεn.ne', one_smul]
    abel
  have hPlim : ∀ i : Fin 8, Tendsto (fun n => P n i) atTop (𝓝 (cubeRep i)) :=
    seq_parityProjection_tendsto_cubeRep Y ε hCpos.le hε hAnorm hDnorm
  -- parityDen nonzero
  have hden0 : ∀ n, parityDen (Y n) 0 ≠ 0 := fun n =>
    ne_of_gt (ParityAlg.parityDen_pos_of_nearCube
      (mul_pos hCpos (Real.sqrt_pos.mpr (hε0 n))) (hr' n) (hnear n) 0)
  have hden1 : ∀ n, parityDen (Y n) 1 ≠ 0 := fun n =>
    ne_of_gt (ParityAlg.parityDen_pos_of_nearCube
      (mul_pos hCpos (Real.sqrt_pos.mpr (hε0 n))) (hr' n) (hnear n) 1)
  -- limits for P
  have hPlimA : ∀ a : Fin 3,
      Tendsto (fun n => cubeA (P n) a / ε n) atTop (𝓝 (Ainf a)) := by
    intro a
    have hEq : (fun n => cubeA (P n) a / ε n) =
        (fun n => cubeA (Y n) a / ε n) := by
      funext n
      rw [show P n = parityProjection (Y n) from rfl,
        ParityAlg.cubeA_parityProjection (Y n) (hden0 n) (hden1 n)]
    rw [hEq]; exact hAlim a
  have hPlimD : ∀ a : Fin 3,
      Tendsto (fun n => cubeD (P n) a / Real.sqrt (ε n)) atTop (𝓝 (Dinf a)) := by
    intro a
    have hEq : (fun n => cubeD (P n) a / Real.sqrt (ε n)) =
        (fun n => cubeD (Y n) a / Real.sqrt (ε n)) := by
      funext n
      rw [show P n = parityProjection (Y n) from rfl,
        ParityAlg.cubeD_parityProjection (Y n) (hden0 n) (hden1 n)]
    rw [hEq]; exact hDlim a
  -- boundedness of R = Rlim Ainf Dinf
  let R : Fin 3 → ℝ := Rlim Ainf Dinf
  have hεsmall : ∀ᶠ n in atTop, ε n ≤ 1 := by
    have h := hε.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h] with n hn
    exact le_of_lt hn
  have hRbound : ∀ᶠ n in atTop, ∀ a : Fin 3,
      |parityR (1 / 3 - ε n) (Y n) a / ε n| ≤ 5 * C ^ 2 + 3 * C + 5 := by
    filter_upwards [hεsmall] with n hn a
    have hAb : |cubeA (Y n) a| ≤ C * ε n := by
      exact le_trans (norm_le_pi_norm (cubeA (Y n)) a) (hAnorm n)
    have hDb : |cubeD (Y n) a| ≤ C * Real.sqrt (ε n) := by
      exact le_trans (norm_le_pi_norm (cubeD (Y n)) a) (hDnorm n)
    have hCε : C * ε n ≤ 1 / 8 := by
      have hεnn : 0 ≤ ε n := (hε0 n).le
      have hs : ε n ≤ Real.sqrt (ε n) := by
        nlinarith [Real.sq_sqrt hεnn, Real.sqrt_nonneg (ε n), hε0 n, hn]
      nlinarith [hr' n, hCpos, hs, hε0 n]
    have hCsqrt : C * Real.sqrt (ε n) ≤ 1 / 8 := by linarith [hr' n]
    have hb := abs_parityR_le (Y n) a hCpos.le (hε0 n) hn hAb hDb hCε hCsqrt
    have hdiv : |parityR (1 / 3 - ε n) (Y n) a / ε n| =
        |parityR (1 / 3 - ε n) (Y n) a| / ε n := by
      rw [abs_div, abs_of_pos (hε0 n)]
    rw [hdiv]
    refine le_trans (div_le_div_of_nonneg_right hb (hε0 n).le) ?_
    have heq : ((5 * C ^ 2 + 3 * C + 5) * ε n) / ε n = 5 * C ^ 2 + 3 * C + 5 := by
      field_simp [(hε0 n).ne']
    rw [heq]
  -- R limits for Y, and for P
  have hRlimY : ∀ a : Fin 3,
      Tendsto (fun n => parityR (1 / 3 - ε n) (Y n) a / ε n) atTop (𝓝 (R a)) :=
    parityR_tendsto Y ε hε0 hε Ainf Dinf hAlim hDlim hRbound
  have hRlimP : ∀ a : Fin 3,
      Tendsto (fun n => parityR (1 / 3 - ε n) (P n) a / ε n) atTop (𝓝 (R a)) := by
    intro a
    have hEq : (fun n => parityR (1 / 3 - ε n) (P n) a / ε n) =
        (fun n => parityR (1 / 3 - ε n) (Y n) a / ε n) := by
      funext n
      rw [show P n = parityProjection (Y n) from rfl,
        seq_parityR_parityProjection (Y n) (1 / 3 - ε n) a (hden0 n) (hden1 n)]
    rw [hEq]; exact hRlimY a
  -- sum identities
  have hAsum : (∑ a : Fin 3, Ainf a) = 0 := by
    have hsum_lim : Tendsto (fun n => ∑ a : Fin 3, cubeA (Y n) a / ε n)
        atTop (𝓝 (∑ a : Fin 3, Ainf a)) := by
      have := tendsto_sum_finset (s := (Finset.univ : Finset (Fin 3)))
        (f := fun a n => cubeA (Y n) a / ε n) (a := fun a => Ainf a)
        (fun a _ => hAlim a)
      simpa using this
    have hsum_zero : Tendsto (fun n => ∑ a : Fin 3, cubeA (Y n) a / ε n)
        atTop (𝓝 0) := by
      apply seq_tendsto_zero_of_eventually
      filter_upwards with n
      have hsum := ParityEdge.sum_cubeA_eq_zero (Y n) (hden0 n) (hden1 n)
      rw [← Finset.sum_div, hsum, zero_div]
    exact tendsto_nhds_unique hsum_lim hsum_zero
  have hDsum : (∑ a : Fin 3, Dinf a) = 0 := by
    have hsum_lim : Tendsto (fun n => ∑ a : Fin 3, cubeD (Y n) a / Real.sqrt (ε n))
        atTop (𝓝 (∑ a : Fin 3, Dinf a)) := by
      have := tendsto_sum_finset (s := (Finset.univ : Finset (Fin 3)))
        (f := fun a n => cubeD (Y n) a / Real.sqrt (ε n)) (a := fun a => Dinf a)
        (fun a _ => hDlim a)
      simpa using this
    have hsum_zero : Tendsto (fun n => ∑ a : Fin 3, cubeD (Y n) a / Real.sqrt (ε n))
        atTop (𝓝 0) := by
      apply seq_tendsto_zero_of_eventually
      filter_upwards with n
      have hsqrtpos : Real.sqrt (ε n) ≠ 0 := (Real.sqrt_pos.mpr (hε0 n)).ne'
      have hsum := ParityEdge.sum_cubeD_eq_zero (Y n) (hden0 n) (hden1 n)
      rw [← Finset.sum_div, hsum, zero_div]
    exact tendsto_nhds_unique hsum_lim hsum_zero
  have hAnorm_eq : (∑ a : Fin 3, (Ainf a) ^ 2) = 6 := by
    have hsum_lim : Tendsto (fun n => ∑ a : Fin 3,
        (cubeA (Y n) a / ε n) ^ 2) atTop (𝓝 (∑ a : Fin 3, (Ainf a) ^ 2)) := by
      have := tendsto_sum_finset (s := (Finset.univ : Finset (Fin 3)))
        (f := fun a n => (cubeA (Y n) a / ε n) ^ 2) (a := fun a => (Ainf a) ^ 2)
        (fun a _ => (hAlim a).pow 2)
      simpa using this
    have hsum6 : Tendsto (fun n => ∑ a : Fin 3,
        (cubeA (Y n) a / ε n) ^ 2) atTop (𝓝 6) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      exact (eventually_atTop).mp (by
        filter_upwards [hSum6 δ hδ] with n hn
        simpa [Real.dist_eq] using hn)
    exact tendsto_nhds_unique hsum_lim hsum6
  have hAmin : ∀ a : Fin 3, -2 ≤ Ainf a :=
    Walsh.cubeA_ge_neg_two Ainf hAsum hAnorm_eq
  -- R nonneg and triangle inequalities
  have hRprop := R_nonneg_tri_of_seq Y ε hCpos.le hε0 hε hunit
    (fun n => lt_of_lt_of_le (hnear n) (by linarith [hr' n]))
    hmax hdistP R hRlimY
  have hRnonneg : ∀ a : Fin 3, 0 ≤ R a := hRprop.1
  have hRtri : R 0 ≤ R 1 + R 2 ∧ R 1 ≤ R 0 + R 2 ∧ R 2 ≤ R 0 + R 1 := hRprop.2
  have hPfix : ∀ n, parityProjection (P n) = P n := by
    intro n
    exact ParityAlg.parityProjection_idempotent (Y n) (hden0 n) (hden1 n)
  -- hsum for HeronStep
  have hsumdef : ∀ a : Fin 3, HeronStep.sigmaR R a = 0 → Tendsto
      (fun n => (∑ i : Fin 4,
        ((1 / 3 - ε n) - ⟪Y n (RowDiff.cubeEdgeL i),
          Y n (RowDiff.cubeEdgeR a i)⟫)) / ε n) atTop (𝓝 0) := by
    intro a hσ
    have hK : 0 ≤ 8 * C ^ 2 := by positivity
    have hS : ∀ n, parityOffsetSq (Y n) ≤ 8 * C ^ 2 * (ε n) ^ 2 := by
      intro n
      have h := parityOffsetSq_le_dist (Y n)
      have hd := hdistP n
      have hstep : dist (Y n) (parityProjection (Y n)) ^ 2 ≤ (C * ε n) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hd 2
      nlinarith [h, hstep]
    have hbase0 := HeronStep.base_deficit_tendsto_zero P ε hε0 R hPfix hRlimP a hσ 0
    have hbase : Tendsto (fun n => ((1 / 3 - ε n) - edgeVal (P n) a) / ε n)
        atTop (𝓝 0) := by
      refine hbase0.congr (fun n => ?_)
      congr 1
      have hi := inner_parityProjection_edge_eq_t0 (P n) a 0
      rw [hPfix n] at hi
      simpa [edgeVal_eq_parityT0] using hi
    exact deficit_sum_tendsto_zero P Y ε a hε0 hε hK hCpos hr'
      (fun n => rfl) hbase hS hunit hnear
  -- apply HeronStep
  have hrows := HeronStep.two_cubeRow_zero_of_limits P Y W Winf ε hε0 hε hYdef hPlim
    hWlim hmax hPfix Ainf R Dinf hPlimA hRlimP hPlimD hAsum hAnorm_eq hAmin
    hRnonneg hDsum hRtri hsumdef
  -- frame derivative vanishes
  have hframe : ∀ a b : Fin 3, a ≠ b →
      (∑ i : Fin 8, (cubeRep i a * Winf i b + Winf i a * cubeRep i b)) = 0 :=
    fun a b hab =>
      frameComp_eq_zero_of_offDiagSq P Y W Winf ε hε0 hε hK3 hPdef hPlim hWlim
        hYdef hOff hab
  -- limiting velocity is a cube velocity
  have hvel : cubeVel Winf :=
    Wlim_cubeVel Y P W Winf ε hε0 hε hCpos hr' hPdef hYdef hPlim hWlim
      hunit hnear hcent hsec
  -- orthogonality to fixed velocities
  have horth : ∀ w : Points 8, cubeFixedV w →
      (∑ i : Fin 8, ⟪Winf i, w i⟫) = 0 := by
    intro w hw
    exact inner_Wlim_cubeFixed_eq_zero Y Winf w ε hε0 hε hCpos hr' hunit hnear
      hdistP hWlim hw
  have hWzero : Winf = 0 :=
    Wlim_eq_zero hM572 Winf hvel hrows hframe horth
  -- contradiction with the failure of the estimate
  have hWi : ∀ i : Fin 8, Tendsto (fun n => W n i) atTop (𝓝 0) := by
    intro i
    have h := hWlim i
    rw [hWzero] at h
    simpa [W, PiLp.smul_apply] using h
  have hWtend : Tendsto W atTop (𝓝 (0 : Points 8)) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa using hWi i
  have hnorm_tend : Tendsto (fun n => ‖W n‖) atTop (𝓝 0) := by
    simpa using hWtend.norm
  have hev : ∀ᶠ n in atTop, ‖W n‖ < η0 :=
    hnorm_tend.eventually (Iio_mem_nhds hη0)
  obtain ⟨n, hn⟩ := hev.exists
  have hdist_eq : dist (Y n) (parityProjection (Y n)) = ε n * ‖W n‖ := by
    have hWn : W n = (ε n)⁻¹ • (Y n - P n) := rfl
    rw [show parityProjection (Y n) = P n from rfl, hWn, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos (hε0 n), dist_eq_norm]
    have hεne : ε n ≠ 0 := (hε0 n).ne'
    field_simp [hεne]
  have hlt : dist (Y n) (parityProjection (Y n)) < η0 * ε n := by
    rw [hdist_eq, mul_comm]
    exact mul_lt_mul_of_pos_right hn (hε0 n)
  have hbadn := hbad n
  linarith

end Sphere.Work.M574
