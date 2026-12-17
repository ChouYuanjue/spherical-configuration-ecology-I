import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part5
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace BigOperators Topology

namespace M569Work

private lemma configOfCap {X : Points 8} {M : ℝ} (hu : UnitPoints X)
    (hmax : MaxLe X M) (hM : M < 1) : Configuration X := by
  have sep (i j : Fin 8) (lt : i < j) (eq : X i = X j) : False := by
    have h := (hmax i j lt).trans_lt hM
    rw [eq, real_inner_self_eq_norm_sq, hu j, one_pow] at h
    exact lt_irrefl _ h
  refine ⟨fun i j he => ?_, hu⟩
  exact le_antisymm (le_of_not_gt fun h => sep j i h he.symm)
    (le_of_not_gt fun h => sep i j h he)

private lemma energyContinuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun X : Points 8 => Energy (dot f) X) := by
  unfold Energy dot
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    hf.comp ((continuous_apply i).inner (continuous_apply j))

private lemma momentContinuous (k : ℕ) : Continuous (fun X : Points 8 => moment X k) :=
  energyContinuous (continuous_id.pow k)

private lemma shapeContinuous : Continuous (fun X : Points 8 => shape X) := by
  apply LipschitzWith.continuous (K := 1)
  apply lipschitzWith_iff_dist_le_mul.2
  intro X Y
  rw [NNReal.coe_one, one_mul]
  apply (shape_dist_le_iff X Y dist_nonneg).2
  refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, fun i => ?_⟩
  exact (dist_eq_norm _ _).symm.trans_le
    ((dist_pi_le_iff dist_nonneg).mp le_rfl i)

private lemma unitsCompact : IsCompact {X : Points 8 | UnitPoints X} := by
  apply (isCompact_closedBall (0 : Points 8) 1).of_isClosed_subset
  · unfold UnitPoints
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply i).norm continuous_const
  · intro X hX
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hX i).le

private lemma second_lower (hM122 : M122) {X : Points 8} (hu : UnitPoints X) :
    20/3 ≤ moment X 2 ∧ (moment X 2 ≤ 20/3 →
      ∀ a b : Fin 3, (∑ i, X i a * X i b) = if a = b then (8:ℝ)/3 else 0) := by
  have h := (hM122 _ X hu).2
  norm_num only [Nat.cast_ofNat] at h
  have hp : 0 ≤ frameError X :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith, ?_⟩
  intro ht a b
  have hf : frameError X = 0 := by linarith
  unfold frameError at hf
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp hf a (Finset.mem_univ _)
  have he' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he b
    (Finset.mem_univ _)
  simpa using sub_eq_zero.mp (sq_eq_zero_iff.mp he')

private lemma tensor_nonneg (X : Points 8) (j : ℕ) : 0 ≤ tensorSq X j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma compact_cap {q : ℝ} (hq : q < 1) :
    IsCompact {X : Points 8 | centerCap q X} := by
  have he : {X : Points 8 | centerCap q X} =
      {X | UnitPoints X} ∩ ({X | Centered X} ∩ {X | MaxLe X q}) := by
    ext X
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨configOfCap h.1 h.2.2 hq, h.2⟩⟩
  rw [he]
  apply unitsCompact.inter_right
  apply IsClosed.inter
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  · unfold MaxLe
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).inner (continuous_apply j)) continuous_const

-- A positive gap holds on the compact set of tuples separated from every square pair.
private lemma second_gap (hM122 : M122) (hM347 : M347) {η : ℝ} (hη : 0 < η) :
    ∃ z : ℝ, 20/3 < z ∧ ∀ X : Points 8, centerCap (1/3) X → moment X 2 < z →
      ∃ Y : Points 8, Configuration Y ∧ Squares Y ∧ dist (shape X) (shape Y) < η := by
  let bad := {X : Points 8 | ∀ Y : Points 8, Configuration Y → Squares Y →
    η ≤ dist (shape X) (shape Y)}
  have hclosed : IsClosed bad := by
    unfold bad
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (shapeContinuous.dist continuous_const)
  have hc := (compact_cap (show (1:ℝ)/3 < 1 by norm_num)).inter_right hclosed
  have hpos : ∀ X ∈ {X | centerCap (1/3) X} ∩ bad, 20/3 < moment X 2 := by
    rintro X ⟨⟨hconf, hcent, hmax⟩, hbad⟩
    by_contra! hm
    have hd : Design2 X := ⟨hcent, (second_lower hM122 hconf.2).2 hm⟩
    obtain ⟨⟨i, j, hij, hle⟩, he⟩ := hM347 _ hconf hd
    have hsq := he.mp ⟨hmax, i, j, hij, (hmax i j hij).antisymm hle⟩
    exact (lt_irrefl η) ((hbad X hconf hsq).trans_lt (by simpa using hη))
  obtain ⟨z, hz, hmin⟩ := hc.exists_forall_le' (momentContinuous 2).continuousOn hpos
  refine ⟨z, hz, ?_⟩
  intro X hc' hm
  by_contra! hbad
  exact hm.not_ge (hmin X ⟨hc', hbad⟩)

private lemma cap_min {q : ℝ} (hq : q < 1) (s : ℝ)
    {Y : Points 8} (hY : centerCap q Y) : ∃ X, centerCapMin s q X := by
  have h : Continuous (thresholdPot s) := by
    change Continuous (fun t => thresholdPot s t)
    by_cases hs : s = 0
    · simp only [thresholdPot, hs, ite_true]
      exact continuous_id.pow 2
    · simp only [thresholdPot, hs, ite_false]
      exact continuous_const.mul (((continuous_const.mul continuous_id).rexp.sub
        continuous_const).sub (continuous_const.mul continuous_id))
  obtain ⟨X, hx, hm⟩ := (compact_cap hq).exists_isMinOn ⟨Y, hY⟩
    (energyContinuous h).continuousOn
  exact ⟨X, hx, fun _ hZ => hm hZ⟩

-- The explicit sign parametrization is adapted from SphereProofs/M351.lean
-- (revision 780a844, CC BY-NC 4.0).
private def stdSign1Z : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

private def stdSignM1Z : Fin 4 → Fin 3 → ℝ
  | 0 => ![-1, 1, 1]
  | 1 => ![1, -1, 1]
  | 2 => ![1, 1, -1]
  | 3 => ![-1, -1, -1]

private lemma stdSign1Z_sign (k : Fin 4) (j : Fin 3) : Sign (stdSign1Z k j) := by
  fin_cases k <;> fin_cases j <;> simp [stdSign1Z, Sign]

private lemma stdSignM1Z_sign (k : Fin 4) (j : Fin 3) : Sign (stdSignM1Z k j) := by
  fin_cases k <;> fin_cases j <;> simp [stdSignM1Z, Sign]

private lemma stdSign1Z_prod (k : Fin 4) : (∏ j : Fin 3, stdSign1Z k j) = 1 := by
  fin_cases k <;> simp [stdSign1Z, Fin.prod_univ_three]

private lemma stdSignM1Z_prod (k : Fin 4) : (∏ j : Fin 3, stdSignM1Z k j) = -1 := by
  fin_cases k <;> simp [stdSignM1Z, Fin.prod_univ_three]

private lemma signedGroup_eq_rangeZ (a b : Fin 3 → ℝ) :
    signedGroup a 1 ∪ signedGroup b (-1) =
      Set.range (fun i : Fin 8 =>
        if h : i.1 < 4 then
          (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1Z ⟨i.1, h⟩ j * Real.sqrt (a j))
        else
          (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSignM1Z ⟨i.1 - 4, by omega⟩ j * Real.sqrt (b j))) := by
  ext p
  constructor
  · rintro (⟨ε, hε, hprod, hp⟩ | ⟨ε, hε, hprod, hp⟩)
    · have h0 := hε 0; have h1 := hε 1; have h2 := hε 2
      simp only [Sign] at h0 h1 h2
      rw [Fin.prod_univ_three] at hprod
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [stdSign1Z, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [stdSign1Z, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [stdSign1Z, hp, h0, h1, h2]
      · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [stdSign1Z, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
    · have h0 := hε 0; have h1 := hε 1; have h2 := hε 2
      simp only [Sign] at h0 h1 h2
      rw [Fin.prod_univ_three] at hprod
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨6, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1Z, hp, h0, h1, h2]
      · refine ⟨5, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1Z, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨4, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1Z, hp, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
      · refine ⟨7, ?_⟩; ext j; fin_cases j <;> simp [stdSignM1Z, hp, h0, h1, h2]
  · rintro ⟨i, rfl⟩
    by_cases h : i.1 < 4
    · left; refine ⟨stdSign1Z ⟨i.1, h⟩, stdSign1Z_sign _, stdSign1Z_prod _, ?_⟩
      intro j; dsimp; simp only [h, ↓reduceDIte]
    · right; refine ⟨stdSignM1Z ⟨i.1 - 4, by omega⟩, stdSignM1Z_sign _, stdSignM1Z_prod _, ?_⟩
      intro j; dsimp; simp only [h, ↓reduceDIte]

private noncomputable def stdPtsZ (u v : Fin 3 → ℝ) : Fin 8 → E := fun i =>
  if h : i.1 < 4 then
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSign1Z ⟨i.1, h⟩ j * Real.sqrt (u j))
  else
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => stdSignM1Z ⟨i.1 - 4, by omega⟩ j * Real.sqrt (v j))

private noncomputable def side (a : ℝ) : Fin 3 → ℝ := ![(1-a^2)/2,(1-a^2)/2,a^2]
private noncomputable def trial (a b : ℝ) := stdPtsZ (side a) (side b)

private lemma trialZ (a b q : ℝ) (hab : b ≤ a) (hb : 0 < b)
    (hp : a*b = q) (hs : a^2+b^2 = 1-3*q^2) : AsZ (trial a b) q := by
  refine ⟨LinearIsometryEquiv.refl ℝ E, a, b, hab, hb, hp, hs, ?_⟩
  exact (signedGroup_eq_rangeZ (side a) (side b)).symm

private noncomputable def triples (X : Points 8) (i j k : Fin 3) :=
  ∑ l, X l i * X l j * X l k

-- Only the six permutations of the three different coordinates survive.
set_option maxHeartbeats 6000000 in
private lemma trial_cubic (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hap : a^2 ≤ 1) (hbp : b^2 ≤ 1)
    (i j k : Fin 3) :
    triples (trial a b) i j k =
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then 2*(a*(1-a^2)-b*(1-b^2)) else 0 := by
  have hA := Real.sq_sqrt (show 0 ≤ 1-a^2 by linarith)
  have hB := Real.sq_sqrt (show 0 ≤ 1-b^2 by linarith)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [triples, trial, stdPtsZ, side, stdSign1Z, stdSignM1Z,
      Fin.sum_univ_eight, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le] <;> ring_nf
  all_goals simp only [hA, hB, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  all_goals ring

private lemma trial_tensor {a b q ε : ℝ} (hab : b ≤ a) (hb : 0 < b)
    (hp : a*b = q) (hs : a^2+b^2 = 1-3*q^2)
    (he : 0 < ε) (hq : q = 1/3-ε) :
    tensorSq (trial a b) 3 ≤ 432*ε^3 := by
  have ha := hb.trans_le hab
  have hq0 : 0 < q := hp ▸ mul_pos ha hb
  have h1 : (a-b)^2 ≤ 4*ε := by nlinarith [sq_nonneg ε]
  have h2 : (3*q)^2 ≤ 1 := by nlinarith
  have h3 : (2*(a*(1-a^2)-b*(1-b^2)))^2 ≤ 16*ε^3 := by
    have hi : 2*(a*(1-a^2)-b*(1-b^2)) = -2*(a-b)*(3*q)*ε := by
      linear_combination -2*(a-b)*hs - 2*(a-b)*hp + 6*q*(a-b)*hq
    rw [hi, mul_pow, mul_pow, mul_pow]
    calc
      _ ≤ (-2 : ℝ)^2 * (4*ε) * 1 * ε^2 := by gcongr
      _ = 16*ε^3 := by ring
  calc
    _ ≤ ∑ _j : Fin 3 → Fin 3, 16*ε^3 := by
      apply Finset.sum_le_sum
      intro j _
      simp only [Fin.prod_univ_three]
      change (triples (trial a b) (j 0) (j 1) (j 2))^2 ≤ _
      rw [trial_cubic a b ha hb (by nlinarith [sq_nonneg b]) (by nlinarith [sq_nonneg a])]
      split
      · exact h3
      · rw [zero_pow (by decide : 2 ≠ 0)]
        positivity
    _ = 432*ε^3 := by norm_num [Fintype.card_fun]; ring

private lemma threshold_expansion {s : ℝ} (hs : s ≠ 0) (X : Points 8) :
    s^2 * (Energy (dot (thresholdPot s)) X - moment X 2 - s/3 * moment X 3) =
      2 * expTailEnergy 3 s X := by
  have hid : s^2 * Energy (dot (thresholdPot s)) X =
      2*(Energy (dot (expPot s)) X - moment X 0 - s * moment X 1) := by
    unfold moment Energy dot
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [thresholdPot, hs, ite_false, expPot, pow_zero, pow_one]
    field_simp
  unfold expTailEnergy
  norm_num [Finset.sum_range_succ, Nat.factorial]
  linear_combination hid

private lemma threshold_bound (C : ℝ)
    (ht : ∀ s : ℝ, |s| ≤ 1 → ∀ X : Points 8, UnitPoints X →
      ‖iteratedFDeriv ℝ 0 (expTailEnergy (n := 8) 3 s) X‖ ≤ C * |s|^(3+1))
    {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) {X : Points 8} (hX : UnitPoints X) :
    |Energy (dot (thresholdPot s)) X - moment X 2 - s/3 * moment X 3| ≤ 2*C*s^2 := by
  by_cases h : s = 0
  · subst s
    have hfun : thresholdPot 0 = fun t => t^2 := by funext t; simp [thresholdPot]
    simp [hfun, moment]
  · have hb := ht s ((abs_of_nonneg hs).trans_le hu) X hX
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hs] at hb
    change |expTailEnergy 3 s X| ≤ C * s^4 at hb
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero h)
    rw [← abs_of_nonneg (sq_nonneg s), ← abs_mul, threshold_expansion h,
      abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_of_nonneg (sq_nonneg s)]
    linarith

private lemma moment_estimate (hM121 : M121) (hM122 : M122) (hM351 : M351)
    (C : ℝ)
    (ht : ∀ s : ℝ, |s| ≤ 1 → ∀ X : Points 8, UnitPoints X →
      ‖iteratedFDeriv ℝ 0 (expTailEnergy (n := 8) 3 s) X‖ ≤ C * |s|^(3+1))
    {s ε : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (he : 0 < ε) (hq : jointQ ≤ 1/3-ε) :
    (∃ X, centerCapMin s (1/3-ε) X) ∧
      ∀ X : Points 8, centerCapMin s (1/3-ε) X →
        moment X 2 ≤ 20/3 + boundZ (1/3-ε) + 72*s*ε^3 + 4*C*s^2 := by
  obtain ⟨⟨_, _, a, b, hab, hb, hp, hs2, _⟩, hz⟩ := hM351.1 _ hq (by linarith)
  let Y := trial a b
  obtain ⟨⟨hc, hm, hmax, _⟩, _, hf⟩ := hz Y (trialZ a b _ hab hb hp hs2)
  have hY : centerCap (1/3-ε) Y := ⟨hc, hm, hmax⟩
  refine ⟨cap_min (by linarith) s hY, ?_⟩
  intro X hx
  have hX := hx.1.1.2
  have hmY := (hM122 _ Y hc.2).2
  have h3X := hM121 _ 3 X hX
  have h3Y := hM121 _ 3 Y hc.2
  norm_num only [Nat.cast_ofNat] at hmY h3X h3Y
  have h3 : moment Y 3 - moment X 3 ≤ 216*ε^3 := by
    have htt : tensorSq Y 3 ≤ 432*ε^3 := trial_tensor hab hb hp hs2 he rfl
    linarith [tensor_nonneg X 3]
  have lo := (abs_le.mp (threshold_bound C ht hs hu hX)).1
  have hi := (abs_le.mp (threshold_bound C ht hs hu hc.2)).2
  linarith [hx.2 Y hY, mul_le_mul_of_nonneg_left h3 hs]

end M569Work
open M569Work

theorem verifiedM569 (hM121 : M121) (hM122 : M122) (hM124 : M124) (hM347 : M347) (hM351 : M351) : M569 := by
  intro s hs η hη
  obtain ⟨C, _, ht⟩ := hM124 8 3 0
  obtain ⟨z, hz, hnear⟩ := second_gap hM122 hM347 hη
  have te : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have tsq : Tendsto (fun ε => s ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hs.2.mul (te.pow 3)
    norm_num only [zero_mul] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt (show 0 < ε from hε)))
  have ts : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tsq.sqrt
    rw [Real.sqrt_zero] at h
    exact h.congr' (hs.1.mono fun ε hε => Real.sqrt_sq hε)
  have terr : Tendsto (fun ε => 72*s ε + 4*C*((s ε)^2/ε^3))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (ts.const_mul (72:ℝ)).add (hs.2.const_mul (4*C))
  have tgap : Tendsto (fun ε : ℝ => 20/3 + boundZ (1/3-ε) + η*ε^3)
      (𝓝[>] (0 : ℝ)) (𝓝 (20/3)) := by
    have h : Continuous (fun ε : ℝ => 20/3 + boundZ (1/3-ε) + η*ε^3) := by
      unfold boundZ
      fun_prop
    have g := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    norm_num [boundZ] at g ⊢
    exact g
  have hj : jointQ < 1/3 := by
    unfold jointQ
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)]
  filter_upwards [self_mem_nhdsWithin, hs.1, ts.eventually_lt_const zero_lt_one,
    te.eventually_lt_const (sub_pos.mpr hj), terr.eventually_lt_const hη,
    tgap.eventually_lt_const hz] with ε hε hs0 hs1 hq he hg
  change 0 < ε at hε
  obtain ⟨hex, hb⟩ := moment_estimate hM121 hM122 hM351 C ht hs0 hs1.le hε (by linarith)
  refine ⟨hex, ?_⟩
  intro X hX
  have herr := mul_lt_mul_of_pos_right he (pow_pos hε 3)
  rw [add_mul, mul_assoc (4*C), div_mul_cancel₀ _ (pow_pos hε 3).ne'] at herr
  have hm : moment X 2 ≤ 20/3 + boundZ (1/3-ε) + η*ε^3 := by
    linarith [hb X hX]
  exact ⟨hm, hnear X ⟨hX.1.1, hX.1.2.1, fun i j hij =>
    (hX.1.2.2 i j hij).trans (by linarith)⟩ (hm.trans_lt hg)⟩

end Sphere.Proofs
