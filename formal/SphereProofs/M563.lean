import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part4
import SphereTasks.Part5
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open Filter MeasureTheory
open scoped RealInnerProductSpace BigOperators Topology

namespace M563Work

-- The reference coordinates are adapted from SphereProofs/M405.lean
-- (revision 780a844, CC BY-NC 4.0).
private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private noncomputable def q8coords (r z d : ℝ) : Fin 8 → E :=
  ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz d d (-z), xyz (-d) d (-z), xyz (-d) (-d) (-z), xyz d (-d) (-z)]

private lemma q8coords_centered (r z d : ℝ) : Centered (q8coords r z d) := by
  ext a
  fin_cases a <;>
    simp [q8coords, xyz, Fin.sum_univ_eight]

private lemma q8coords_design2 (r z d : ℝ) (hr : r ^ 2 = 2 / 3)
    (hz : z ^ 2 = 1 / 3) (hd : d ^ 2 = 1 / 3) :
    ∀ a b : Fin 3,
      (∑ i : Fin 8, (q8coords r z d i) a * (q8coords r z d i) b) =
        if a = b then (8 : ℝ) / 3 else 0 := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [q8coords, xyz, Fin.sum_univ_eight]
  all_goals ring_nf
  all_goals simp only [hr, hz, hd]
  all_goals ring

private lemma q8coords_design3 (r z d : ℝ) (hr : r ^ 2 = 2 / 3)
    (_hz : z ^ 2 = 1 / 3) (hd : d ^ 2 = 1 / 3) :
    ∀ a b c : Fin 3,
      (∑ i : Fin 8, (q8coords r z d i) a * (q8coords r z d i) b *
        (q8coords r z d i) c) = 0 := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [q8coords, xyz, Fin.sum_univ_eight]
  all_goals ring_nf
  all_goals simp only [hr, hd]
  all_goals ring

private noncomputable def explicitAntiprism (h : ℝ) : Points 8 :=
  let r := Real.sqrt (1 - h)
  let d := r * (Real.sqrt 2 / 2)
  let z := Real.sqrt h
  ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz d d (-z), xyz (-d) d (-z), xyz (-d) (-d) (-z), xyz d (-d) (-z)]

private lemma antiprism_eq_explicit {h : ℝ} (hh0 : 0 ≤ h) :
    antiprism h = explicitAntiprism h := by
  have hs : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hns : (-Real.sqrt h) ^ 2 = h := by rw [neg_sq, hs]
  have hp2 : Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 := by ring
  have hp3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have h14 : Real.pi / 2 + Real.pi / 4 = Real.pi / 4 + Real.pi / 2 := by ring
  have h24 : (2 : ℝ) * (Real.pi / 2) + Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  have h34 : (3 : ℝ) * (Real.pi / 2) + Real.pi / 4 = (Real.pi / 4 + Real.pi / 2) + Real.pi := by ring
  funext i
  fin_cases i <;>
    simp only [antiprism, explicitAntiprism, polar]
  · norm_num [hs, hp2]
  · norm_num [hs, hp2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · norm_num [hs]
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    simp
  · norm_num [hs]
    rw [hp3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  · norm_num [hns, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · norm_num [hns]
    rw [h14, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h24, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h34, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp

private lemma qEight_eq_coords :
    qEight = q8coords (Real.sqrt (1 - (1 : ℝ) / 3)) (Real.sqrt ((1 : ℝ) / 3))
      (Real.sqrt (1 - (1 : ℝ) / 3) * (Real.sqrt 2 / 2)) := by
  unfold qEight
  rw [antiprism_eq_explicit (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  rfl

private lemma qEight_design3 : Design3 qEight := by
  let r : ℝ := Real.sqrt (1 - (1 : ℝ) / 3)
  let z : ℝ := Real.sqrt ((1 : ℝ) / 3)
  let d : ℝ := r * (Real.sqrt 2 / 2)
  have hr : r ^ 2 = 2 / 3 := by
    dsimp [r]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hz : z ^ 2 = 1 / 3 := by
    dsimp [z]
    exact Real.sq_sqrt (by norm_num)
  have hd : d ^ 2 = 1 / 3 := by
    dsimp [d]
    rw [mul_pow, hr, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hEq : qEight = q8coords r z d := by
    dsimp [r, z, d]
    exact qEight_eq_coords
  rw [hEq]
  exact ⟨⟨q8coords_centered r z d, q8coords_design2 r z d hr hz hd⟩,
    q8coords_design3 r z d hr hz hd⟩

private lemma antiprism_unit {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (i : Fin 8) :
    ‖antiprism h i‖ = 1 := by
  rw [antiprism_eq_explicit hh0]
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : ‖explicitAntiprism h i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
    fin_cases i <;>
      simp [explicitAntiprism, xyz] <;>
      nlinarith [hh, hr, hs2]
  nlinarith [norm_nonneg (explicitAntiprism h i)]

private lemma qUnit : UnitPoints qEight := antiprism_unit (by norm_num) (by norm_num)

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

private lemma row_moments {X : Points 8} (hd : Design3 X) (u : E) (hu : ‖u‖ = 1) :
    (∑ i, ⟪X i, u⟫^2) = 8/3 ∧ (∑ i, ⟪X i, u⟫^3) = 0 := by
  have hex (i : Fin 8) : ⟪X i,u⟫ = ∑ p : Fin 3, u p * X i p := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  have h2 (i : Fin 8) : ⟪X i,u⟫^2 =
      ∑ p : Fin 3, ∑ q : Fin 3, u p * u q * (X i p * X i q) := by
    rw [hex, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h3 (i : Fin 8) : ⟪X i,u⟫^3 =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, u p * u q * u r * (X i p * X i q * X i r) := by
    rw [pow_succ _ 2, h2, hex, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  constructor
  · simp_rw [h2]
    rw [Finset.sum_comm]
    have hsq : (∑ p, u p * u p) = 1 := by
      have he := real_inner_self_eq_norm_sq u
      rw [hu, one_pow, PiLp.inner_apply] at he
      simpa only [RCLike.inner_apply, conj_trivial] using he
    calc
      _ = (∑ p, u p * u p) * (8/3) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hd.1.2]
        simp
      _ = 8/3 := by rw [hsq, one_mul]
  · simp_rw [h3]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.mul_sum, hd.2 p q r, mul_zero]

-- A repeated point would contribute 4 to a nonnegative sum totalling only 8/3.
private lemma design_config {X : Points 8} (hu : UnitPoints X) (hd : Design3 X) :
    Configuration X := by
  refine ⟨?_, hu⟩
  intro i j hij
  by_contra hne
  let f := fun k : Fin 8 => ⟪X k, X i⟫^2 + ⟪X k, X i⟫^3
  have hf (k) : 0 ≤ f k := by
    have hh := (abs_le.mp (abs_real_inner_le_norm (X k) (X i))).1
    rw [hu k, hu i, one_mul] at hh
    dsimp [f]
    nlinarith [mul_nonneg (sq_nonneg ⟪X k,X i⟫) (show 0 ≤ 1 + ⟪X k,X i⟫ by linarith)]
  have hle : (∑ k ∈ ({i,j} : Finset _), f k) ≤ ∑ k, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hf k
  obtain ⟨h2,h3⟩ := row_moments hd (X i) (hu i)
  rw [Finset.sum_pair hne] at hle
  dsimp [f] at hle
  rw [Finset.sum_add_distrib, h2, h3, ← hij, real_inner_self_eq_norm_sq, hu i] at hle
  norm_num at hle

-- Range calculation adapted from SphereProofs/M333.lean; pair splitting
-- from M121.lean and the height identity from M422.lean (780a844, CC BY-NC 4.0).
private lemma pair_range (θ : ℝ) :
    Set.range (squarePair (1 / 3) θ) =
      {p | ∃ j : Fin 4, ∃ h : ℝ, Sign h ∧
        let a := j.val * (Real.pi/2) + (if h = 1 then 0 else θ)
        p = xyz (Real.sqrt (2/3) * Real.cos a) (Real.sqrt (2/3) * Real.sin a)
                (h / Real.sqrt 3)} := by
  ext p
  have hsq_val : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hsq23 : Real.sqrt (1 - Real.sqrt (1 / 3) ^ 2) = Real.sqrt (2 / 3) := by
    rw [hsq_val]
    norm_num
  have hsqn23 : Real.sqrt (1 - (-Real.sqrt (1 / 3)) ^ 2) = Real.sqrt (2 / 3) := by
    rw [neg_sq, hsq_val]
    norm_num
  have hinv3 : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < 4
    · refine ⟨⟨i.val, hi⟩, 1, Or.inl rfl, ?_⟩
      simp only [squarePair, hi, ↓reduceIte, polar]
      rw [hsq23, hinv3, add_zero]
    · have hge : 4 ≤ i.val := Nat.le_of_not_lt hi
      have hjlt : i.val - 4 < 4 := by omega
      refine ⟨⟨i.val - 4, hjlt⟩, -1, Or.inr rfl, ?_⟩
      have hcast : ((i.val - 4 : ℕ) : ℝ) = (i.val : ℝ) - 4 := Nat.cast_sub hge
      have ha :
          ((i.val : ℝ) - 4) * (Real.pi / 2) + θ =
            ((⟨i.val - 4, hjlt⟩ : Fin 4).val : ℝ) * (Real.pi / 2) +
              if (-1 : ℝ) = 1 then 0 else θ := by
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [hne, hcast]
      have hneg : -(1 / Real.sqrt 3) = (-1 : ℝ) / Real.sqrt 3 := by ring
      simp only [squarePair, hi, ↓reduceIte, polar]
      rw [hsqn23, hinv3, ha, hneg]
  · rintro ⟨j, s, hs, hp⟩
    rcases hs with rfl | rfl
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      have hlt : (⟨j.val, by omega⟩ : Fin 8).val < 4 := j.isLt
      rw [hp]
      simp only [squarePair, hlt, ↓reduceIte, polar]
      rw [hsq23, hinv3, add_zero]
    · refine ⟨⟨j.val + 4, by omega⟩, ?_⟩
      have hnlt : ¬(⟨j.val + 4, by omega⟩ : Fin 8).val < 4 := by dsimp; omega
      have ha :
          (((⟨j.val + 4, by omega⟩ : Fin 8).val : ℝ) - 4) * (Real.pi / 2) + θ =
            (j.val : ℝ) * (Real.pi / 2) + if (-1 : ℝ) = 1 then 0 else θ := by
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        dsimp
        push_cast
        simp [hne]
      have hneg : -(1 / Real.sqrt 3) = (-1 : ℝ) / Real.sqrt 3 := by ring
      rw [hp]
      simp only [squarePair, hnlt, ↓reduceIte, polar]
      rw [hsqn23, hinv3, ha, hneg]

private lemma sum_all_pairs_eq {n : ℕ} (g : Fin n → Fin n → ℝ) (hsym : ∀ i j, g i j = g j i) :
    ∑ i : Fin n, ∑ j : Fin n, g i j =
      (∑ i : Fin n, g i i) + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j := by
  have hrow (i : Fin n) :
      ∑ j : Fin n, g i j =
        g i i + (∑ j ∈ Finset.univ.filter (fun j => i < j), g i j) +
        (∑ j ∈ Finset.univ.filter (fun j => j < i), g i j) := by
    simp only [Finset.sum_filter]
    rw [add_assoc, ← Finset.sum_add_distrib]
    have hdiag : g i i = ∑ j : Fin n, if j = i then g i j else 0 := by simp
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt.ne, hlt.not_gt, hlt]
    · simp
    · simp [hgt.ne', hgt, hgt.not_gt]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hswap :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i), g i j =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [hsym i j]
  rw [hswap]
  ring

private theorem antiprism_eq (h : ℝ) : antiprism h = squarePair h (Real.pi/4) := by
  funext i
  fin_cases i <;> simp [antiprism, squarePair] <;> congr 2 <;> ring

private lemma congruent_moment {X Y : Points 8} (h : shape X = shape Y) (k : ℕ) :
    moment X k = moment Y k := by
  obtain ⟨Q, σ, he⟩ := (shape_eq_iff X Y).mp h
  have hs (Z : Points 8) :
      (∑ i, ∑ j, ⟪Z i,Z j⟫^k) = (∑ i, ⟪Z i,Z i⟫^k) + 2 * moment Z k :=
    sum_all_pairs_eq _ (fun i j => by rw [real_inner_comm])
  have ha : (∑ i, ∑ j, ⟪X i,X j⟫^k) = ∑ i, ∑ j, ⟪Y i,Y j⟫^k := by
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    refine Fintype.sum_equiv σ _ _ fun j => ?_
    rw [he i, he j, Q.inner_map_map]
  have hb : (∑ i, ⟪X i,X i⟫^k) = ∑ i, ⟪Y i,Y i⟫^k := by
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    rw [he i, Q.inner_map_map]
  rw [hs, hs, hb] at ha
  linarith

private lemma square_shape {X : Points 8} (hc : Configuration X) (hs : Squares X) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / 4 ∧ shape X = shape (squarePair (1/3) θ) := by
  obtain ⟨Q, θ, hlo, hhi, he⟩ := hs
  rw [← pair_range θ] at he
  have hx (i : Fin 8) : ∃ j, squarePair (1/3) θ j = Q (X i) :=
    by
      change Q (X i) ∈ Set.range (squarePair (1/3) θ)
      rw [← he]
      exact ⟨i,rfl⟩
  choose σ hσ using hx
  have hi : Function.Injective σ := by
    intro i j hij
    apply hc.1
    apply Q.injective
    rw [← hσ, ← hσ, hij]
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi)
  refine ⟨θ, hlo, hhi, (shape_eq_iff _ _).mpr ⟨Q.symm, e, ?_⟩⟩
  intro i
  change X i = Q.symm (squarePair (1/3) θ (σ i))
  rw [hσ, Q.symm_apply_apply]

private lemma angle_unique (hM333 : M333) (hM422 : M422) {X : Points 8}
    (hu : UnitPoints X) (hd : Design3 X) (h4 : moment X 4 ≤ moment qEight 4) :
    shape X = shape qEight := by
  have hc := design_config hu hd
  obtain ⟨θ, hlo, hhi, he⟩ := square_shape hc ((hM333 X hc).mp hd)
  have ha := (hM422 (1/3) θ (by norm_num) (by norm_num)).1
  rw [← congruent_moment he] at ha
  have ht : θ = Real.pi/4 := by
    apply le_antisymm hhi
    by_contra! hlt
    have hp := Real.cos_pos_of_mem_Ioo (x := 2*θ) ⟨by linarith [Real.pi_pos], by linarith⟩
    have hh : 0 < 4*(1-(1:ℝ)/3)^4*Real.cos (2*θ)^2 := by positivity
    unfold qEight at h4
    linarith
  rw [he, ht, qEight, antiprism_eq]

private noncomputable def diff (X : Points 8) (j : ℕ) :=
  moment X j - moment qEight j

private lemma lower_moments (hM121 : M121) (hM122 : M122) {X : Points 8}
    (hu : UnitPoints X) :
    0 ≤ diff X 1 ∧ 0 ≤ diff X 2 ∧ 0 ≤ diff X 3 ∧
      (diff X 1 + diff X 2 + diff X 3 ≤ 0 → Design3 X) := by
  have h1 := (hM122 _ _ hu).1
  have h1q := (hM122 _ _ qUnit).1
  rw [qEight_design3.1.1, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h1q
  have h2q := (hM122 _ _ qUnit).2
  have hframe : frameError qEight = 0 := by
    unfold frameError
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp [qEight_design3.1.2]
  rw [hframe] at h2q
  norm_num only [Nat.cast_ofNat] at h2q
  have h3 := hM121 _ 3 _ hu
  have h3q := hM121 _ 3 _ qUnit
  have ht : tensorSq qEight 3 = 0 := by
    unfold tensorSq
    apply Finset.sum_eq_zero
    intro a _
    simp only [Fin.prod_univ_three, qEight_design3.2, zero_pow (by decide : 2 ≠ 0)]
  rw [ht] at h3q
  obtain ⟨h2, h2'⟩ := second_lower hM122 hu
  have hp1 : 0 ≤ diff X 1 := by unfold diff; linarith [sq_nonneg ‖∑ i, X i‖]
  have hp2 : 0 ≤ diff X 2 := by unfold diff; linarith
  have hp3 : 0 ≤ diff X 3 := by unfold diff; linarith [tensor_nonneg X 3]
  refine ⟨hp1, hp2, hp3, ?_⟩
  intro hl
  unfold diff at hp1 hp2 hp3 hl
  refine ⟨⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), h2' (by linarith)⟩, ?_⟩
  intro a b c
  have he : tensorSq X 3 = 0 := by linarith
  unfold tensorSq at he
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he
    ![a,b,c] (Finset.mem_univ _)
  simpa [Fin.prod_univ_three] using sq_eq_zero_iff.mp ha

private noncomputable def loss (X : Points 8) :=
  diff X 1 + diff X 2 + diff X 3 + max 0 (diff X 4)

private lemma gap (hM121 : M121) (hM122 : M122) (hM333 : M333) (hM422 : M422)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : Points 8, UnitPoints X → loss X < δ →
      dist (shape X) (shape qEight) < r := by
  have hc := unitsCompact.inter_right
    (isClosed_le (continuous_const (y := r))
      (shapeContinuous.dist (continuous_const (y := shape qEight))))
  have hc' (j : ℕ) : Continuous (fun X => diff X j) :=
    (momentContinuous j).sub continuous_const
  have hcont : Continuous loss :=
    (((hc' 1).add (hc' 2)).add (hc' 3)).add (continuous_const.max (hc' 4))
  have hp : ∀ X ∈ {X : Points 8 | UnitPoints X} ∩
      {X | r ≤ dist (shape X) (shape qEight)}, 0 < loss X := by
    rintro X ⟨hu,hd⟩
    by_contra! h
    obtain ⟨h1,h2,h3,he⟩ := lower_moments hM121 hM122 hu
    unfold loss at h
    have hm : diff X 4 ≤ 0 := by linarith [le_max_right (0:ℝ) (diff X 4)]
    have hd3 := he (by linarith [le_max_left (0:ℝ) (diff X 4)])
    have hs := angle_unique hM333 hM422 hu hd3 (sub_nonpos.mp hm)
    change r ≤ dist (shape X) (shape qEight) at hd
    rw [hs, dist_self] at hd
    exact hr.not_ge hd
  obtain ⟨δ, hδ, hb⟩ := hc.exists_forall_le' hcont.continuousOn hp
  refine ⟨δ, hδ, ?_⟩
  intro X hu hl
  by_contra! h
  exact hl.not_ge (hb X ⟨hu,h⟩)

private lemma weighted_estimate (hM561 : M561)
    {μ : Measure ℝ} {ε C : ℝ} {X : Points 8} (he : 0 < ε) (hle : ε ≤ 1)
    (hμ : smallMeasure μ ε) (hm : Minimum (dot (Laplace μ)) X)
    (hc : Configuration qEight) (ht : ∀ Y : Points 8, UnitPoints Y →
      ‖iteratedFDeriv ℝ 0 (softRemainder μ) Y‖ ≤ C * ε)
    (h1 : 0 ≤ diff X 1) (h2 : 0 ≤ diff X 2) (h3 : 0 ≤ diff X 3) :
    diff X 1 + diff X 2 + diff X 3 + ε*diff X 4 ≤ 2*C*ε^2 := by
  let a := atomMoment μ
  have hp (j : ℕ) : 0 < a j := (hM561.1 μ ε he hμ j).1
  have hb (j : ℕ) : a (j+1) ≤ ε*a j := by
    apply (hM561.1 μ ε he hμ j).2.trans
    exact div_le_self (mul_nonneg he.le (hp j).le) (by simp)
  have hd (j : ℕ) : a (j+1) ≤ a j := (hb j).trans (mul_le_of_le_one_left (hp j).le hle)
  have h4 := hp 4
  have hlo : -(C*ε) ≤ softRemainder μ X := by
    have h := ht X hm.1.2
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  have hhi : softRemainder μ qEight ≤ C*ε := by
    have h := ht qEight hc.2
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact (abs_le.mp h).2
  have hs : a 1 * diff X 1 + a 2 * diff X 2 + a 3 * diff X 3 +
      a 4 * diff X 4 ≤ 2*C*ε*a 4 := by
    have h0 : moment X 0 = moment qEight 0 := by simp [moment, Energy, dot]
    have hL := (le_div_iff₀ h4).mp hlo
    have hH := (div_le_iff₀ h4).mp hhi
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0]
      at hL hH
    dsimp only [a, diff] at hL hH ⊢
    linarith only [hL, hH, hm.2 qEight hc]
  have u1 : a 4 ≤ ε*a 1 := (hb 3).trans (mul_le_mul_of_nonneg_left
    ((hd 2).trans (hd 1)) he.le)
  have u2 : a 4 ≤ ε*a 2 := (hb 3).trans (mul_le_mul_of_nonneg_left (hd 2) he.le)
  have u3 : a 4 ≤ ε*a 3 := hb 3
  apply le_of_mul_le_mul_left _ h4
  linarith only [mul_le_mul_of_nonneg_left hs he.le,
    mul_le_mul_of_nonneg_right u1 h1, mul_le_mul_of_nonneg_right u2 h2,
    mul_le_mul_of_nonneg_right u3 h3]

private lemma loss_bound {X : Points 8} {ε C : ℝ} (he : 0 < ε) (hle : ε ≤ 1)
    (hC : 0 < C) (h1 : 0 ≤ diff X 1) (h2 : 0 ≤ diff X 2) (h3 : 0 ≤ diff X 3)
    (hs : diff X 1 + diff X 2 + diff X 3 + ε*diff X 4 ≤ 2*C*ε^2) :
    loss X ≤ (4*C + moment qEight 4)*ε := by
  have h4 : max 0 (diff X 4) ≤ 2*C*ε := by
    refine max_le (by positivity) (le_of_mul_le_mul_left ?_ he)
    linarith
  have h0 : 0 ≤ moment X 4 := by
    unfold moment Energy dot
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      by change 0 ≤ ⟪X i,X j⟫^(2*2); rw [pow_mul]; exact sq_nonneg _
  have hb : -moment qEight 4 ≤ diff X 4 := by unfold diff; linarith
  unfold loss
  linarith [mul_le_mul_of_nonneg_left hb he.le,
    mul_le_mul_of_nonneg_left hle (show 0 ≤ 2*C*ε by positivity)]

end M563Work
open M563Work

theorem verifiedM563 (hM121 : M121) (hM122 : M122) (hM333 : M333) (hM422 : M422) (hM561 : M561) : M563 := by
  intro r hr
  obtain ⟨δ,hδ,hgap⟩ := gap hM121 hM122 hM333 hM422 hr
  obtain ⟨C,hC,ht⟩ := hM561.2 0
  have hc := design_config qUnit qEight_design3
  have te : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have tb := te.const_mul (4*C + moment qEight 4)
  rw [mul_zero] at tb
  filter_upwards [self_mem_nhdsWithin, te.eventually_lt_const zero_lt_one,
    tb.eventually_lt_const hδ] with ε he hle ht'
  intro μ hμ X hm
  obtain ⟨h1,h2,h3,_⟩ := lower_moments hM121 hM122 hm.1.2
  have hs := weighted_estimate hM561 he hle.le hμ hm hc (ht μ ε he hle.le hμ) h1 h2 h3
  exact hgap X hm.1.2 ((loss_bound he hle.le hC h1 h2 h3 hs).trans_lt ht')

end Sphere.Proofs
