import SphereTasks.Part8AB
import SphereWork.M815.D2Chart
import SphereWork.M815.Analytic
import SphereWork.M815.ArcSym

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical
open Sphere Sphere.Tasks
open Sphere.Work.M815

namespace Sphere.Work.M815.M3

/-! ## Raw coordinate involutions -/

/-- Flip the `y` coordinate of all three planar projections. -/
def flipRaw : V6 → V6 := fun r =>
  ![r 0, -r 1, r 2, -r 3, r 4, -r 5]

/-- Swap the second and third mirror-pair slots of the raw projection coordinates. -/
def tau : V6 → V6 := fun r =>
  ![r 0, r 1, r 4, r 5, r 2, r 3]

/-- The symmetry involution fixed by the reference point: swap slots 2/3 and flip `y`. -/
def T : V6 → V6 := fun r =>
  ![r 0, -r 1, r 4, -r 5, r 2, -r 3]

lemma tau_apply0 (r : V6) : tau r 0 = r 0 := rfl
lemma tau_apply1 (r : V6) : tau r 1 = r 1 := rfl
lemma tau_apply2 (r : V6) : tau r 2 = r 4 := rfl
lemma tau_apply3 (r : V6) : tau r 3 = r 5 := rfl
lemma tau_apply4 (r : V6) : tau r 4 = r 2 := rfl
lemma tau_apply5 (r : V6) : tau r 5 = r 3 := rfl

lemma flipRaw_apply0 (r : V6) : flipRaw r 0 = r 0 := rfl
lemma flipRaw_apply1 (r : V6) : flipRaw r 1 = -r 1 := rfl
lemma flipRaw_apply2 (r : V6) : flipRaw r 2 = r 2 := rfl
lemma flipRaw_apply3 (r : V6) : flipRaw r 3 = -r 3 := rfl
lemma flipRaw_apply4 (r : V6) : flipRaw r 4 = r 4 := rfl
lemma flipRaw_apply5 (r : V6) : flipRaw r 5 = -r 5 := rfl

lemma T_apply0 (r : V6) : T r 0 = r 0 := rfl
lemma T_apply1 (r : V6) : T r 1 = -r 1 := rfl
lemma T_apply2 (r : V6) : T r 2 = r 4 := rfl
lemma T_apply3 (r : V6) : T r 3 = -r 5 := rfl
lemma T_apply4 (r : V6) : T r 4 = r 2 := rfl
lemma T_apply5 (r : V6) : T r 5 = -r 3 := rfl

lemma tau_invol : Function.Involutive tau := by
  intro r; funext i; fin_cases i <;> simp [tau]

lemma flipRaw_tau (r : V6) : flipRaw (tau r) = tau (flipRaw r) := by
  funext i; fin_cases i <;> simp [flipRaw, tau]

lemma T_eq_tau_flipRaw (r : V6) : T r = tau (flipRaw r) := by
  funext i; fin_cases i <;> simp [T, flipRaw, tau]

lemma T_invol : Function.Involutive T := by
  intro r
  calc T (T r) = tau (flipRaw (T r)) := by rw [T_eq_tau_flipRaw]
    _ = tau (flipRaw (tau (flipRaw r))) := by rw [T_eq_tau_flipRaw]
    _ = tau (tau (flipRaw (flipRaw r))) := by rw [flipRaw_tau]
    _ = flipRaw (flipRaw r) := by rw [tau_invol]
    _ = r := by funext i; fin_cases i <;> simp [flipRaw]

/-- `rawP` is fixed by `T`. -/
lemma T_rawP : T rawP = rawP := by
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [T_apply0]
  · rw [T_apply1, rawP_1]; ring
  · rw [T_apply2, rawP_2, rawP_4]
  · rw [T_apply3, rawP_3, rawP_5]; ring
  · rw [T_apply4, rawP_2, rawP_4]
  · rw [T_apply5, rawP_3, rawP_5]; ring

/-- Permutation of the seven labels swapping the second and third mirror pairs. -/
def pairSwap : Equiv.Perm (Fin 7) := (Equiv.swap 3 5).trans (Equiv.swap 4 6)

lemma pairSwap_0 : pairSwap 0 = 0 := by decide
lemma pairSwap_1 : pairSwap 1 = 1 := by decide
lemma pairSwap_2 : pairSwap 2 = 2 := by decide
lemma pairSwap_3 : pairSwap 3 = 5 := by decide
lemma pairSwap_4 : pairSwap 4 = 6 := by decide
lemma pairSwap_5 : pairSwap 5 = 3 := by decide
lemma pairSwap_6 : pairSwap 6 = 4 := by decide

/-- Reordering the pair slots in `canon` is precomposition with `pairSwap`. -/
lemma canon_tau (r : V6) (i : Fin 7) : canon (tau r) i = canon r (pairSwap i) := by
  fin_cases i <;>
    simp [canon, tau, pairSwap_0, pairSwap_1, pairSwap_2, pairSwap_3, pairSwap_4,
      pairSwap_5, pairSwap_6]

/-- Flipping the raw `y` coordinates is applying `flipY` to `canon`. -/
lemma canon_flipRaw (r : V6) (i : Fin 7) : canon (flipRaw r) i = flipY (canon r i) := by
  fin_cases i <;>
    simp [canon, flipRaw, flipY, pairPoint, pairBack, xyz]

lemma canon_T (r : V6) (i : Fin 7) :
    canon (T r) i = flipY (canon r (pairSwap i)) := by
  rw [T_eq_tau_flipRaw, canon_tau, canon_flipRaw]

/-! ## Centroid and frame error in the canonical slice -/

lemma canon_zero (r : V6) : canon r 0 = xyz 1 0 0 := rfl
lemma canon_one (r : V6) : canon r 1 = pairPoint (r 0) (r 1) := rfl
lemma canon_two (r : V6) : canon r 2 = pairBack (r 0) (r 1) := rfl
lemma canon_three (r : V6) : canon r 3 = pairPoint (r 2) (r 3) := rfl
lemma canon_four (r : V6) : canon r 4 = pairBack (r 2) (r 3) := rfl
lemma canon_five (r : V6) : canon r 5 = pairPoint (r 4) (r 5) := rfl
lemma canon_six (r : V6) : canon r 6 = pairBack (r 4) (r 5) := rfl

lemma canon_sum (r : V6) :
    (∑ i, canon r i) =
      xyz (1 + 2 * (r 0 + r 2 + r 4)) (2 * (r 1 + r 3 + r 5)) 0 := by
  rw [Fin.sum_univ_seven]
  rw [canon_zero, canon_one, canon_two, canon_three, canon_four, canon_five, canon_six]
  apply V811.ext3
  · simp only [V811.xyz_apply0, V811.xyz_apply1, V811.xyz_apply2,
      PiLp.add_apply, PiLp.zero_apply, pairPoint, pairBack]
    ring
  · simp only [V811.xyz_apply0, V811.xyz_apply1, V811.xyz_apply2,
      PiLp.add_apply, PiLp.zero_apply, pairPoint, pairBack]
    ring
  · simp only [V811.xyz_apply0, V811.xyz_apply1, V811.xyz_apply2,
      PiLp.add_apply, PiLp.zero_apply, pairPoint, pairBack]
    ring

/-- Squared `z` coordinate of `pairPoint`/`pairBack`. -/
lemma sq_sqrt_one_sub {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    (Real.sqrt (1 - x ^ 2 - y ^ 2)) ^ 2 = 1 - x ^ 2 - y ^ 2 :=
  Real.sq_sqrt (by linarith)

lemma canon_F00 (r : V6) :
    (∑ i, canon r i 0 * canon r i 0) = 1 + 2 * (r 0 ^ 2 + r 2 ^ 2 + r 4 ^ 2) := by
  rw [Fin.sum_univ_seven]
  rw [canon_zero, canon_one, canon_two, canon_three, canon_four, canon_five, canon_six]
  simp [V811.xyz_apply0, pairPoint, pairBack]
  try ring

lemma canon_F11 (r : V6) :
    (∑ i, canon r i 1 * canon r i 1) = 2 * (r 1 ^ 2 + r 3 ^ 2 + r 5 ^ 2) := by
  rw [Fin.sum_univ_seven]
  rw [canon_zero, canon_one, canon_two, canon_three, canon_four, canon_five, canon_six]
  simp [V811.xyz_apply1, pairPoint, pairBack]
  try ring

lemma canon_F01 (r : V6) :
    (∑ i, canon r i 0 * canon r i 1) = 2 * (r 0 * r 1 + r 2 * r 3 + r 4 * r 5) := by
  rw [Fin.sum_univ_seven]
  rw [canon_zero, canon_one, canon_two, canon_three, canon_four, canon_five, canon_six]
  simp [V811.xyz_apply0, V811.xyz_apply1, pairPoint, pairBack]
  ring

lemma canon_F22 (r : V6) (h0 : r 0 ^ 2 + r 1 ^ 2 ≤ 1)
    (h1 : r 2 ^ 2 + r 3 ^ 2 ≤ 1) (h2 : r 4 ^ 2 + r 5 ^ 2 ≤ 1) :
    (∑ i, canon r i 2 * canon r i 2) =
      6 - 2 * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 + r 5 ^ 2) := by
  rw [Fin.sum_univ_seven]
  rw [canon_zero, canon_one, canon_two, canon_three, canon_four, canon_five, canon_six]
  simp only [V811.xyz_apply2, pairPoint, pairBack]
  have hz0 := sq_sqrt_one_sub h0
  have hz1 := sq_sqrt_one_sub h1
  have hz2 := sq_sqrt_one_sub h2
  have e0 : Real.sqrt (1 - r 0 ^ 2 - r 1 ^ 2) * Real.sqrt (1 - r 0 ^ 2 - r 1 ^ 2)
      = 1 - r 0 ^ 2 - r 1 ^ 2 := by rw [← sq, hz0]
  have e1 : Real.sqrt (1 - r 2 ^ 2 - r 3 ^ 2) * Real.sqrt (1 - r 2 ^ 2 - r 3 ^ 2)
      = 1 - r 2 ^ 2 - r 3 ^ 2 := by rw [← sq, hz1]
  have e2 : Real.sqrt (1 - r 4 ^ 2 - r 5 ^ 2) * Real.sqrt (1 - r 4 ^ 2 - r 5 ^ 2)
      = 1 - r 4 ^ 2 - r 5 ^ 2 := by rw [← sq, hz2]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [e0, e1, e2]
  ring

lemma canon_F02 (r : V6) :
    (∑ i, canon r i 0 * canon r i 2) = 0 := by
  rw [Fin.sum_univ_seven]
  rw [canon_zero, canon_one, canon_two, canon_three, canon_four, canon_five, canon_six]
  simp [V811.xyz_apply0, V811.xyz_apply2, pairPoint, pairBack]
  try ring

lemma canon_F12 (r : V6) :
    (∑ i, canon r i 1 * canon r i 2) = 0 := by
  rw [Fin.sum_univ_seven]
  rw [canon_zero, canon_one, canon_two, canon_three, canon_four, canon_five, canon_six]
  simp [V811.xyz_apply1, V811.xyz_apply2, pairPoint, pairBack]
  try ring

lemma mm_apply0 (r : V6) : mm r 0 = 1 + 2 * (r 0 + r 2 + r 4) := rfl
lemma mm_apply1 (r : V6) : mm r 1 = 2 * (r 1 + r 3 + r 5) := rfl
lemma mm_apply2 (r : V6) :
    mm r 2 = Real.sqrt (3 / 2) * ((2 * (r 0 ^ 2 + r 2 ^ 2 + r 4 ^ 2) - 4 / 3) +
      (2 * (r 1 ^ 2 + r 3 ^ 2 + r 5 ^ 2) - 7 / 3)) := rfl
lemma mm_apply3 (r : V6) :
    mm r 3 = ((2 * (r 0 ^ 2 + r 2 ^ 2 + r 4 ^ 2) - 4 / 3) -
      (2 * (r 1 ^ 2 + r 3 ^ 2 + r 5 ^ 2) - 7 / 3)) / Real.sqrt 2 := rfl
lemma mm_apply4 (r : V6) :
    mm r 4 = Real.sqrt 2 * (2 * (r 0 * r 1 + r 2 * r 3 + r 4 * r 5)) := rfl
lemma mm_apply5 (r : V6) : mm r 5 = r 1 := rfl

lemma canon_centroid_norm (r : V6) :
    ‖∑ i, canon r i‖ ^ 2 = (mm r 0) ^ 2 + (mm r 1) ^ 2 := by
  rw [canon_sum, V811.norm_sq_coord]
  simp only [V811.xyz_apply0, V811.xyz_apply1, V811.xyz_apply2]
  simp [mm]
  try ring

lemma canon_frameError (r : V6) (h0 : r 0 ^ 2 + r 1 ^ 2 ≤ 1)
    (h1 : r 2 ^ 2 + r 3 ^ 2 ≤ 1) (h2 : r 4 ^ 2 + r 5 ^ 2 ≤ 1) :
    frameError (canon r) = (mm r 2) ^ 2 + (mm r 3) ^ 2 + (mm r 4) ^ 2 := by
  unfold frameError
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  have f00 := canon_F00 r
  have f11 := canon_F11 r
  have f01 := canon_F01 r
  have f22 := canon_F22 r h0 h1 h2
  have f02 := canon_F02 r
  have f12 := canon_F12 r
  have hsym01 : (∑ i, canon r i 1 * canon r i 0) = 2 * (r 0 * r 1 + r 2 * r 3 + r 4 * r 5) := by
    rw [← f01]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsym02 : (∑ i, canon r i 2 * canon r i 0) = 0 := by
    rw [← f02]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsym12 : (∑ i, canon r i 2 * canon r i 1) = 0 := by
    rw [← f12]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [f00, f11, f01, hsym01, f22, f02, hsym02, f12, hsym12]
  rw [mm_apply2, mm_apply3, mm_apply4]
  have hsq32 : (Real.sqrt (3 / 2)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, hsq2]; norm_num
  ring_nf
  rw [hsq32, hsq2, hinv2]
  ring

/-- The penalized energy in the canonical raw slice. -/
def penaltyCanon (f : ℝ → ℝ) (a b : ℝ) (r : V6) : ℝ :=
  mirrorPenalty f a b (canon r)

lemma mm_T_0 (r : V6) : mm (T r) 0 = mm r 0 := by simp [mm, T]; try ring
lemma mm_T_1 (r : V6) : mm (T r) 1 = -mm r 1 := by simp [mm, T]; try ring
lemma mm_T_2 (r : V6) : mm (T r) 2 = mm r 2 := by simp [mm, T]; try ring
lemma mm_T_3 (r : V6) : mm (T r) 3 = mm r 3 := by simp [mm, T]; try ring
lemma mm_T_4 (r : V6) : mm (T r) 4 = -mm r 4 := by simp [mm, T]; try ring
lemma mm_T_5 (r : V6) : mm (T r) 5 = -mm r 5 := by simp [mm, T]; try ring

lemma energy_canon_T (F : ℝ → ℝ) (r : V6) :
    Energy (dot F) (canon (T r)) = Energy (dot F) (canon r) := by
  have h : canon (T r) = fun i => flipY (canon r (pairSwap i)) := by
    funext i; exact canon_T r i
  rw [h]
  rw [energy_flipY F (fun i => canon r (pairSwap i))]
  exact energy_perm F (canon r) pairSwap

lemma penaltyCanon_eq (f : ℝ → ℝ) (a b : ℝ) (r : V6)
    (h0 : r 0 ^ 2 + r 1 ^ 2 ≤ 1) (h1 : r 2 ^ 2 + r 3 ^ 2 ≤ 1)
    (h2 : r 4 ^ 2 + r 5 ^ 2 ≤ 1) :
    penaltyCanon f a b r =
      Energy (dot f) (canon r) + a / 2 * ((mm r 0) ^ 2 + (mm r 1) ^ 2) +
        b / 2 * ((mm r 2) ^ 2 + (mm r 3) ^ 2 + (mm r 4) ^ 2) := by
  unfold penaltyCanon mirrorPenalty
  rw [canon_centroid_norm, canon_frameError r h0 h1 h2]

lemma penaltyCanon_T (f : ℝ → ℝ) (a b : ℝ) (r : V6)
    (h0 : r 0 ^ 2 + r 1 ^ 2 ≤ 1) (h1 : r 2 ^ 2 + r 3 ^ 2 ≤ 1)
    (h2 : r 4 ^ 2 + r 5 ^ 2 ≤ 1) :
    penaltyCanon f a b (T r) = penaltyCanon f a b r := by
  have h0' : (T r) 0 ^ 2 + (T r) 1 ^ 2 ≤ 1 := by
    simp only [T_apply0, T_apply1, neg_sq]; exact h0
  have h1' : (T r) 2 ^ 2 + (T r) 3 ^ 2 ≤ 1 := by
    simp only [T_apply2, T_apply3, neg_sq]; exact h2
  have h2' : (T r) 4 ^ 2 + (T r) 5 ^ 2 ≤ 1 := by
    simp only [T_apply4, T_apply5, neg_sq]; exact h1
  rw [penaltyCanon_eq f a b (T r) h0' h1' h2', penaltyCanon_eq f a b r h0 h1 h2]
  rw [energy_canon_T]
  rw [mm_T_0, mm_T_1, mm_T_2, mm_T_3, mm_T_4]
  ring

end Sphere.Work.M815.M3
