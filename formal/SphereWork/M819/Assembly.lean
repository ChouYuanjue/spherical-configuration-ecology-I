import SphereWork.M819.UniformHessian
import SphereWork.M819.Reference
import SphereWork.M819.NoFourFixed
import SphereWork.M819.GroupAction
import SphereWork.M819.M130Local

noncomputable section
open Filter Metric Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M819Work
open Sphere Sphere.Tasks

set_option maxHeartbeats 2000000

lemma secondVar_zero {n : ℕ} (f : ℝ → ℝ) (X : Points n) :
    secondVar f X (0 : Points n) = 0 := by
  unfold secondVar edgeD
  simp

/-- M818 gives positivity of the second variation on the anti-invariant
subspace `WmSub T`. -/
lemma M818_secondVar_pos
    (hM818 : M818) {f : ℝ → ℝ} {q : ℝ} {k : ℕ}
    (hFin : FiniteSpectrum f k) (hFam : FamilyMin f q)
    {L : Vec 13 →ₗ[ℝ] Points 8} (hLinj : Function.Injective L)
    (hLrange : Set.range L = {v | normalSlice (antiprism q) v})
    {T : Vec 13 →ₗ[ℝ] Vec 13}
    (hLT : ∀ p, L (T p) = Tvel (L p)) (hT : ∀ p, T (T p) = p)
    (w : WmSub T) (hw : w ≠ 0) :
    0 < secondVar f (antiprism q) (L (w : Vec 13)) := by
  have hmem : normalSlice (antiprism q) (L (w : Vec 13)) := by
    have hp : L (w : Vec 13) ∈ Set.range L := ⟨w, rfl⟩
    rwa [hLrange] at hp
  have htan : Tangent (antiprism q) (L (w : Vec 13)) := hmem.1
  have htw : T (w : Vec 13) = -(w : Vec 13) := (mem_WmSub).mp w.2
  have hvel : Tvel (L (w : Vec 13)) = -(L (w : Vec 13)) := by
    have h := hLT (w : Vec 13)
    rw [htw, map_neg] at h
    exact h.symm
  have hodd : OddVelocity (L (w : Vec 13)) := by
    intro i
    have hcoord : (L (w : Vec 13)) (swapHalf i) = - HZ ((L (w : Vec 13)) i) := by
      have h := congrArg (fun v : Points 8 => HZ (v i)) hvel
      rw [Tvel_apply] at h
      rw [HZ_involutive] at h
      simpa [map_neg] using h
    rw [← HZ_eq_halfTurn]
    exact hcoord
  have hnonrot : ¬ Rotational (antiprism q) (L (w : Vec 13)) := by
    intro hrot
    have hzero := hmem.2 (L (w : Vec 13)) hrot
    have hsum : ∑ i : Fin 8, ‖(L (w : Vec 13)) i‖ ^ 2 = 0 := by
      simpa [real_inner_self_eq_norm_sq] using hzero
    have hall : ∀ i : Fin 8, ‖(L (w : Vec 13)) i‖ ^ 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum i
        (Finset.mem_univ i)
    have hzeroL : L (w : Vec 13) = 0 := by
      funext i
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall i))
    have hwzero : (w : Vec 13) = 0 := hLinj (by simpa using hzeroL)
    exact hw (Subtype.ext hwzero)
  exact hM818 f q ⟨k, hFin⟩ hFam (L (w : Vec 13)) htan hodd hnonrot

/-- Uniform positive lower bound for the second variation on the anti-invariant
subspace. -/
lemma exists_c_secondVar_lower
    (hM818 : M818) {f : ℝ → ℝ} {q : ℝ} {k : ℕ}
    (hFin : FiniteSpectrum f k) (hFam : FamilyMin f q)
    {L : Vec 13 →ₗ[ℝ] Points 8} (hLinj : Function.Injective L)
    (hLrange : Set.range L = {v | normalSlice (antiprism q) v})
    {T : Vec 13 →ₗ[ℝ] Vec 13}
    (hLT : ∀ p, L (T p) = Tvel (L p)) (hT : ∀ p, T (T p) = p)
    (hne : ∃ w : WmSub T, w ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : WmSub T,
      c * ‖(w : Vec 13)‖ ^ 2 ≤ secondVar f (antiprism q) (L (w : Vec 13)) := by
  let Q : WmSub T → ℝ := fun w => secondVar f (antiprism q) (L (w : Vec 13))
  have hQcont : Continuous Q :=
    (continuous_secondVar_comp f (antiprism q) L).comp continuous_subtype_val
  have hsphere_nonempty : (Metric.sphere (0 : WmSub T) (1 : ℝ)).Nonempty := by
    obtain ⟨w, hw⟩ := hne
    have hwn : ‖(w : Vec 13)‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hw (Subtype.ext h))
    refine ⟨(‖(w : Vec 13)‖⁻¹ : ℝ) • w, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖(‖(w : Vec 13)‖⁻¹ : ℝ) • (w : Vec 13)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    field_simp [hwn]
  have hcompact : IsCompact (Metric.sphere (0 : WmSub T) (1 : ℝ)) := isCompact_sphere _ _
  obtain ⟨w0, hw0K, hmin⟩ := hcompact.exists_isMinOn hsphere_nonempty hQcont.continuousOn
  have hw0_ne : w0 ≠ 0 := by
    intro h
    subst h
    have hn : ‖((0 : WmSub T) : Vec 13)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hw0K
    simp at hn
  have hcpos : 0 < Q w0 :=
    M818_secondVar_pos hM818 hFin hFam hLinj hLrange hLT hT w0 hw0_ne
  refine ⟨Q w0, hcpos, fun w => ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    simp [Q, secondVar_zero]
  · let r : ℝ := ‖(w : Vec 13)‖
    have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (norm_ne_zero_iff.mpr (by
      intro h
      apply hw0
      apply Subtype.ext
      simpa using h)))
    let u : WmSub T := (r⁻¹ : ℝ) • w
    have hu_norm : ‖(u : Vec 13)‖ = 1 := by
      have hwval : (u : Vec 13) = (r⁻¹ : ℝ) • (w : Vec 13) := rfl
      rw [hwval, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      change r⁻¹ * ‖(w : Vec 13)‖ = 1
      rw [show ‖(w : Vec 13)‖ = r from rfl]
      exact inv_mul_cancel₀ hrpos.ne'
    have huK : u ∈ Metric.sphere (0 : WmSub T) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hu_norm
    have hle : Q w0 ≤ Q u := hmin huK
    have hQeq : Q w = r ^ 2 * Q u := by
      have hwval : (w : Vec 13) = r • (u : Vec 13) := by
        change (w : Vec 13) = r • ((r⁻¹ : ℝ) • (w : Vec 13))
        rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
      have hLw : L (w : Vec 13) = r • L (u : Vec 13) := by
        rw [hwval, map_smul]
      show secondVar f (antiprism q) (L (w : Vec 13)) =
        r ^ 2 * secondVar f (antiprism q) (L (u : Vec 13))
      rw [hLw, secondVar_smul]
    change Q w0 * ‖(w : Vec 13)‖ ^ 2 ≤ Q w
    rw [hQeq]
    have hprod : r ^ 2 * Q w0 ≤ r ^ 2 * Q u := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    have hrw : ‖(w : Vec 13)‖ ^ 2 = r ^ 2 := rfl
    rw [hrw]
    nlinarith [hprod]

/-- From a fixed point of the transported involution, obtain the half-turn
symmetry of the corresponding slice configuration. -/
lemma halfTurn_symmetry_of_T_fixed {q : ℝ} (hq0 : 0 ≤ q)
    {L : Vec 13 →ₗ[ℝ] Points 8} {T : Vec 13 →ₗ[ℝ] Vec 13}
    (hLT : ∀ p, L (T p) = Tvel (L p))
    {Q : O} {a : Vec 13} (hTa : T a = a) {X : Points 8}
    (hX : ∀ i, X i = Q (sliceMap q L a i)) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ i, halfTurn u (X i) = X (swapHalf i) := by
  let Y : Points 8 := sliceMap q L a
  have hYsym : ∀ i : Fin 8, Y (swapHalf i) = HZ (Y i) := by
    intro i
    have hcoord : Y i = HZ (Y (swapHalf i)) := by
      have h := sliceMap_Tcoord q hq0 L T hLT a i
      simpa [Y, hTa] using h
    have h2 : HZ (Y i) = Y (swapHalf i) := by
      rw [hcoord, HZ_involutive]
    exact h2.symm
  let u : E := Q (xyz 0 0 1)
  have he_norm : ‖xyz (0 : ℝ) 0 1‖ = 1 := by
    have hsq : ‖xyz (0 : ℝ) 0 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_xyz]
      norm_num
    nlinarith [norm_nonneg (xyz (0 : ℝ) 0 1)]
  have hunorm : ‖u‖ = 1 := by
    simp only [u, Q.norm_map, he_norm]
  refine ⟨u, hunorm, fun i => ?_⟩
  have hQhalf : ∀ (e y : E), halfTurn (Q e) (Q y) = Q (halfTurn e y) := by
    intro e y
    unfold halfTurn
    simp [Q.inner_map_map, map_smul, map_sub]
  have h1 : X i = Q (Y i) := hX i
  have h2 : X (swapHalf i) = Q (Y (swapHalf i)) := hX (swapHalf i)
  calc halfTurn u (X i)
      = halfTurn (Q (xyz 0 0 1)) (Q (Y i)) := by dsimp [u]; rw [h1]
    _ = Q (halfTurn (xyz 0 0 1) (Y i)) := hQhalf _ _
    _ = Q (HZ (Y i)) := by rw [← HZ_eq_halfTurn]
    _ = Q (Y (swapHalf i)) := by rw [← hYsym i]
    _ = X (swapHalf i) := h2.symm

lemma fixed_of_PmLin_zero {T : Vec 13 →ₗ[ℝ] Vec 13} (hT : ∀ p, T (T p) = p)
    {a : Vec 13} (ha : PmLin T a = 0) : T a = a := by
  have hp : PpLin T a = a := by
    have h := Pp_add_Pm T a
    simpa [ha] using h
  rw [← hp]
  exact T_Pp T hT a


end Sphere.Proofs.M819Work
