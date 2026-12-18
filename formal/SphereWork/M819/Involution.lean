import SphereWork.M819.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M819Work
open Sphere Sphere.Tasks

/-! ## The vertical half-turn and the label swap -/

/-- Coordinate form of the half-turn about the vertical axis. -/
def HZ : E →ₗ[ℝ] E where
  toFun x := xyz (-x 0) (-x 1) (x 2)
  map_add' x y := by
    ext i; fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by
    ext i; fin_cases i <;> simp [xyz] <;> ring

@[simp] lemma HZ_apply (x : E) : HZ x = xyz (-x 0) (-x 1) (x 2) := rfl

lemma HZ_eq_halfTurn (x : E) : HZ x = halfTurn (xyz 0 0 1) x := by
  ext i
  fin_cases i <;> simp [HZ, halfTurn, xyz, inner_eq_sum_fin3]
  ring

lemma HZ_involutive (x : E) : HZ (HZ x) = x := by
  ext i; fin_cases i <;> simp [HZ, xyz]

lemma HZ_inner (x y : E) : ⟪HZ x, HZ y⟫ = ⟪x, y⟫ := by
  rw [inner_eq_sum_fin3, inner_eq_sum_fin3]
  simp [HZ, xyz]

lemma HZ_adj (x y : E) : ⟪x, HZ y⟫ = ⟪HZ x, y⟫ := by
  calc
    ⟪x, HZ y⟫ = ⟪HZ (HZ x), HZ y⟫ := by rw [HZ_involutive]
    _ = ⟪HZ x, y⟫ := HZ_inner _ _

lemma HZ_norm (x : E) : ‖HZ x‖ = ‖x‖ := by
  have h := HZ_inner x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (HZ x), norm_nonneg x]

lemma swapHalf_involutive (i : Fin 8) : swapHalf (swapHalf i) = i := by
  fin_cases i <;> rfl

def swapHalfEquiv : Equiv.Perm (Fin 8) where
  toFun := swapHalf
  invFun := swapHalf
  left_inv := swapHalf_involutive
  right_inv := swapHalf_involutive

/-- Action of the pair (vertical half-turn, label swap) on velocity fields. -/
def Tvel : Points 8 →ₗ[ℝ] Points 8 where
  toFun v := fun i => HZ (v (swapHalf i))
  map_add' v w := by
    funext i
    ext k
    fin_cases k <;> simp [HZ, xyz] <;> ring
  map_smul' a v := by
    funext i
    ext k
    fin_cases k <;> simp [HZ, xyz] <;> ring

@[simp] lemma Tvel_apply (v : Points 8) (i : Fin 8) :
    Tvel v i = HZ (v (swapHalf i)) := rfl

lemma Tvel_involutive (v : Points 8) : Tvel (Tvel v) = v := by
  funext i
  simp only [Tvel_apply, swapHalf_involutive, HZ_involutive]

lemma HZ_antiprism {h : ℝ} (hh0 : 0 ≤ h) (i : Fin 8) :
    HZ (antiprism h i) = antiprism h (swapHalf i) := by
  rw [antiprism_eq_explicit hh0]
  fin_cases i <;> simp [HZ, explicitAntiprism, swapHalf, xyz]

/-- The normal slice subspace at `X` as a submodule of `Points 8`. -/
def normalSliceSubmodule (X : Points 8) : Submodule ℝ (Points 8) where
  carrier := {v | normalSlice X v}
  zero_mem' := by
    refine ⟨fun i => by simp, fun w _ => by simp⟩
  add_mem' := by
    rintro v u ⟨tv, mv⟩ ⟨tu, mu⟩
    refine ⟨fun i => ?_, fun w hw => ?_⟩
    · change ⟪X i, v i + u i⟫ = 0
      rw [inner_add_right, tv i, tu i, add_zero]
    · calc
        ∑ x, ⟪v x + u x, w x⟫
            = ∑ x, (⟪v x, w x⟫ + ⟪u x, w x⟫) := by
                refine Finset.sum_congr rfl ?_
                intro x _
                rw [inner_add_left]
        _ = (∑ x, ⟪v x, w x⟫) + (∑ x, ⟪u x, w x⟫) := by
                rw [Finset.sum_add_distrib]
        _ = 0 := by rw [mv w hw, mu w hw, add_zero]
  smul_mem' := by
    rintro a v ⟨tv, mv⟩
    refine ⟨fun i => ?_, fun w hw => ?_⟩
    · change ⟪X i, a • v i⟫ = 0
      rw [real_inner_smul_right, tv i, mul_zero]
    · calc
        ∑ x, ⟪a • v x, w x⟫
            = ∑ x, a * ⟪v x, w x⟫ := by
                refine Finset.sum_congr rfl ?_
                intro x _
                rw [real_inner_smul_left]
        _ = a * (∑ x, ⟪v x, w x⟫) := by rw [Finset.mul_sum]
        _ = 0 := by rw [mv w hw, mul_zero]

lemma Tvel_mem_normalSlice {q : ℝ} (hq0 : 0 ≤ q) {v : Points 8}
    (hv : normalSlice (antiprism q) v) :
    normalSlice (antiprism q) (Tvel v) := by
  refine ⟨?_, ?_⟩
  · intro i
    change ⟪antiprism q i, HZ (v (swapHalf i))⟫ = 0
    rw [HZ_adj]
    rw [HZ_antiprism hq0 i]
    exact hv.1 (swapHalf i)
  · intro w hw
    obtain ⟨A, hA, hwA⟩ := hw
    let A' : E →ₗ[ℝ] E := HZ.comp (A.comp HZ)
    have hA' : ∀ x y : E, ⟪A' x, y⟫ + ⟪x, A' y⟫ = 0 := by
      intro x y
      change ⟪HZ (A (HZ x)), y⟫ + ⟪x, HZ (A (HZ y))⟫ = 0
      rw [(HZ_adj (A (HZ x)) y).symm, HZ_adj x (A (HZ y))]
      exact hA (HZ x) (HZ y)
    have hrot' : Rotational (antiprism q) (fun j => HZ (w (swapHalf j))) := by
      refine ⟨A', hA', fun j => ?_⟩
      change HZ (w (swapHalf j)) = HZ (A (HZ (antiprism q j)))
      rw [hwA (swapHalf j), ← HZ_antiprism hq0 j]
    have hs := hv.2 (fun j => HZ (w (swapHalf j))) hrot'
    calc
      ∑ i, ⟪Tvel v i, w i⟫
          = ∑ i, ⟪v (swapHalf i), HZ (w i)⟫ := by
              refine Finset.sum_congr rfl ?_
              intro i _
              simp only [Tvel_apply]
              exact (HZ_adj (v (swapHalf i)) (w i)).symm
      _ = ∑ i, ⟪v i, HZ (w (swapHalf i))⟫ := by
              exact Equiv.sum_comp swapHalfEquiv
                (fun j => ⟪v j, HZ (w (swapHalf j))⟫)
      _ = 0 := hs

/-! ## Coordinate action and its eigenspaces -/

/-- Eigenspace of `Tcoord` with eigenvalue `+1`. -/
def WpSub (T : Vec 13 →ₗ[ℝ] Vec 13) : Submodule ℝ (Vec 13) :=
  LinearMap.ker (T - LinearMap.id)

/-- Eigenspace of `Tcoord` with eigenvalue `-1`. -/
def WmSub (T : Vec 13 →ₗ[ℝ] Vec 13) : Submodule ℝ (Vec 13) :=
  LinearMap.ker (T + LinearMap.id)

lemma mem_WpSub {T : Vec 13 →ₗ[ℝ] Vec 13} {p : Vec 13} :
    p ∈ WpSub T ↔ T p = p := by
  simp [WpSub, sub_eq_zero]

lemma mem_WmSub {T : Vec 13 →ₗ[ℝ] Vec 13} {p : Vec 13} :
    p ∈ WmSub T ↔ T p = -p := by
  simp [WmSub, eq_neg_iff_add_eq_zero]

/-- Even projection `(p + T p)/2`. -/
def PpLin (T : Vec 13 →ₗ[ℝ] Vec 13) : Vec 13 →ₗ[ℝ] Vec 13 where
  toFun p := (1 / 2 : ℝ) • (p + T p)
  map_add' p q := by
    ext i
    simp [map_add]
    ring
  map_smul' a p := by
    ext i
    simp [map_smul]
    ring

/-- Odd projection `(p - T p)/2`. -/
def PmLin (T : Vec 13 →ₗ[ℝ] Vec 13) : Vec 13 →ₗ[ℝ] Vec 13 where
  toFun p := (1 / 2 : ℝ) • (p - T p)
  map_add' p q := by
    ext i
    simp [map_add]
    ring
  map_smul' a p := by
    ext i
    simp [map_smul]
    ring

@[simp] lemma PpLin_apply (T : Vec 13 →ₗ[ℝ] Vec 13) (p : Vec 13) :
    PpLin T p = (1 / 2 : ℝ) • (p + T p) := rfl

@[simp] lemma PmLin_apply (T : Vec 13 →ₗ[ℝ] Vec 13) (p : Vec 13) :
    PmLin T p = (1 / 2 : ℝ) • (p - T p) := rfl

lemma Pp_mem (T : Vec 13 →ₗ[ℝ] Vec 13) (hT : ∀ p, T (T p) = p) (p : Vec 13) :
    PpLin T p ∈ WpSub T := by
  rw [mem_WpSub]
  simp only [PpLin_apply, map_smul, map_add, hT]
  ext i
  simp
  ring

lemma Pm_mem (T : Vec 13 →ₗ[ℝ] Vec 13) (hT : ∀ p, T (T p) = p) (p : Vec 13) :
    PmLin T p ∈ WmSub T := by
  rw [mem_WmSub]
  simp only [PmLin_apply, map_smul, map_sub, hT]
  ext i
  simp
  ring

lemma Pp_add_Pm (T : Vec 13 →ₗ[ℝ] Vec 13) (p : Vec 13) :
    PpLin T p + PmLin T p = p := by
  ext i
  simp [PpLin_apply, PmLin_apply]
  ring

lemma T_Pp (T : Vec 13 →ₗ[ℝ] Vec 13) (hT : ∀ p, T (T p) = p) (p : Vec 13) :
    T (PpLin T p) = PpLin T p :=
  (mem_WpSub.mp (Pp_mem T hT p))

lemma T_Pm (T : Vec 13 →ₗ[ℝ] Vec 13) (hT : ∀ p, T (T p) = p) (p : Vec 13) :
    T (PmLin T p) = -PmLin T p :=
  (mem_WmSub.mp (Pm_mem T hT p))

/-- Transport `Tvel` to the domain of the slice parametrization `L`. -/
lemma exists_coord_involution {q : ℝ} (hq0 : 0 ≤ q)
    (L : Vec 13 →ₗ[ℝ] Points 8) (hLinj : Function.Injective L)
    (hLrange : Set.range L = {v | normalSlice (antiprism q) v}) :
    ∃ T : Vec 13 →ₗ[ℝ] Vec 13,
      (∀ p, L (T p) = Tvel (L p)) ∧ (∀ p, T (T p) = p) := by
  classical
  obtain ⟨Linv, hLinv⟩ :=
    LinearMap.exists_leftInverse_of_injective L (LinearMap.ker_eq_bot.mpr hLinj)
  let T : Vec 13 →ₗ[ℝ] Vec 13 := Linv.comp (Tvel.comp L)
  have hLinvL (p : Vec 13) : Linv (L p) = p := by
    have h := DFunLike.congr_fun hLinv p
    simpa [LinearMap.comp_apply] using h
  have hrange (p : Vec 13) : normalSlice (antiprism q) (L p) := by
    have hp : L p ∈ Set.range L := ⟨p, rfl⟩
    rwa [hLrange] at hp
  have hLT (p : Vec 13) : L (T p) = Tvel (L p) := by
    have hmem : Tvel (L p) ∈ Set.range L := by
      rw [hLrange]
      exact Tvel_mem_normalSlice hq0 (hrange p)
    obtain ⟨r, hr⟩ := hmem
    have hTp : T p = r := by
      change Linv (Tvel (L p)) = r
      rw [← hr, hLinvL r]
    rw [hTp, hr]
  refine ⟨T, hLT, ?_⟩
  intro p
  have hTT : L (T (T p)) = L p := by
    rw [hLT (T p), hLT p, Tvel_involutive]
  exact hLinj hTT

end Sphere.Proofs.M819Work
