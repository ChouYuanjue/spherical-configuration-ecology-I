import SphereWork.M580.ConstraintMap
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs.M580Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

abbrev Profiles := (SignGroup → Profile) × (SignGroup → Profile)

/-- Logarithmic coordinates for the two sign groups, with their signs restored. -/
def physicalVel (u v : Profile) (w : Profiles) : Points 8 := fun j =>
  Sum.elim (fun h => physicalPoint (fun i => u i*w.1 h i) h)
    (fun h => -(physicalPoint (fun i => v i*w.2 h i) h))
    ((finSumFinEquiv : Sum SignGroup SignGroup ≃ Fin 8).symm j)

def relativeVel (u v : Profile) (w : Points 8) : Profiles :=
  (fun h i => coordSign h i * w (topIndex h) i / u i,
    fun h i => -(coordSign h i * w (botIndex h) i) / v i)

@[simp] theorem physicalVel_top (u v : Profile) (w : Profiles) (h : SignGroup) (i : Fin 3) :
    physicalVel u v w (topIndex h) i = coordSign h i*(u i*w.1 h i) := by
  simp [physicalVel,topIndex]

@[simp] theorem physicalVel_bot (u v : Profile) (w : Profiles) (h : SignGroup) (i : Fin 3) :
    physicalVel u v w (botIndex h) i = -(coordSign h i*(v i*w.2 h i)) := by
  simp [physicalVel,botIndex]

theorem times_sign_twice (h : SignGroup) (i : Fin 3) (a : ℝ) :
    coordSign h i*(coordSign h i*a) = a := by
  calc
    _ = coordSign h i^2*a := by ring
    _ = a := by rw [coordSign_sq,one_mul]

theorem relative_physical {u v : Profile} (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (w : Profiles) : relativeVel u v (physicalVel u v w) = w := by
  apply Prod.ext <;> funext h i
  · simp only [relativeVel,physicalVel_top,times_sign_twice]
    field_simp [hu i] <;> ring
  · simp only [relativeVel,physicalVel_bot,mul_neg,neg_neg,times_sign_twice]
    field_simp [hv i] <;> ring

theorem physical_relative {u v : Profile} (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (w : Points 8) : physicalVel u v (relativeVel u v w) = w := by
  funext j
  apply PiLp.ext
  intro i
  rcases index_dichotomy j with ⟨h,rfl⟩|⟨h,rfl⟩
  · rw [physicalVel_top]
    change coordSign h i*(u i*(coordSign h i*w (topIndex h) i/u i)) = _
    have e : u i*(coordSign h i*w (topIndex h) i/u i) =
        coordSign h i*w (topIndex h) i := by field_simp [hu i] <;> ring
    rw [e,times_sign_twice]
  · rw [physicalVel_bot]
    change -(coordSign h i*(v i*(-(coordSign h i*w (botIndex h) i)/v i))) = _
    have e : v i*(-(coordSign h i*w (botIndex h) i)/v i) =
        -(coordSign h i*w (botIndex h) i) := by field_simp [hv i] <;> ring
    rw [e,mul_neg,neg_neg,times_sign_twice]

def physicalVelEquiv {u v : Profile} (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    Profiles ≃ₗ[ℝ] Points 8 where
  toFun := physicalVel u v
  invFun := relativeVel u v
  left_inv := relative_physical hu hv
  right_inv := physical_relative hu hv
  map_add' a b := by
    funext j
    apply PiLp.ext
    intro i
    rcases index_dichotomy j with ⟨h,rfl⟩|⟨h,rfl⟩ <;>
      simp [physicalVel_top,physicalVel_bot] <;> ring
  map_smul' r a := by
    funext j
    apply PiLp.ext
    intro i
    rcases index_dichotomy j with ⟨h,rfl⟩|⟨h,rfl⟩ <;>
      simp [physicalVel_top,physicalVel_bot] <;> ring

theorem radial_top (u v : Profile) (w : Profiles) (h : SignGroup) :
    ⟪canonicalPoints u v (topIndex h),physicalVel u v w (topIndex h)⟫ =
      ∑ i : Fin 3, u i^2*w.1 h i := by
  rw [innerCoords,canonical_top]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [physicalPoint_apply,physicalVel_top,← mul_assoc]
  calc
    _ = (coordSign h i)^2*(u i^2*w.1 h i) := by ring
    _ = _ := by rw [coordSign_sq,one_mul]

theorem radial_bot (u v : Profile) (w : Profiles) (h : SignGroup) :
    ⟪canonicalPoints u v (botIndex h),physicalVel u v w (botIndex h)⟫ =
      ∑ i : Fin 3, v i^2*w.2 h i := by
  rw [innerCoords,canonical_bot]
  refine Finset.sum_congr rfl ?_
  intro i _
  change -(coordSign h i*v i) * physicalVel u v w (botIndex h) i = _
  rw [physicalVel_bot]
  calc
    _ = (coordSign h i)^2*(v i^2*w.2 h i) := by ring
    _ = _ := by rw [coordSign_sq,one_mul]

theorem sign_at_contact (h : SignGroup) (j i : Fin 3) :
    -(coordSign h i*coordSign (shift h j.succ) i) =
      if i = j then (-1:ℝ) else 1 := by
  rw [coordSign_mul,times_sign_twice,coordSign_atShift]
  split <;> simp

theorem crossVelocity {u v : Profile} {q : ℝ} (hprod : ∀ i, u i*v i = q)
    (w : Profiles) (h : SignGroup) (j : Fin 3) :
    edgeD (canonicalPoints u v) (physicalVel u v w) (topIndex h) (botIndex (shift h j.succ)) =
      q * ∑ i : Fin 3, (if i=j then (-1:ℝ) else 1) *
        (w.1 h i+w.2 (shift h j.succ) i) := by
  rw [edgeD,innerCoords,innerCoords,canonical_bot,canonical_top,← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change physicalVel u v w (topIndex h) i * -(coordSign (shift h j.succ) i*v i) +
    (coordSign h i*u i)*physicalVel u v w (botIndex (shift h j.succ)) i = _
  rw [physicalVel_top,physicalVel_bot,← sign_at_contact h j i,← hprod i]
  ring

end

end Sphere.Proofs.M580Work
