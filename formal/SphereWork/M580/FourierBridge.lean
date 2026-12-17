import SphereWork.M580.PhysicalVel
import SphereWork.M580.KernelModes

namespace Sphere.Proofs.M580Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

def modeAt (w : Profiles) (k : SignGroup) : Profile × Profile :=
  (fun i => coeff (fun h => w.1 h i) k, fun i => coeff (fun h => w.2 h i) k)

def restoreModes (a : SignGroup → Profile × Profile) : Profiles :=
  (fun h i => assemble (fun k => (a k).1 i) h,
   fun h i => assemble (fun k => (a k).2 i) h)

theorem restore_modeAt (w : Profiles) : restoreModes (modeAt w) = w := by
  apply Prod.ext <;> funext h i
  · exact congrFun (assemble_coeff (fun g => w.1 g i)) h
  · exact congrFun (assemble_coeff (fun g => w.2 g i)) h

theorem modeAt_restore (a : SignGroup → Profile × Profile) : modeAt (restoreModes a) = a := by
  funext k
  apply Prod.ext <;> funext i
  · exact congrFun (coeff_assemble (fun j => (a j).1 i)) k
  · exact congrFun (coeff_assemble (fun j => (a j).2 i)) k

private theorem coeff_add (f g : SignGroup → ℝ) (k : SignGroup) :
    coeff (fun h => f h + g h) k = coeff f k+coeff g k := by
  simp [coeff,mul_add,Finset.sum_add_distrib] <;> ring

private theorem coeff_mul_const (a : ℝ) (f : SignGroup → ℝ) (k : SignGroup) :
    coeff (fun h => a*f h) k = a*coeff f k := by
  change coeffLinear (a • f) k = a*coeffLinear f k
  rw [map_smul] <;> rfl

private theorem coeff_sum3 (a : Profile) (f : Fin 3 → SignGroup → ℝ) (k : SignGroup) :
    coeff (fun h => ∑ i : Fin 3, a i*f i h) k = ∑ i : Fin 3, a i*coeff (f i) k := by
  simp only [Fin.sum_univ_three,coeff_add,coeff_mul_const]

theorem coeff_zero_iff (f : SignGroup → ℝ) : f = 0 ↔ ∀ k, coeff f k = 0 := by
  constructor
  · rintro rfl k
    simp [coeff]
  · intro h
    have e : coeff f = 0 := funext h
    rw [← assemble_coeff f,e]
    funext g
    simp [assemble]

def modesEquiv : Profiles ≃ₗ[ℝ] (SignGroup → Profile × Profile) where
  toFun := modeAt
  invFun := restoreModes
  left_inv := restore_modeAt
  right_inv := modeAt_restore
  map_add' a b := by
    funext k
    apply Prod.ext <;> funext i
    · exact coeff_add (fun h => a.1 h i) (fun h => b.1 h i) k
    · exact coeff_add (fun h => a.2 h i) (fun h => b.2 h i) k
  map_smul' t a := by
    funext k
    apply Prod.ext <;> funext i
    · exact coeff_mul_const t (fun h => a.1 h i) k
    · exact coeff_mul_const t (fun h => a.2 h i) k

theorem tangent_modes (u v : Profile) (w : Profiles) :
    Tangent (canonicalPoints u v) (physicalVel u v w) ↔
      ∀ k : SignGroup, (∑ i : Fin 3, u i^2*(modeAt w k).1 i) = 0 ∧
        (∑ i : Fin 3, v i^2*(modeAt w k).2 i) = 0 := by
  let A := fun h : SignGroup => ∑ i : Fin 3, u i^2*w.1 h i
  let B := fun h : SignGroup => ∑ i : Fin 3, v i^2*w.2 h i
  have ha (k : SignGroup) : coeff A k = ∑ i : Fin 3, u i^2*(modeAt w k).1 i :=
    coeff_sum3 (fun i => u i^2) (fun i h => w.1 h i) k
  have hb (k : SignGroup) : coeff B k = ∑ i : Fin 3, v i^2*(modeAt w k).2 i :=
    coeff_sum3 (fun i => v i^2) (fun i h => w.2 h i) k
  constructor
  · intro ht k
    have eA : A = 0 := funext fun h => (radial_top u v w h).symm.trans (ht (topIndex h))
    have eB : B = 0 := funext fun h => (radial_bot u v w h).symm.trans (ht (botIndex h))
    exact ⟨(ha k).symm.trans ((coeff_zero_iff A).mp eA k),
      (hb k).symm.trans ((coeff_zero_iff B).mp eB k)⟩
  · intro H i
    have eA : A = 0 := (coeff_zero_iff A).mpr fun k => (ha k).trans (H k).1
    have eB : B = 0 := (coeff_zero_iff B).mpr fun k => (hb k).trans (H k).2
    rcases index_dichotomy i with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact (radial_top u v w h).trans (congrFun eA h)
    · exact (radial_bot u v w h).trans (congrFun eB h)

theorem centerMode (u v : Profile) (w : Profiles) (i : Fin 3) :
    centerMap (physicalVel u v w) i =
      4*(u i*(modeAt w i.succ).1 i - v i*(modeAt w i.succ).2 i) := by
  let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  change p (∑ k : Fin 8, physicalVel u v w k) = _
  rw [map_sum,Fin.sum_univ_add (a := 4) (b := 4)]
  change (∑ h : SignGroup, physicalVel u v w (topIndex h) i) +
    (∑ h : SignGroup, physicalVel u v w (botIndex h) i) = _
  simp only [physicalVel_top,physicalVel_bot,coordSign,modeAt]
  have eqA :
      (∑ h : SignGroup, chi i.succ h*(u i*w.1 h i)) =
        u i*(∑ h : SignGroup, chi i.succ h*w.1 h i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  have eqB :
      (∑ h : SignGroup, -(chi i.succ h*(v i*w.2 h i))) =
        -(v i*(∑ h : SignGroup, chi i.succ h*w.2 h i)) := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [eqA,eqB,centered_fourier (fun h => w.1 h i),centered_fourier (fun h => w.2 h i)]
  ring

theorem centered_modes (u v : Profile) (w : Profiles) :
    Centered (physicalVel u v w) ↔
      ∀ i : Fin 3, u i*(modeAt w i.succ).1 i = v i*(modeAt w i.succ).2 i := by
  change centerMap (physicalVel u v w) = 0 ↔ _
  constructor
  · intro h i
    have e := congrArg (fun x : E => x i) h
    rw [centerMode] at e
    change 4*(u i*(modeAt w i.succ).1 i - v i*(modeAt w i.succ).2 i) = 0 at e
    linarith only [e]
  · intro H
    apply PiLp.ext
    intro i
    rw [centerMode,H i]
    simp

theorem fourier_crossVelocity {q : ℝ} {u v : Profile} (hprod : ∀ i, u i*v i = q)
    (w : Profiles) (k : SignGroup) (j : Fin 3) :
    coeff (fun h => edgeD (canonicalPoints u v) (physicalVel u v w)
      (topIndex h) (botIndex (shift h j.succ))) k =
      q * modeRows k (modeAt w k).1 (modeAt w k).2 j := by
  simp_rw [crossVelocity hprod]
  rw [coeff_mul_const,coeff_sum3]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  have hs : coeff (fun h => w.2 (shift h j.succ) i) k =
      chi k j.succ * coeff (fun h => w.2 h i) k :=
    coeff_shift (fun h => w.2 h i) k j.succ
  rw [coeff_add,hs] <;> rfl

theorem edges_kernel_modes {q : ℝ} {u v : Profile} (hq : q ≠ 0) (hprod : ∀ i, u i*v i = q)
    (w : Profiles) :
    (∀ (h : SignGroup) (j : Fin 3), edgeD (canonicalPoints u v) (physicalVel u v w)
      (topIndex h) (botIndex (shift h j.succ)) = 0) ↔
      ∀ (k : SignGroup) (j : Fin 3), modeRows k (modeAt w k).1 (modeAt w k).2 j = 0 := by
  constructor
  · intro h k j
    have h0 : (fun g => edgeD (canonicalPoints u v) (physicalVel u v w)
      (topIndex g) (botIndex (shift g j.succ))) = 0 := funext (fun g => h g j)
    have hc := (coeff_zero_iff _).mp h0 k
    rw [fourier_crossVelocity hprod] at hc
    exact (mul_eq_zero.mp hc).resolve_left hq
  · intro h g j
    have h0 : (fun a => edgeD (canonicalPoints u v) (physicalVel u v w)
      (topIndex a) (botIndex (shift a j.succ))) = 0 := by
        apply (coeff_zero_iff _).mpr
        intro k
        rw [fourier_crossVelocity hprod,h k j,mul_zero]
    exact congrFun h0 g

end

end Sphere.Proofs.M580Work
