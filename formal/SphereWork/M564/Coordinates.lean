/- The inverse function argument adapts SphereWork/M506/Implicit.lean
   by @inertia42 (PR #836), ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0. -/
import SphereWork.M564.Select
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Module

abbrev Z := MultiCoord 8 4 1

def col : ℝ →L[ℝ] Vec 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x _ => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def coords (L : Third →L[ℝ] Vec 4) (Y : Points 8) : Z :=
  (strong Y,L (cub Y),col (axis Y))

def param (L : Third →L[ℝ] Vec 4) := coords L ∘ sliceMap B

lemma param_reg (L) : ContDiff ℝ 2 (param L) := by
  have a : ContDiff ℝ 2 (coords L) :=
    strong_reg.prodMk ((L.contDiff.comp cub_reg).prodMk (col.contDiff.comp axis_reg))
  exact a.comp ((slice_smooth configured).of_le (by decide))

lemma param_zero (h332 : M332) (L) : param L 0 = 0 := by
  have h := base_both h332
  have s : strong B = 0 := congrArg Prod.fst h
  have t : cub B = 0 := congrArg Prod.snd h
  rw [param,Function.comp_apply,slice_zero,coords,s,t,axis_zero,map_zero,map_zero]
  rfl

lemma param_d (L) (v : V) :
    fderiv ℝ (param L) 0 v = (lin strong v,L (lin cub v),col (lin axis v)) := by
  have h : HasFDerivAt (param L)
      ((lin strong).prod ((L.comp (lin cub)).prod (col.comp (lin axis)))) 0 :=
    (lin_has strong_reg).prodMk ((L.hasFDerivAt.comp _ (lin_has cub_reg)).prodMk
      (col.hasFDerivAt.comp _ (lin_has axis_reg)))
  rw [h.fderiv]
  rfl

structure Coords where
  L : Third →L[ℝ] Vec 4
  J : Z → V
  origin : param L 0 = 0
  zero : J 0 = 0
  reg : ContDiffAt ℝ 2 J 0
  left : ∀ᶠ v in 𝓝 (0:V), J (param L v) = v
  right : ∀ᶠ x in 𝓝 (0:Z), param L (J x) = x

theorem exist_coords (h332 : M332) (h422 : M422) (h562 : M562) : Nonempty Coords := by
  obtain ⟨L,hL⟩ := select_four h332 h422 h562
  let D := fderiv ℝ (param L) 0
  have inj : Function.Injective D.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    change fderiv ℝ (param L) 0 v = 0 at h
    rw [param_d] at h
    exact hL v (congrArg Prod.fst h) (congrArg (fun p : Z => p.2.1) h)
      (congrArg (fun p : Z => p.2.2 0) h)
  have eq : finrank ℝ V = finrank ℝ Z := by
    rw [dimV]
    simp [Z,MultiCoord,Vec,finrank_prod]
  let E := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap inj eq).toContinuousLinearEquiv
  have c := (param_reg L).contDiffAt (x := 0)
  have d : HasFDerivAt (param L) (E : V →L[ℝ] Z) 0 :=
    (c.differentiableAt (by decide)).hasFDerivAt
  have s := c.hasStrictFDerivAt d (by decide)
  let J := s.localInverse (param L) E 0
  have hJ : ContDiffAt ℝ 2 J (param L 0) := c.to_localInverse d (by decide)
  have z : J (param L 0) = 0 := s.localInverse_apply_image
  have r : ∀ᶠ x in 𝓝 (param L 0), param L (J x) = x := s.eventually_right_inverse
  rw [param_zero h332] at hJ z r
  exact ⟨L,J,param_zero h332 L,z,hJ,s.eventually_left_inverse,r⟩

namespace Coords

variable (C : Coords)

def pts (x : Z) := sliceMap B (C.J x)

lemma pts_zero : C.pts 0 = B := by rw [pts,C.zero,slice_zero]

lemma pts_reg : ContDiffAt ℝ 2 C.pts 0 :=
  ((slice_smooth configured).of_le (by decide)).contDiffAt.comp _ C.reg

lemma unit (x : Z) : UnitPoints (C.pts x) :=
  unit_slice configured (show normalSlice B (C.J x).val from (C.J x).property).1

lemma config : ∀ᶠ x in 𝓝 (0 : Z), Configuration (C.pts x) := by
  have t := C.reg.continuousAt.tendsto
  rw [C.zero] at t
  exact t.eventually (slice_config configured)

lemma strong_eq : ∀ᶠ x in 𝓝 (0:Z), strong (C.pts x) = x.1 :=
  C.right.mono fun _ h => congrArg Prod.fst h

end Coords

end Sphere.Proofs.M564Work
