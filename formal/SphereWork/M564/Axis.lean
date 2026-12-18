import SphereWork.M564.Coordinates

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

namespace Coords

variable (C : Coords)

def T (z : Z) := cub (C.pts z)
def P (z : Z) := moment (C.pts z) 4

lemma T_reg : ContDiffAt ℝ 2 C.T 0 := cub_reg.contDiffAt.comp _ C.pts_reg

lemma observation : (fun z => C.L (C.T z)) =ᶠ[𝓝 (0:Z)] fun z => z.2.1 :=
  C.right.mono fun _ h => congrArg (fun p : Z => p.2.1) h

lemma independent (w : Vec 4) (h : fderiv ℝ C.T 0 (0,w,0) = 0) : w = 0 := by
  let A : Z →L[ℝ] Vec 4 :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have d : HasFDerivAt (fun z => C.L (C.T z)) (C.L.comp (fderiv ℝ C.T 0)) 0 :=
    C.L.hasFDerivAt.comp 0 (C.T_reg.differentiableAt (by decide)).hasFDerivAt
  have e := d.unique (A.hasFDerivAt.congr_of_eventuallyEq C.observation)
  change A (0,w,0) = 0
  rw [← e,ContinuousLinearMap.comp_apply,h,map_zero]

/-- An actual twist (with labels retained) realizes every sufficiently small
point of the last coordinate axis. -/
lemma pure (h332 : M332) (h422 : M422) :
    ∀ᶠ y in 𝓝 (0 : Vec 1), C.T (0,0,y) = 0 ∧ C.P (0,0,y) = twist_cost (y 0) := by
  obtain ⟨r,hr,back⟩ := Metric.eventually_nhds_iff.mp C.left
  have ty : Tendsto (fun y : Vec 1 => y 0) (𝓝 0) (𝓝 0) := (continuous_apply _).tendsto _
  have t : Tendsto (fun y : Vec 1 => twist (undo (y 0))) (𝓝 0) (𝓝 B) := by
    have d := twist_reg.continuous.tendsto (0:ℝ)
    rw [twist_zero] at d
    exact d.comp (undo_lim.comp ty)
  filter_upwards [ty.eventually undo_axis,t.eventually (reach_map configured r hr)] with y a near
  let X := twist (undo (y 0))
  obtain ⟨v,hv,Q,eq⟩ := near (twist_config _)
  have ey : shape (sliceMap B v) = shape X :=
    ((shape_eq_iff X _).mpr ⟨Q,Equiv.refl _,eq⟩).symm
  have u := unit_slice configured (show normalSlice B v.val from v.property).1
  have b := both_move u (twist_unit _) ey (twist_both h332 h422 _)
  have bs : strong (sliceMap B v) = 0 := congrArg Prod.fst b
  have bt : cub (sliceMap B v) = 0 := congrArg Prod.snd b
  have ea : axis (sliceMap B v) = y 0 := by
    unfold axis at a ⊢
    rwa [eq 0,eq 4,Q.inner_map_map] at a
  have e : param C.L v = (0,0,y) := by
    have f : col (y 0) = y := funext fun i => congrArg y (Subsingleton.elim 0 i)
    rw [param,Function.comp_apply,coords,bs,bt,ea,map_zero,f]
  have j := back (y := v) (by rwa [dist_zero_right])
  rw [e] at j
  unfold T P pts
  rw [j]
  refine ⟨bt,?_⟩
  have m : moment (sliceMap B v) 4 = moment X 4 := energy_shape _ ey
  rw [m,show X = twist (undo (y 0)) from rfl,fourth_twist h422,a]

lemma pure_T (h332 : M332) (h422 : M422) :
    ∀ᶠ y in 𝓝 (0:Vec 1), C.T (0,0,y) = 0 :=
  (C.pure h332 h422).mono fun _ h => h.1

end Coords

end Sphere.Proofs.M564Work
