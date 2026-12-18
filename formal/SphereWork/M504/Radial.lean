import SphereWork.M504.NormalLinear

noncomputable section
open scoped RealInnerProductSpace
namespace Sphere.Proofs.M504Work
open Sphere.Tasks
variable {n : ℕ}

def radialLift (X : Points n) : Vec n →ₗ[ℝ] Points n where
  toFun r i := r i • X i
  map_add' a b := by
    funext i
    exact add_smul (a i) (b i) (X i)
  map_smul' c a := by
    funext i
    exact mul_smul c (a i) (X i)

theorem radial_radialLift {X : Points n} (hX : UnitPoints X) (r : Vec n) :
    radial X (radialLift X r) = r := by
  funext i
  change ⟪X i,r i • X i⟫ = r i
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hX i]
  simp

def tangentRadialJoin (X : Points n) : (tangentSpace X × Vec n) →ₗ[ℝ] Points n where
  toFun p := p.1.val + radialLift X p.2
  map_add' p q := by
    change (p.1.val+q.1.val)+radialLift X (p.2+q.2) =
      (p.1.val+radialLift X p.2)+(q.1.val+radialLift X q.2)
    rw [map_add]
    abel
  map_smul' c p := by
    change c • p.1.val + radialLift X (c • p.2) = c • (p.1.val+radialLift X p.2)
    rw [smul_add,map_smul]

theorem tangentRadialJoin_bijective {X : Points n} (hX : UnitPoints X) :
    Function.Bijective (tangentRadialJoin X) := by
  constructor
  · intro p q he
    have heq : p.1.val + radialLift X p.2 = q.1.val + radialLift X q.2 := he
    have hp : radial X p.1.val = 0 := LinearMap.mem_ker.mp p.1.property
    have hq : radial X q.1.val = 0 := LinearMap.mem_ker.mp q.1.property
    have hr := congrArg (radial X) heq
    rw [map_add,map_add,radial_radialLift hX,radial_radialLift hX,hp,hq,zero_add,zero_add] at hr
    apply Prod.ext _ hr
    apply Subtype.ext
    rw [hr] at heq
    exact add_right_cancel heq
  · intro y
    let r := radial X y
    let v := y-radialLift X r
    have hv : v ∈ tangentSpace X := LinearMap.mem_ker.mpr (by
      change radial X (y-radialLift X r) = 0
      rw [map_sub,radial_radialLift hX]
      exact sub_self _)
    refine ⟨(⟨v,hv⟩,r),?_⟩
    change (y-radialLift X r)+radialLift X r = y
    exact sub_add_cancel _ _

abbrev ChartDomain (X : Points n) := (skewSpace × normalSpace X) × Vec n

set_option backward.isDefEq.respectTransparency false in
def chartLinear {X : Points n} (hX : UnitPoints X) (hR : FullRank X) :
    ChartDomain X ≃L[ℝ] Points n :=
  ((tangentIso hR).prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n))).trans
    (finiteContEquiv (V:=↥(tangentSpace X) × Vec n) (W:=Points n)
      (tangentRadialJoin X) (tangentRadialJoin_bijective hX))

theorem chartLinear_val {X : Points n} (hX : UnitPoints X) (hR : FullRank X)
    (p : ChartDomain X) (i : Fin n) :
    chartLinear hX hR p i = p.1.1.val (X i) + p.1.2.val i + p.2 i • X i := by
  unfold chartLinear tangentIso
  rfl

end Sphere.Proofs.M504Work
