import SphereWork.M618.Axis
import Mathlib.Tactic.Ring

noncomputable section
open scoped RealInnerProductSpace
namespace Sphere.Proofs.M618Work
open Sphere.Tasks

variable {X : Points 7} {F : Frame X}

def Axis.area (a : Axis F) (v x : E) : ℝ :=
  a.Q v 0 * a.Q x 1 - a.Q v 1 * a.Q x 0

def Axis.b0 (a : Axis F) := a.Q.symm (xyz 1 0 0)
def Axis.b1 (a : Axis F) := a.Q.symm (xyz 0 1 0)
def Axis.b2 (a : Axis F) := a.Q.symm (xyz 0 0 1)

private theorem Axis.expand (a : Axis F) (v : E) :
    v = (a.Q v 0) • a.b0 + (a.Q v 1) • a.b1 + (a.Q v 2) • a.b2 := by
  apply a.Q.injective
  simp only [map_add,map_smul,b0,b1,b2,LinearIsometryEquiv.apply_symm_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [xyz]

private theorem Axis.expand_R (a : Axis F) (v : E) :
    F.R v = (-a.Q v 0) • a.b0 + (-a.Q v 1) • a.b1 + (a.Q v 2) • a.b2 := by
  apply a.Q.injective
  rw [a.turn_eq]
  simp only [map_add,map_smul,b0,b1,b2,LinearIsometryEquiv.apply_symm_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turn,xyz]

/-- The transverse rotation terms cancel between the two members of a pair. -/
theorem Axis.pair (a : Axis F) {A : E →ₗ[ℝ] E}
    (ha : ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0) (v x : E) :
    ⟪v,A x⟫ + ⟪F.R v,A (F.R x)⟫ = 2 * ⟪a.b0,A a.b1⟫ * a.area v x := by
  have hd (u : E) : ⟪u,A u⟫ = 0 := by
    have h := ha u u
    rw [real_inner_comm u (A u)] at h
    exact (add_self_eq_zero.mp h)
  have h01 : ⟪a.b1,A a.b0⟫ = -⟪a.b0,A a.b1⟫ := by
    rw [real_inner_comm]
    exact eq_neg_of_add_eq_zero_left (ha _ _)
  unfold area
  rw [a.expand_R v,a.expand_R x]
  conv_lhs =>
    lhs
    rw [a.expand v,a.expand x]
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hd,h01]
  ring

abbrev Triple := Fin 3 → E

/-- Extend the three chosen velocities to all seven vertices. -/
def liftV (F : Frame X) : Triple →ₗ[ℝ] Points 7 where
  toFun v i := ![v 0,F.R (v 0),0,v 1,v 2,F.R (v 2),F.R (v 1)] (F.σ.symm i)
  map_add' u v := by
    funext i
    obtain ⟨j,rfl⟩ := F.σ.surjective i
    simp only [Pi.add_apply,Equiv.symm_apply_apply]
    fin_cases j <;> simp
  map_smul' c v := by
    funext i
    obtain ⟨j,rfl⟩ := F.σ.surjective i
    simp only [Pi.smul_apply,Equiv.symm_apply_apply,RingHom.id_apply]
    fin_cases j <;> simp

theorem liftV_apply (F : Frame X) (v : Triple) (i : Fin 7) :
    liftV F v (F.σ i) = ![v 0,F.R (v 0),0,v 1,v 2,F.R (v 2),F.R (v 1)] i := by
  simp [liftV]

theorem liftV_inj (F : Frame X) : Function.Injective (liftV F) := by
  intro u v h
  have he (i : Fin 7) := congrFun h (F.σ i)
  simp only [liftV_apply] at he
  funext k
  fin_cases k
  · exact he 0
  · exact he 3
  · exact he 4

def pick : Fin 3 → Fin 7 := ![0,3,4]

def constraints (a : Axis F) : Triple →ₗ[ℝ] ((Fin 3 → ℝ) × ℝ) where
  toFun v := (fun i => ⟪X (F.σ (pick i)),v i⟫,
    ∑ i, a.area (v i) (X (F.σ (pick i))))
  map_add' u v := by
    apply Prod.ext
    · funext i; simp [inner_add_right]
    · simp [Axis.area,Fin.sum_univ_three]
      ring
  map_smul' c v := by
    apply Prod.ext
    · funext i; simp [real_inner_smul_right]
    · simp [Axis.area,Fin.sum_univ_three]
      ring

end Sphere.Proofs.M618Work
