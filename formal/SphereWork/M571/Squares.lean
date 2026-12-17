import SphereWork.M571.Ring
import SphereAudit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M571
open Sphere Sphere.Tasks

def rad : ℝ := Real.sqrt (2/3)
def z0 : ℝ := 1/Real.sqrt 3
def zunit : E := xyz 0 0 1
def sqmodel (θ : ℝ) : Points 8 := ![
  xyz rad 0 z0,xyz 0 rad z0,xyz (-rad) 0 z0,xyz 0 (-rad) z0,
  xyz (rad*Real.cos θ) (rad*Real.sin θ) (-z0),xyz (-rad*Real.sin θ) (rad*Real.cos θ) (-z0),
  xyz (-rad*Real.cos θ) (-rad*Real.sin θ) (-z0),xyz (rad*Real.sin θ) (-rad*Real.cos θ) (-z0)]
def sqparam (θ : ℝ) (j : Fin 4) (h : ℝ) : E :=
  let a := j.val*(Real.pi/2) + (if h=1 then 0 else θ)
  xyz (rad*Real.cos a) (rad*Real.sin a) (h/Real.sqrt 3)

lemma model_param (θ : ℝ) (i : Fin 2) (j : Fin 4) :
    ringShift (sqmodel θ) i j = sqparam θ j (if i=0 then 1 else -1) := by
  have pi2 : 2*(Real.pi/2) = Real.pi := by ring
  have pi3 : 3*(Real.pi/2) = Real.pi+Real.pi/2 := by ring
  fin_cases i <;> fin_cases j <;> norm_num [ringShift,sqmodel,sqparam,rad,z0,pi2,pi3,
    Real.cos_add,Real.sin_add,Real.cos_pi_div_two,Real.sin_pi_div_two] <;> simp [neg_div,one_div]

lemma model_shape {Y : Points 8} (hy : Configuration Y) (h : Squares Y) :
    ∃ θ ∈ Icc (0:ℝ) (Real.pi/4), shape (sqmodel θ) = shape Y := by
  obtain ⟨Q,θ,h0,h1,hset⟩ := h
  have inc (i : Fin 8) : ∃ j, sqmodel θ j=Q (Y i) := by
    have hI : Q (Y i) ∈ range (fun j => Q (Y j)) := ⟨i,rfl⟩
    rw [hset] at hI
    obtain ⟨j,h,hh,he⟩ := hI
    rcases hh with he1|he1 <;> subst h
    · exact ⟨⟨j.val,by omega⟩,by simpa [ringShift,sqparam,rad] using (model_param θ 0 j).trans (by simpa [sqparam,rad] using he.symm)⟩
    · exact ⟨⟨4+j.val,by omega⟩,by simpa [ringShift,sqparam,rad] using (model_param θ 1 j).trans (by simpa [sqparam,rad] using he.symm)⟩
  choose σ hσ using inc
  have inj : Function.Injective σ := fun a b h => hy.1 (Q.injective (by rw [←hσ a,←hσ b,h]))
  let σ' := Equiv.ofBijective σ ((Finite.injective_iff_bijective).mp inj)
  refine ⟨θ,⟨h0,h1⟩,(shape_eq_iff _ _).mpr ⟨Q,σ'.symm,?_⟩⟩
  intro i
  simpa [show σ (σ'.symm i)=i from σ'.apply_symm_apply i] using hσ (σ'.symm i)

lemma model_cont : Continuous sqmodel := by
  apply continuous_pi;intro i
  fin_cases i <;> simp [sqmodel,xyz] <;> fun_prop

lemma shape_cont {n : ℕ} : Continuous (shape (n:=n)) := by
  apply LipschitzWith.continuous (K:=1)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  refine (shape_dist_le_iff X Y dist_nonneg).mpr ⟨LinearIsometryEquiv.refl ℝ E,Equiv.refl _,fun i => ?_⟩
  exact (dist_eq_norm _ _).symm.le.trans (dist_le_pi_dist X Y i)

end Sphere.Work.M571
