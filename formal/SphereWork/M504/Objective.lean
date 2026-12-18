import SphereWork.M504.Atomic
import SphereWork.M504.SphereExp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M504Work
open Sphere.Tasks
variable {n k m : ℕ}

def nodes (m : ℕ) (i : Fin m) : ℝ := i.val+1

def objective (a w : Fin k → ℝ) (z : Vec m) (Y : Points n) : ℝ :=
  atomEnergy a w Y + atomEnergy (nodes m) z Y

theorem objective_zero (a w : Fin k → ℝ) (Y : Points n) :
    objective a w (0 : Vec m) Y = atomEnergy a w Y := by
  simp [objective,atomEnergy]

theorem objective_agrees {f : ℝ → ℝ} {a w : Fin k → ℝ} {c : ℝ}
    {z : Vec m} {Y : Points n} (hf : ∀ t < 1, f t = c + finitePot a w t)
    (hY : Configuration Y) :
    Energy (dot (withNodes f z)) Y = edgeOffset n c + objective a w z Y := by
  rw [objective, ← energy_finitePot (nodes m) z]
  have h : Energy (dot (withNodes f z)) Y =
      Energy (dot f) Y + Energy (dot (finitePot (nodes m) z)) Y := by
    simp only [Energy,dot,withNodes,finitePot,nodes,Finset.sum_add_distrib]
  rw [h,energy_of_agreement hf hY,add_assoc]

theorem atomEnergy_smooth (a : Fin k → ℝ) :
    ContDiff ℝ ⊤ (fun p : (Fin k → ℝ) × Points n => atomEnergy a p.1 p.2) := by
  unfold atomEnergy Energy dot expPot
  refine ContDiff.sum fun l _ => ?_
  have hl : ContDiff ℝ ⊤ (fun p : (Fin k → ℝ) × Points n => p.1 l) :=
    (contDiff_apply ℝ (fun _ : Fin k => ℝ) l).comp contDiff_fst
  refine hl.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
  have hi : ContDiff ℝ ⊤ (fun p : (Fin k → ℝ) × Points n => p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin n => E) i).comp contDiff_snd
  have hj : ContDiff ℝ ⊤ (fun p : (Fin k → ℝ) × Points n => p.2 j) :=
    (contDiff_apply ℝ (fun _ : Fin n => E) j).comp contDiff_snd
  exact (contDiff_const.mul (hi.inner ℝ hj)).exp

theorem objective_smooth (a w : Fin k → ℝ) :
    ContDiff ℝ ⊤ (fun p : Vec m × Points n => objective a w p.1 p.2) := by
  unfold objective
  exact ((atomEnergy_smooth (n:=n) a).comp (contDiff_const.prodMk contDiff_snd)).add
    (atomEnergy_smooth (nodes m))

def reduced {X : Points n} (a w : Fin k → ℝ) (p : Vec m × normalSpace X) : ℝ :=
  objective a w p.1 (normalMap X p.2)

private theorem smooth_with_slice {P U T : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {F : P × U → ℝ} {g : T → U}
    (hF : ContDiff ℝ ⊤ F) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun p : P × T => F (p.1,g p.2)) :=
  hF.comp₂ contDiff_fst (hg.comp contDiff_snd)

set_option maxHeartbeats 800000 in
theorem reduced_smooth {X : Points n} (hX : UnitPoints X) (a w : Fin k → ℝ) :
    ContDiff ℝ ⊤ (reduced (X:=X) (m:=m) a w) := by
  unfold reduced
  exact smooth_with_slice (P:=Vec m) (U:=Points n) (T:=↥(normalSpace X))
    (F:=fun p : Vec m × Points n => objective a w p.1 p.2) (g:=normalMap X)
    (objective_smooth (m:=m) (n:=n) a w) (normal_smooth hX)

def normalGrad {X : Points n} (a w : Fin k → ℝ) (p : Vec m × normalSpace X) :
    normalSpace X →L[ℝ] ℝ :=
  (fderiv ℝ (reduced a w) p).comp (ContinuousLinearMap.inr ℝ (Vec m) (normalSpace X))

theorem normalGrad_smooth {X : Points n} (hX : UnitPoints X) (a w : Fin k → ℝ) :
    ContDiff ℝ 2 (normalGrad (X:=X) (m:=m) a w) :=
  ((reduced_smooth hX a w).fderiv_right le_top).clm_comp contDiff_const

theorem normalGrad_partial {X : Points n} (hX : UnitPoints X) (a w : Fin k → ℝ)
    (z : Vec m) (v : normalSpace X) :
    HasFDerivAt (fun v' => reduced a w (z,v')) (normalGrad a w (z,v)) v := by
  have hp : HasFDerivAt (fun v' : normalSpace X => (z,v'))
      (ContinuousLinearMap.inr ℝ (Vec m) (normalSpace X)) v :=
    hasFDerivAt_prodMk_right z v
  exact ((reduced_smooth hX a w).differentiable (by simp) (z,v)).hasFDerivAt.comp v hp

theorem normalGrad_at_global {X : Points n} (hX : UnitPoints X) (a w : Fin k → ℝ)
    (z : Vec m) {v : normalSpace X}
    (h : ∀ Y : Points n, UnitPoints Y → objective a w z (normalMap X v) ≤ objective a w z Y) :
    normalGrad a w (z,v) = 0 := by
  have hm : IsLocalMin (fun p : normalSpace X => reduced a w (z,p)) v :=
    Eventually.of_forall fun p => h _ (unit_normalMap hX p)
  exact hm.hasFDerivAt_eq_zero (normalGrad_partial hX a w z v)

end Sphere.Proofs.M504Work
