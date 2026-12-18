import SphereWork.M549.Initial

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact
open Lift

abbrev State := ℝ × Points 8 × ℝ × ℝ
def initialState : State := (0,optEight,0,0)

variable {ℓ : ℝ} (P : Family ℓ) (R : Dual)

lemma beta_cont (j : Fin 8) :
    ContinuousAt (fun s : State => R.beta (P.g s.1) s.2.2.1 s.2.2.2 s.2.1 j) initialState := by
  let X := fun s : State => s.2.1
  let v := fun s : State => R.v (X s) j
  have hx : ContinuousAt X initialState := by unfold X; fun_prop
  have hv : ContinuousAt v initialState :=
    (R.cont j).comp (f := X) (x := initialState) hx
  have h := P.first_joint (θ := Prod.fst) continuousAt_fst rfl hx hv
  have e (i k : Fin 8) : ContinuousAt (fun s => edgeD (X s) (v s) i k) initialState := by
    exact (((continuous_apply i).continuousAt.comp hv).inner
      ((continuous_apply k).continuousAt.comp hx)).add
      (((continuous_apply i).continuousAt.comp hx).inner ((continuous_apply k).continuousAt.comp hv))
  have eq (s : State) : R.beta (P.g s.1) s.2.2.1 s.2.2.2 s.2.1 j =
      -(firstVar (P.g s.1) (X s) (v s) +
        (s.2.2.1*(edgeD (X s) (v s) 2 3 + edgeD (X s) (v s) 6 7) +
         s.2.2.2*(edgeD (X s) (v s) 1 2 + edgeD (X s) (v s) 5 6))) := by
    rw [Dual.beta,D_eq,coeff_sum _ _ _ _ (edgeD_symm _ _)]
    simp [v,X]
  simp only [eq]
  exact (h.add ((continuousAt_snd.snd.fst.mul ((e 2 3).add (e 6 7))).add
    (continuousAt_snd.snd.snd.mul ((e 1 2).add (e 5 6))))).neg

lemma coeff_cont : Continuous (fun s : Vec 8 × ℝ × ℝ => coeff s.1 s.2.1 s.2.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold coeff orientedW adj
  split_ifs <;> fun_prop

lemma weights_cont :
    ContinuousAt (fun s : State => R.weights (P.g s.1) s.2.2.1 s.2.2.2 s.2.1) initialState :=
  coeff_cont.continuousAt.comp
    (f := fun s : State => (R.beta (P.g s.1) s.2.2.1 s.2.2.2 s.2.1,s.2.2))
    ((continuousAt_pi.mpr (beta_cont P R)).prodMk continuousAt_snd.snd)

lemma beta_and_odd (h519 : M519) (h535 : M535) :
    ∀ᶠ s in 𝓝 initialState,
      (∀ j, 0 < R.beta (P.g s.1) s.2.2.1 s.2.2.2 s.2.1 j) ∧
      OddPositive (P.g s.1) (R.weights (P.g s.1) s.2.2.1 s.2.2.2 s.2.1) s.2.1 := by
  obtain ⟨b,o⟩ := initial P R h519 h535
  refine Eventually.and (eventually_all.mpr fun j => ?_) ?_
  · exact continuousAt_const.eventually_lt (beta_cont P R j) (b j)
  · exact (continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk
      (weights_cont P R))).tendsto.eventually (odd_persists P o)

end Contact

end Sphere.Proofs.M549Work
