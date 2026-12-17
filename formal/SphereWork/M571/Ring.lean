import SphereTasks.Part5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M571
open Sphere Sphere.Tasks

def mean (R : Points 4) : E := (1/4:ℝ) • (R 0+R 1+R 2+R 3)
def alt (R : Points 4) : E := (1/4:ℝ) • (R 0-R 1+R 2-R 3)
def diagA (R : Points 4) : E := (1/2:ℝ) • (R 0-R 2)
def diagB (R : Points 4) : E := (1/2:ℝ) • (R 1-R 3)
def deficit (q : ℝ) (R : Points 4) (i : Fin 4) := q-⟪R i,R (i+1)⟫
def defSum (q : ℝ) (R : Points 4) := ∑ i,deficit q R i

lemma ring_id (R : Points 4) (q : ℝ) (hunit : ∀ i,‖R i‖=1) :
    8*⟪alt R,diagA R⟫ = deficit q R 0 - deficit q R 1 - deficit q R 2 + deficit q R 3 ∧
    8*⟪alt R,diagB R⟫ = -deficit q R 0 - deficit q R 1 + deficit q R 2 + deficit q R 3 ∧
    4*⟪diagA R,diagB R⟫ = -deficit q R 0 + deficit q R 1 - deficit q R 2 + deficit q R 3 ∧
    ⟪mean R,diagA R⟫ = -⟪alt R,diagA R⟫ ∧ ⟪mean R,diagB R⟫ = ⟪alt R,diagB R⟫ ∧
    ‖diagA R‖^2 - ‖diagB R‖^2 = -4*⟪mean R,alt R⟫ := by
  have hh (i : Fin 4) : ⟪R i,R i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hunit];norm_num
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
  simp only [mean,alt,diagA,diagB,deficit,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,Fin.reduceAdd,Fin.isValue,hh]
  simp only [real_inner_comm (R 1) (R 0),real_inner_comm (R 2) (R 0),real_inner_comm (R 2) (R 1),
    real_inner_comm (R 3) (R 0),real_inner_comm (R 3) (R 1),real_inner_comm (R 3) (R 2)]
  constructor <;> [ring;skip]
  constructor <;> [ring;skip]
  constructor <;> [ring;skip]
  constructor <;> [ring;skip]
  constructor <;> ring

lemma ring_bounds (R : Points 4) (q : ℝ) (hunit : ∀ i,‖R i‖=1)
    (hn : ∀ i,0≤deficit q R i) :
    |⟪alt R,diagA R⟫| ≤ defSum q R ∧ |⟪alt R,diagB R⟫| ≤ defSum q R ∧
      |⟪diagA R,diagB R⟫| ≤ defSum q R := by
  obtain ⟨a,b,c,_⟩ := ring_id R q hunit
  simp only [defSum,Fin.sum_univ_four,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [a,b,c,hn 0,hn 1,hn 2,hn 3]

lemma ring_dev (R : Points 4) (u : E) :
    ringDev R u = 4*(‖alt R‖^2+⟪alt R,u⟫^2)+2*(⟪diagA R,u⟫^2+⟪diagB R,u⟫^2) := by
  simp only [ringDev,alt,diagA,diagB,real_inner_smul_left];ring

end Sphere.Work.M571
