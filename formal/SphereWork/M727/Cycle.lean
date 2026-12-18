import SphereWork.M727.Gaps
open Real Set
namespace Sphere.Proofs.M727Data
open Sphere.Tasks
noncomputable section

structure Cycle (C : Set E) where
  L : Fin 5 → ℝ
  A : Fin 5 → ℝ
  angles : cyclic A
  lat : ∀ i, L i≠0 → L i∈Icc ((1034:ℝ)/1024/2) (π/2)
  apart : ∀ i j, i≠j → L i=0 → L j=0 → cos (A i-A j)<0.53
  cloud : C=reps L A

def next (A : Fin 5 → ℝ) : Fin 5 → ℝ := ![A 1,A 2,A 3,A 4,A 0+2*π]

theorem nextLaw (A : Fin 5 → ℝ) (i : Fin 5) :
    next A i=A (i+1) ∨ next A i=A (i+1)+2*π := by
  fin_cases i <;> (first | left;rfl | right;rfl)

theorem nextGaps {A : Fin 5 → ℝ} (h : cyclic A) : cyclic (next A) := by
  obtain ⟨h0,h1⟩ := h
  constructor
  · intro i;fin_cases i
    · exact h0 1
    · exact h0 2
    · exact h0 3
    · exact h1
  · change A 1+2*π-(A 0+2*π)∈Icc 0 π
    rw [show A 1+2*π-(A 0+2*π)=A 1-A 0 by ring]
    exact h0 0

theorem cosnext (A : Fin 5 → ℝ) (i j : Fin 5) :
    cos (next A i-next A j)=cos (A (i+1)-A (j+1)) := by
  rcases nextLaw A i with hi|hi <;> rcases nextLaw A j with hj|hj <;> rw [hi,hj]
  · rw [show A (i+1)-(A (j+1)+2*π)=(A (i+1)-A (j+1))-2*π by ring,cos_sub_two_pi]
  · rw [show A (i+1)+2*π-A (j+1)=(A (i+1)-A (j+1))+2*π by ring,cos_add_two_pi]
  · congr 1;ring

def Cycle.step {C : Set E} (c : Cycle C) : Cycle C where
  L i := c.L (i+1)
  A := next c.A
  angles := nextGaps c.angles
  lat i := c.lat (i+1)
  apart i j hij hi hj := by rw [cosnext];exact c.apart _ _ (fun e => hij (add_right_cancel e)) hi hj
  cloud := by
    refine c.cloud.trans ?_
    have hp (z i) : polar z (next c.A i)=polar z (c.A (i+1)) := by
      rcases nextLaw c.A i with h|h <;> rw [h]
      exact polar_period _ _
    ext y
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨i-1,?_⟩
      simpa only [hp,sub_add_cancel] using hi
    · rintro ⟨i,hi⟩
      exact ⟨i+1,by simpa only [hp] using hi⟩

def Cycle.steps {C : Set E} (c : Cycle C) : Fin 5 → Cycle C :=
  ![c,c.step,c.step.step,c.step.step.step,c.step.step.step.step]

theorem stepsL {C : Set E} (c : Cycle C) (k i : Fin 5) :
    (c.steps k).L i=c.L (i+k) := by
  fin_cases k <;> fin_cases i <;> rfl

theorem canonical_pattern : ∀ p q : Fin 5,p≠q → ∃ k : Fin 5,
    (∀ i : Fin 5, (i+k=p ∨ i+k=q) ↔ (i=0 ∨ i=1)) ∨
    (∀ i : Fin 5, (i+k=p ∨ i+k=q) ↔ (i=0 ∨ i=2)) := by decide

theorem canonical {C : Set E} (c : Cycle C) {p q : Fin 5} (hne : p≠q)
    (hz : ∀ i,c.L i=0 ↔ i=p ∨ i=q) : ∃ c' : Cycle C,
    (∀ i,c'.L i=0 ↔ i=0 ∨ i=1) ∨ (∀ i,c'.L i=0 ↔ i=0 ∨ i=2) := by
  obtain ⟨k,hk⟩ := canonical_pattern p q hne
  refine ⟨c.steps k,?_⟩
  have He i : (c.steps k).L i=0 ↔ (i+k=p ∨ i+k=q) := by rw [stepsL,hz]
  rcases hk with h|h
  · exact Or.inl fun i => (He i).trans (h i)
  · exact Or.inr fun i => (He i).trans (h i)

end
end Sphere.Proofs.M727Data
