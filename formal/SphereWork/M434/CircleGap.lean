import SphereWork.M434.Fourier
open Real
namespace Sphere.M434Fourier
open Sphere.Tasks
noncomputable section

def circSlack (s : ℝ) (θ : angles) :=
  circleEnergy (expPot s) θ - circleEnergy (cubicAt (expPot s) far near) θ

theorem circle_slack (H : M407) {s : ℝ} (hs : 0 < s) (θ : angles) :
    0 ≤ circSlack s θ ∧ (circSlack s θ=0 → ∀ i j : Fin 5,i<j →
      cos (θ i-θ j)=far ∨ cos (θ i-θ j)=near) := by
  let w := fun i j : Fin 5 => expPot s (cos (θ i-θ j))-
    cubicAt (expPot s) far near (cos (θ i-θ j))
  have hw (i j : Fin 5) : 0 ≤ w i j := sub_nonneg.mpr (minor hs H _).1
  have h : circSlack s θ = edges w := by
    unfold circSlack circleEnergy edges w
    simp only [Finset.sum_sub_distrib]
  have row (i : Fin 5) : 0 ≤ ∑ j with i<j,w i j := Finset.sum_nonneg fun j _ => hw i j
  constructor
  · rw [h];exact Finset.sum_nonneg fun i _ => row i
  · intro he i j hij
    rw [h] at he
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => row i)).mp he i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw i j)).mp hr j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hij⟩)
    exact (minor hs H _).2 (sub_eq_zero.mp hj).symm
end
end Sphere.M434Fourier
