import SphereTasks.Part4
import Mathlib.Tactic
open Real BigOperators
open Sphere.Tasks
namespace Sphere.M434Fourier
noncomputable section

abbrev angles := Fin 5 → ℝ
def C (θ : angles) (k : ℝ) := ∑ i, cos (k*θ i)
def S (θ : angles) (k : ℝ) := ∑ i, sin (k*θ i)
def M (θ : angles) (k : ℝ) := (C θ k)^2+(S θ k)^2
def edges (F : Fin 5 → Fin 5 → ℝ) := ∑ i, ∑ j with i<j, F i j
def circleEnergy (f : ℝ → ℝ) (θ : angles) := edges (fun i j => f (cos (θ i-θ j)))
def far : ℝ := (-1-sqrt 5)/4
def near : ℝ := (-1+sqrt 5)/4

theorem pairs (F : Fin 5 → Fin 5 → ℝ) (hF : ∀ i j,F i j=F j i) :
    2*edges F = (∑ i,∑ j,F i j)-(∑ i,F i i) := by
  have he : 2*edges F+(∑ i,F i i)=∑ i,∑ j,F i j := by
    have h : edges F = ∑ i,∑ j, if j < i then F i j else 0 := by
      unfold edges
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hF i j]
    unfold edges at *
    rw [two_mul]
    conv_lhs => lhs; rhs; rw [h]
    simp only [Finset.sum_filter]
    conv_lhs => rhs; rw [show (∑ i,F i i)=∑ i,∑ j, if i = j then F i j else 0 by simp]
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    try simp only [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.ne,not_lt_of_ge h.le]
    · simp
    · simp [h,h.ne',not_lt_of_ge h.le]
  linarith

theorem correl (θ : angles) (k : ℝ) :
    2*edges (fun i j => cos (k*(θ i-θ j)))=M θ k-5 := by
  rw [pairs]
  · simp only [sub_self,mul_zero,cos_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,mul_one]
    congr 1
    simp only [mul_sub,cos_sub,M,C,S,pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
    simp only [mul_comm]
  · intro i j
    rw [show k*(θ i-θ j)= -(k*(θ j-θ i)) by ring,cos_neg]

theorem far_lt : far < near := by
  have hp := Real.sqrt_pos.mpr (show (0:ℝ)<5 by norm_num)
  unfold far near
  linarith
theorem neg_one_le_far : -1 ≤ far := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold far
  nlinarith

theorem cubic_contact (f : ℝ → ℝ) {v : ℝ} (hv : v=far ∨ v=near) :
    cubicAt f far near v = f v := by
  rcases hv with rfl|rfl
  · simp [cubicAt]
  · have h : near-far ≠ 0 := sub_ne_zero.mpr far_lt.ne'
    unfold cubicAt
    field_simp
    all_goals first | ring | exact h

theorem minor {s : ℝ} (hs : 0 < s) (H : M407) (v : ℝ) :
    cubicAt (expPot s) far near v ≤ expPot s v ∧
    (cubicAt (expPot s) far near v = expPot s v → v=far ∨ v=near) := by
  by_cases hc : v=far ∨ v=near
  · exact ⟨(cubic_contact _ hc).le, fun _ => hc⟩
  · push_neg at hc
    have h := (H 4 s far near (by norm_num) hs neg_one_le_far far_lt).2.2.2 v hc.1 hc.2
    exact ⟨h.le,fun he => (h.ne he).elim⟩

def refValue (c a b d : ℝ) := 10*c-5*(a+b+d)
theorem interp (f : ℝ → ℝ) (θ : angles) (c a b d : ℝ)
    (h : ∀ t : ℝ,f (cos t) = c+2*(a*cos t+b*cos (2*t)+d*cos (3*t))) :
    circleEnergy f θ = refValue c a b d + a*M θ 1+b*M θ 2+d*M θ 3 := by
  have h1 := correl θ 1
  have h2 := correl θ 2
  have h3 := correl θ 3
  simp only [one_mul] at h1
  unfold circleEnergy edges
  simp only [h,Finset.sum_add_distrib,←Finset.mul_sum]
  unfold edges at h1 h2 h3
  have hconst : (∑ i : Fin 5,∑ j : Fin 5 with i<j,c) = 10*c := by
    have hc := pairs (fun _ _ => c) (fun _ _ => rfl)
    simp only [edges,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hc
    simp only [Finset.sum_const,nsmul_eq_mul] at *
    linarith
  unfold refValue
  linear_combination a*h1+b*h2+d*h3+hconst

end
end Sphere.M434Fourier
