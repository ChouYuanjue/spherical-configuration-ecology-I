import SphereTasks.Part1B
import SphereTasks.Part5

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private theorem ring_identity (R : Points 4) (u : E) (h : ℝ) (hu : ‖u‖ = 1)
    (hsum : (∑ j, R j) = (4*h) • u) :
    (∑ j, ⟪R j,u⟫^2) - (∑ j, ⟪R j,R (j+1)⟫) = ringDev R u := by
  have hu2 : ⟪u,u⟫ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hR : R 3 = (4*h) • u - R 0 - R 1 - R 2 := by
    simp only [Fin.sum_univ_four] at hsum
    calc
      R 3 = (R 0 + R 1 + R 2 + R 3) - R 0 - R 1 - R 2 := by abel
      _ = _ := by rw [hsum]
  unfold ringDev
  simp only [Fin.sum_univ_four]
  norm_num only [Fin.isValue, Fin.reduceAdd]
  rw [hR, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hu2]
  simp only [real_inner_comm (R 0) u, real_inner_comm (R 1) u, real_inner_comm (R 2) u,
    real_inner_comm (R 0) (R 1), real_inner_comm (R 0) (R 2), real_inner_comm (R 1) (R 2)]
  ring

private theorem rings_axis (X : Points 8) (q h : ℝ) (u : E) (hc : Centered X) (hu : ‖u‖ = 1)
    (hs : (∑ j, ringShift X 0 j) = (4*h) • u) :
    (∑ i, ⟪X i,u⟫^2) - 8*q =
      (∑ i, ringDev (ringShift X i) u) -
      ∑ i, ∑ j : Fin 4, (q - ⟪ringShift X i j,ringShift X i (j+1)⟫) := by
  have hsplit : (∑ j, ringShift X 0 j) + (∑ j, ringShift X 1 j) = 0 := by
    have hh := hc
    simp [Centered, Fin.sum_univ_succ, ringShift] at hh ⊢
    simpa only [add_assoc] using hh
  have hs1 : (∑ j, ringShift X 1 j) = (4*(-h)) • u := by
    have h0 : (∑ j, ringShift X 1 j) = -((4*h) • u) := by rw [hs] at hsplit; exact eq_neg_of_add_eq_zero_right hsplit
    rw [h0, ← neg_smul]
    congr 1
    ring
  have h0 := ring_identity (ringShift X 0) u h hu hs
  have h1 := ring_identity (ringShift X 1) u (-h) hu hs1
  simp only [Fin.sum_univ_two] at h0 h1 ⊢
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceAdd] at h0 h1 ⊢
  simp only [ringShift] at h0 h1 ⊢
  simp only [Fin.sum_univ_succ] at ⊢
  simp only [Fin.isValue, Fin.reduceAdd, Nat.reduceMul, Nat.reduceAdd, Fin.sum_univ_zero] at ⊢
  norm_num at h0 h1 ⊢
  nlinarith [h0,h1]

private theorem frame_algebra (F : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (q : ℝ)
    (ht : F 0 0 + F 1 1 + F 2 2 = 8) (hu : u 0^2+u 1^2+u 2^2 = 1) :
    (∑ a : Fin 3, ∑ b : Fin 3, (F a b - (if a=b then (8:ℝ)/3 else 0))^2) -
    (∑ a : Fin 3, ∑ b : Fin 3, (F a b - ((if a=b then 4*(1-q) else 0)+(12*q-4)*u a*u b))^2) =
      2*(12*q-4)*((∑ a : Fin 3, ∑ b : Fin 3, F a b*u a*u b)-8*q) + 96*(1/3-q)^2 := by
  have hf : F 2 2 = 8-F 0 0-F 1 1 := by linarith
  have hu2 : u 2^2 = 1-u 0^2-u 1^2 := by linarith
  have hu4 : u 2^4 = (1-u 0^2-u 1^2)^2 := by
    calc
      _ = (u 2^2)^2 := by ring
      _ = _ := by rw [hu2]
  simp only [Fin.sum_univ_three]
  norm_num only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_ofNat]
  rw [hf]
  ring_nf
  simp only [hu2,hu4]
  ring

private theorem inner_coords (x y : E) : ⟪x,y⟫ = ∑ a : Fin 3, x a*y a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem frame_trace (X : Points 8) (hX : UnitPoints X) :
    vFrame X 0 0 + vFrame X 1 1 + vFrame X 2 2 = 8 := by
  have hu (i : Fin 8) : ∑ a : Fin 3, X i a * X i a = 1 := by
    rw [← inner_coords, real_inner_self_eq_norm_sq, hX i]
    norm_num
  have ht : ∑ a : Fin 3, ∑ i : Fin 8, X i a * X i a = 8 := by
    rw [Finset.sum_comm]
    simp [hu]
  simpa [vFrame, Fin.sum_univ_three] using ht

private theorem frame_axis (X : Points 8) (u : E) :
    (∑ a : Fin 3, ∑ b : Fin 3, vFrame X a b * u a * u b) = ∑ i, ⟪X i,u⟫^2 := by
  have hid (i : Fin 8) : ⟪X i,u⟫^2 =
      ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X i b)*u a*u b := by
    rw [inner_coords]
    simp only [Fin.sum_univ_three]
    ring
  simp_rw [hid, vFrame, Matrix.of_apply, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

set_option maxHeartbeats 2000000 in
theorem verifiedM570 (hM122 : M122) : M570 := by
  intro X q h u hX hc hu hs
  dsimp only
  have hfirst := rings_axis X q h u hc hu hs
  refine ⟨hfirst, ?_⟩
  have hu2 : (u 0)^2+(u 1)^2+(u 2)^2 = 1 := by
    have hh : ⟪u,u⟫ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    rw [inner_coords, Fin.sum_univ_three] at hh
    nlinarith
  have ht := frame_trace X hX
  have hframe := frame_algebra (fun a b => vFrame X a b) (fun a => u a) q ht hu2
  change frameError X - refFrameError X u q =
      2*(12*q-4)*((∑ a : Fin 3, ∑ b : Fin 3, vFrame X a b*u a*u b)-8*q) + 96*(1/3-q)^2 at hframe
  rw [frame_axis, hfirst] at hframe
  have hm := (hM122 8 X hX).2
  norm_num at hm
  nlinarith [hm,hframe]
end Sphere.Proofs
