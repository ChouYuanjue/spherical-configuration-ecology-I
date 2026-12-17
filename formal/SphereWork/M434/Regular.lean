import SphereWork.M434.Fourier
import SphereWork.M434.Rigidity
import Mathlib.RingTheory.RootsOfUnity.Complex
open Real BigOperators
namespace Sphere.M434Fourier
open Sphere.Tasks

noncomputable def reg (i : Fin 5) := (i.val:ℝ)*(2*π/5)

theorem reg_modes (k : ℕ) (hk : k.Coprime 5) : C reg k=0 ∧ S reg k=0 := by
  let w : ℂ := 2*(π:ℂ)*Complex.I*((k:ℂ)/5)
  have hp : IsPrimitiveRoot (Complex.exp w) 5 :=
    Complex.isPrimitiveRoot_exp_of_coprime k 5 (by norm_num) hk
  have hz := hp.geom_sum_eq_zero (by decide : 1 < 5)
  rw [←Fin.sum_univ_eq_sum_range] at hz
  have hh : (∑ i : Fin 5, Complex.exp ((↑((k:ℝ)*reg i):ℂ)*Complex.I))=0 := by
    convert hz using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←Complex.exp_nat_mul]
    congr 1
    unfold reg w
    push_cast
    ring
  constructor
  · have h := congrArg Complex.re hh
    simpa only [Complex.re_sum,Complex.exp_ofReal_mul_I_re,Complex.zero_re,C] using h
  · have h := congrArg Complex.im hh
    simpa only [Complex.im_sum,Complex.exp_ofReal_mul_I_im,Complex.zero_im,S] using h

theorem reg_M (k : ℕ) (hk : k.Coprime 5) : M reg k=0 := by
  simp [M,(reg_modes k hk).1,(reg_modes k hk).2]

theorem reg_contact {i j : Fin 5} (h : i < j) : cos (reg i-reg j)=far ∨ cos (reg i-reg j)=near := by
  let n := j.val-i.val
  have hn : 1≤n := by dsimp [n];omega
  have hn' : n≤4 := by dsimp [n];omega
  have he : cos (reg i-reg j) = cos (n*(2*π/5)) := by
    rw [←cos_neg]
    congr 1
    dsimp [reg,n]
    rw [Nat.cast_sub (show i.val≤j.val by omega)]
    ring
  rw [he]
  have h1 : cos (2*π/5)=near := by
    rw [M434Geometry.cos_two_pi_div_five]
    unfold pentCos near;ring
  have h2 : cos (4*π/5)=far := by
    rw [M434Geometry.cos_four_pi_div_five]
    unfold pentFar far;ring
  interval_cases n
  · right;simpa using h1
  · left;norm_num;convert h2 using 2 <;> ring
  · left
    rw [show ((3:ℕ):ℝ)*(2*π/5)=2*π-4*π/5 by push_cast;ring,cos_two_pi_sub,h2]
  · right
    rw [show ((4:ℕ):ℝ)*(2*π/5)=2*π-2*π/5 by push_cast;ring,cos_two_pi_sub,h1]

theorem reg_energy (s c a b d : ℝ)
    (h : ∀ t,cubicAt (expPot s) far near (cos t)=c+2*(a*cos t+b*cos (2*t)+d*cos (3*t))) :
    circleEnergy (expPot s) reg=refValue c a b d := by
  have hh : circleEnergy (expPot s) reg=circleEnergy (cubicAt (expPot s) far near) reg := by
    unfold circleEnergy edges
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    exact (cubic_contact _ (reg_contact (Finset.mem_filter.mp hj).2)).symm
  rw [hh,interp _ _ _ _ _ _ h]
  have H1 := reg_M 1 (by decide)
  have H2 := reg_M 2 (by decide)
  have H3 := reg_M 3 (by decide)
  norm_num at H1 H2 H3
  simp [H1,H2,H3]

end Sphere.M434Fourier
