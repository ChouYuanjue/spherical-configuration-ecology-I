import SphereWork.M434.Plane
import SphereWork.M434.Regular

namespace Sphere.M434Count
open Sphere.Tasks Sphere.M434Plane Sphere.M434Fourier Real
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem split (f : ℝ → ℝ) (Y : Points 7) :
    Energy (dot f) Y = f ⟪Y 0,Y 1⟫ +
      (∑ i : Fin 5, (f ⟪Y 0,Y (eqIndex i)⟫ + f ⟪Y 1,Y (eqIndex i)⟫)) +
      edges (fun i j => f ⟪Y (eqIndex i),Y (eqIndex j)⟫) := by
  unfold Energy dot edges
  simp only [Finset.sum_filter,Fin.sum_univ_seven,Fin.sum_univ_five]
  norm_num [eqIndex,Fin.lt_def,-Fin.val_fin_lt] <;> ring

theorem reg_eqpoint (i : Fin 5) : bipyramid (eqIndex i) = xyz (cos (reg i)) (sin (reg i)) 0 := by
  simp [eqIndex,bipyramid,polar,reg,show i.val+2 ≠ 1 by omega]

theorem bip (s : ℝ) : Energy (dot (expPot s)) bipyramid =
    exp (-s)+10+circleEnergy (expPot s) reg := by
  rw [split]
  have inner_xyz (x y z a b c : ℝ) :
      ⟪xyz x y z,xyz a b c⟫=x*a+y*b+z*c := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp [xyz,RCLike.inner_apply]
    ring
  have a : bipyramid 0=xyz 0 0 1 := by simp [bipyramid]
  have b : bipyramid 1=xyz 0 0 (-1) := by simp [bipyramid]
  unfold circleEnergy
  simp only [a,b,reg_eqpoint,inner_xyz,mul_zero,zero_mul,mul_neg,mul_one,neg_zero,zero_add,
    add_zero,one_mul,expPot,Real.exp_zero,cos_sub]
  norm_num

theorem eqIndex_surj (k : Fin 7) (h0 : k ≠ 0) (h1 : k ≠ 1) : ∃ i : Fin 5,eqIndex i=k := by
  refine ⟨⟨k.val-2,by omega⟩,Fin.ext ?_⟩
  change k.val-2+2=k.val
  have : k.val ≠ 0 := by intro h;exact h0 (Fin.ext h)
  have : k.val ≠ 1 := by intro h;exact h1 (Fin.ext h)
  omega

theorem neardata {u : ℝ} (h : u=far ∨ u=near) : u=pentCos ∨ u=pentFar := by
  rcases h with rfl|rfl
  · right; unfold far pentFar;ring
  · left; unfold near pentCos;ring

theorem lower_inner {Y : Points 7} (hy : Configuration Y) (i j : Fin 7) : -1 ≤ ⟪Y i,Y j⟫ := by
  have h := abs_real_inner_le_norm (Y i) (Y j)
  rw [hy.2 i,hy.2 j,one_mul,abs_le] at h
  exact h.1

theorem sum_model (s k r : ℝ) (θ : Fin 5 → ℝ) :
    (∑ i,2*(1+s*(r*cos (θ i))+k*(r*cos (θ i))^2)) =
      10+2*s*r*C θ 1+k*r^2*(5+C θ 2) := by
  have hi (i : Fin 5) : 2*(1+s*(r*cos (θ i))+k*(r*cos (θ i))^2)=
      2+(2*s*r)*cos (θ i)+k*r^2*(1+cos (2*θ i)) := by rw [cos_two_mul];ring
  simp only [hi,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,C,one_mul]
  ring

end
end Sphere.M434Count
