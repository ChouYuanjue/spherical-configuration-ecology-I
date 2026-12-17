import SphereWork.M560.Alignment
import SphereWork.M560.Limits
import SphereWork.M560.Weights

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
namespace Sphere.Work.M560
open Sphere Sphere.Tasks

def slopeM (s p η t : ℝ) := gR p t + η * (s * expPot s t)
def curveM (s p η t : ℝ) := (1+p)*(1-t)^(-p-2) + η * (s^2 * expPot s t)
lemma mixed_deriv (s η : ℝ) {p t : ℝ} (hp : 0≤p) (ht:t<1) :
    HasDerivAt (mixed s p η) (slopeM s p η t) t := by
  have he : HasDerivAt (expPot s) (s*expPot s t) t := by
    unfold expPot; convert (((hasDerivAt_id' t).const_mul s).exp) using 1 <;> ring
  exact (rieszNormal_hasDerivAt hp ht).add (he.const_mul η)

lemma slopeM_deriv (s p η t : ℝ) (ht:t<1) :
    HasDerivAt (slopeM s p η) (curveM s p η t) t := by
  have hsub : HasDerivAt (fun x : ℝ => 1-x) (-1) t := (hasDerivAt_id' t).const_sub 1
  have h := hsub.rpow_const (p:=-p-1) (Or.inl (sub_pos.mpr ht).ne')
  have he : HasDerivAt (expPot s) (s*expPot s t) t := by
    unfold expPot; convert (((hasDerivAt_id' t).const_mul s).exp) using 1 <;> ring
  have ea : curveM s p η t =
      (-1)*(-p-1)*(1-t)^((-p-1)-1) + η*(s*(s*expPot s t)) := by
    unfold curveM; rw [show -p-1-1 = -p-2 by ring]; ring
  rw [ea]
  exact h.add ((he.const_mul s).const_mul η)

lemma mixed_second (s η : ℝ) {p t : ℝ} (hp : 0≤p) (ht:t<1) :
    iteratedDeriv 2 (mixed s p η) t = curveM s p η t := by
  have eq : deriv (mixed s p η) =ᶠ[𝓝 t] slopeM s p η := by
    filter_upwards [Iio_mem_nhds ht] with x hx using (mixed_deriv s η hp hx).deriv
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,eq.deriv_eq]
  exact (slopeM_deriv s p η t ht).deriv

lemma mixed_smooth (s p η : ℝ) : ContDiffOn ℝ 2 (mixed s p η) (Set.Iio 1) := by
  intro t ht
  have hpos : 0<1-t := sub_pos.mpr ht
  apply ContDiffAt.contDiffWithinAt
  unfold mixed expPot rieszNormal
  split_ifs <;> fun_prop (disch := first | positivity | exact hpos.ne' | exact hpos)

lemma rem2_sample {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Iio 1))
    {a b : ℝ} (ha:a<1) (hb:b<1) :
    ∃ t ∈ uIcc a b, rem2 f a b = iteratedDeriv 2 f t / 2 := by
  by_cases h : a=b
  · subst b; exact ⟨a,left_mem_uIcc, rem2_self f a⟩
  have sub : uIcc a b ⊆ Iio 1 := by
    intro x hx; exact lt_of_le_of_lt hx.2 (max_lt ha hb)
  obtain ⟨x,hx,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) h (hf.mono sub)
  have hd : DifferentiableAt ℝ f a :=
    (hf.contDiffAt (Iio_mem_nhds ha)).differentiableAt (by norm_num)
  have hu : UniqueDiffWithinAt ℝ (uIcc a b) a := uniqueDiffOn_uIcc h _ left_mem_uIcc
  have ht : taylorWithinEval f 1 (uIcc a b) a b = f a+(b-a)*deriv f a := by
    rw [show (1:ℕ)=0+1 by decide,taylorWithinEval_succ,taylor_within_zero_eval]
    simp [iteratedDerivWithin_one, hd.derivWithin hu,smul_eq_mul]
  rw [ht] at he
  norm_num at he
  refine ⟨x,⟨hx.1.le,hx.2.le⟩,?_⟩
  have hE := rem2_eq f a b
  apply (mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm h))))
  linear_combination he - hE
end Sphere.Work.M560
