import SphereTasks.Part2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter
open scoped Topology

namespace Sphere.Proofs
open Sphere.Tasks

namespace M218Aux

/-- Remove one leftmost index, keeping a strict lower bound on the initial slope.
    At repeated nodes we split the surplus over the tangent slope. -/
lemma interpolate {k : ℕ} (t : Fin k → ℝ) (g d : ℝ → ℝ)
    (hsec : ∀ x y : ℝ, x < y → y < 1 →
      ∃ b, d x < b ∧ b < d y ∧ g y = g x + b*(y-x))
    (S : Finset (Fin k)) (x : ℝ) (hx : x < 1) (ht : ∀ i ∈ S, x ≤ t i ∧ t i < 1) :
    ∃ (b : ℝ) (p : Fin k → ℝ), d x < b ∧ (∀ i ∈ S, 0 < p i) ∧
      ∀ i ∈ S, g (t i) = g x + b*(t i-x) + ∑ j ∈ S, p j * max 0 (t i-t j) := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨d x+1,fun _ => 1,by linarith,by simp,by simp⟩
    obtain ⟨j,hj,hmin⟩ := S.exists_min_image t hne
    obtain ⟨B,q,hB,hq,heq⟩ := ih (S.erase j) (Finset.erase_ssubset hj) (t j) (ht j hj).2
      (fun i hi => ⟨hmin i (Finset.mem_of_mem_erase hi),(ht i (Finset.mem_of_mem_erase hi)).2⟩)
    obtain ⟨b,hb,hb',hstep⟩ : ∃ b, d x < b ∧ b < B ∧ g (t j) = g x + b*(t j-x) := by
      rcases (ht j hj).1.eq_or_lt with h|h
      · subst x
        exact ⟨(B+d (t j))/2,by linarith,by linarith,by ring⟩
      · obtain ⟨b,h₁,h₂,h₃⟩ := hsec x _ h (ht j hj).2
        exact ⟨b,h₁,h₂.trans hB,h₃⟩
    let p := fun i => if i = j then B-b else q i
    refine ⟨b,p,hb,?_,?_⟩
    · intro i hi
      by_cases e : i = j
      · simpa [p,e] using sub_pos.mpr hb'
      · simpa [p,e] using hq i (Finset.mem_erase.mpr ⟨e,hi⟩)
    intro i hi
    have hold : g (t i) = g (t j) + B*(t i-t j) +
        ∑ a ∈ S.erase j, q a * max 0 (t i-t a) := by
      by_cases e : i = j
      · subst i
        have hz : (∑ a ∈ S.erase j, q a * max 0 (t j-t a)) = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          rw [max_eq_left (sub_nonpos.mpr (hmin a (Finset.mem_of_mem_erase ha))),mul_zero]
        simp [hz]
      · exact heq i (Finset.mem_erase.mpr ⟨e,hi⟩)
    have hsum : (∑ a ∈ S.erase j, p a * max 0 (t i-t a)) =
        ∑ a ∈ S.erase j, q a * max 0 (t i-t a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [p,(Finset.mem_erase.mp ha).1]
    rw [← Finset.sum_erase_add _ _ hj,hsum,show p j = B-b by simp [p],
      max_eq_right (sub_nonneg.mpr (hmin i hi)),hold,hstep]
    ring

lemma secant {g d : ℝ → ℝ} (hd : ∀ x < 1, HasDerivAt g (d x) x)
    (hmono : StrictMonoOn d (Set.Iio 1)) (x y : ℝ) (h : x < y) (hy : y < 1) :
    ∃ b, d x < b ∧ b < d y ∧ g y = g x + b*(y-x) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope g d h
    (fun t ht => (hd t (ht.2.trans_lt hy)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (ht.2.trans hy))
  refine ⟨d z,hmono (h.trans hy) (hz.2.trans hy) hz.1,hmono (hz.2.trans hy) hy hz.2,?_⟩
  rw [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp he]
  ring

end M218Aux

open M218Aux

theorem verifiedM218 (hM201 : M201) (hM202 : M202) : M218 := by
  intro f hf k t ht
  obtain ⟨μ,c,hμ,hfμ⟩ := (hM201 f).mp hf
  let g := deriv (Laplace μ)
  let d := deriv g
  have he (x : ℝ) (hx : x < 1) : deriv f x = g x := by
    have h : f =ᶠ[𝓝 x] fun y => c + Laplace μ y :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => hfμ y hy
    rw [h.deriv_eq,deriv_const_add]
  have hd (x : ℝ) (hx : x < 1) : HasDerivAt g (d x) x := by
    have h := (hM202 μ hμ 1 x hx).1
    rw [iteratedDeriv_one] at h
    exact h.hasDerivAt
  have hd' (x : ℝ) (hx : x < 1) : DifferentiableAt ℝ d x := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (hM202 μ hμ 2 x hx).1
  have hmono : StrictMonoOn d (Set.Iio 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Iio _)
    · intro x hx
      exact (hd' x hx).continuousAt.continuousWithinAt
    · intro x hx
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
        (hM202 μ hμ 3 x (interior_subset hx)).2.2
  have h1 : (-1 : ℝ) < 1 := by norm_num
  have hg : 0 < g (-1) := by
    simpa only [iteratedDeriv_one] using (hM202 μ hμ 1 _ h1).2.2
  have hdp : 0 < d (-1) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (hM202 μ hμ 2 _ h1).2.2
  obtain ⟨b,p,hb,hp,h⟩ := interpolate t g d (secant hd hmono) Finset.univ (-1) h1 (fun i _ => ht i)
  refine ⟨g (-1),b,p,hg,hdp.trans hb,fun i => hp i (Finset.mem_univ _),?_⟩
  intro i
  rw [he _ (ht i).2,h i (Finset.mem_univ _),sub_neg_eq_add,add_comm (t i) 1]

end Sphere.Proofs
