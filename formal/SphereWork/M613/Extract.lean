import SphereWork.M613.Coeff
import SphereWork.M613.Poly
import SphereWork.M613.Jet
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere.Tasks Filter
open scoped BigOperators Topology

theorem nonnegFourth {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hlo : ∀ n < 4, coeff f n = 0) (hh : ∀ᶠ r in 𝓝 (0 : ℝ), 0 ≤ f r) :
    0 ≤ coeff f 4 := by
  obtain ⟨T,hT,h⟩ := hf.exists_eq_sum_add_pow_mul 5
  have e (r : ℝ) : f r = r^4*(coeff f 4 + r*T r) := by
    rw [h r]
    have H (i : ℕ) : (r^i/(i.factorial : ℝ)) • iteratedDeriv i f 0 = coeff f i*r^i := by
      rw [smul_eq_mul,coeff]; ring
    simp only [H,Finset.sum_range_succ,show coeff f 0=0 from hlo 0 (by decide),
      show coeff f 1=0 from hlo 1 (by decide),show coeff f 2=0 from hlo 2 (by decide),
      show coeff f 3=0 from hlo 3 (by decide),zero_mul,add_zero,zero_add,smul_eq_mul]
    ring
  by_contra! hn
  have hc : ContinuousAt (fun r : ℝ => coeff f 4+r*T r) 0 :=
    continuousAt_const.add (continuousAt_id.mul hT.continuousAt)
  have hN : Set.Iio (0:ℝ) ∈ 𝓝 (coeff f 4) := Iio_mem_nhds hn
  have hc0 : Tendsto (fun r : ℝ => coeff f 4+r*T r) (𝓝 0) (𝓝 (coeff f 4)) := by
    simpa only [ContinuousAt,zero_mul,add_zero] using hc
  have H : ∀ᶠ r in 𝓝 (0 : ℝ), coeff f 4+r*T r < 0 := hc0 hN
  have H' : ∀ᶠ r in 𝓝[Set.Ioi (0:ℝ)] 0, 0 ≤ f r ∧ coeff f 4+r*T r < 0 ∧ 0 < r := by
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,H.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r ha hb hc
    exact ⟨ha,hb,hc⟩
  obtain ⟨r,hr,hr',hpos⟩ := H'.exists
  rw [e] at hr
  exact (not_lt_of_ge hr) (mul_neg_of_pos_of_neg (pow_pos hpos 4) hr')

theorem squareCoeff (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) :
    coeff (fun r => f (r^2)) 4 = coeff f 2 := by
  obtain ⟨T,hT,e⟩ := hf.exists_eq_sum_add_pow_mul 3
  let q (n : ℕ) := if n=0 then coeff f 0 else if n=2 then coeff f 1 else
    if n=4 then coeff f 2 else 0
  let sq : ℝ → ℝ := fun r => r^2
  have hSq : AnalyticAt ℝ sq 0 := analyticAt_id.pow 2
  have hTs' : AnalyticAt ℝ (T ∘ sq) 0 :=
    AnalyticAt.comp_of_eq (g := T) (f := sq) hT hSq (by norm_num [sq])
  have hTs : AnalyticAt ℝ (fun r : ℝ => T (r^2)) 0 := hTs'
  have ht : ContDiffAt ℝ 4 (fun r => r*T (r^2)) 0 :=
    contDiffAt_id.mul hTs.contDiffAt
  have H : sameJet (fun r => f (r^2)) (evaluate4 q) := by
    refine ⟨fun r => r*T (r^2),ht,Eventually.of_forall ?_⟩
    intro r
    change f (r^2) = evaluate4 q r + r^5*(r*T (r^2))
    rw [e (r^2)]
    norm_num [evaluate4,Finset.sum_range_succ,q,smul_eq_mul,coeff,Nat.factorial] <;> ring
  rw [sameJet_coeff H (evaluate4_smooth q) 4 (by decide),evaluate4_coeff q 4 (by decide)]
  simp [q]

def invariantRay (r : ℝ) : ℝ × ℝ := (r^2,r^10)
def radialRay (r : ℝ) : ℝ × ℝ := (r^2,0)

theorem invariantRay_analytic : AnalyticAt ℝ invariantRay 0 :=
  (analyticAt_id.pow 2).prod (analyticAt_id.pow 10)

theorem radialRay_analytic : AnalyticAt ℝ radialRay 0 :=
  (analyticAt_id.pow 2).prod analyticAt_const

private theorem pathComponent {g : ℝ → ℝ × ℝ} (hg : AnalyticAt ℝ g 0)
    (A : (ℝ × ℝ) →L[ℝ] ℝ) (n : ℕ) :
    A (iteratedDeriv n g 0) = iteratedDeriv n (fun r => A (g r)) 0 := by
  have H := lineJet hg n (1:ℝ)
  have hA : AnalyticAt ℝ (A ∘ g) 0 := (A.analyticAt _).comp hg
  have H' := lineJet hA n (1:ℝ)
  rw [jetOut hg] at H'
  have H0 : iteratedDeriv n g 0 = jet g n 1 := by simpa using H
  have H1 : iteratedDeriv n (fun r => A (g r)) 0 = A (jet g n 1) := by
    simpa [Function.comp_apply] using H'
  exact (congrArg A H0).trans H1.symm

private theorem pathsMatch (n : ℕ) (hn : n≤4) :
    iteratedDeriv n invariantRay 0 = iteratedDeriv n radialRay 0 := by
  apply Prod.ext
  · change ContinuousLinearMap.fst ℝ ℝ ℝ (iteratedDeriv n invariantRay 0) =
      ContinuousLinearMap.fst ℝ ℝ ℝ (iteratedDeriv n radialRay 0)
    rw [pathComponent invariantRay_analytic,pathComponent radialRay_analytic]
    rfl
  · change ContinuousLinearMap.snd ℝ ℝ ℝ (iteratedDeriv n invariantRay 0) =
      ContinuousLinearMap.snd ℝ ℝ ℝ (iteratedDeriv n radialRay 0)
    rw [pathComponent invariantRay_analytic,pathComponent radialRay_analytic]
    change iteratedDeriv n (fun r : ℝ => r^10) 0 = iteratedDeriv n (fun _ : ℝ => 0) 0
    interval_cases n <;> norm_num [iteratedDeriv_pow, Nat.descFactorial]

theorem radialReadout (P : ℝ × ℝ → ℝ) (hP : AnalyticAt ℝ P 0) :
    coeff (fun r => P (r^2,r^10)) 4 = radialDer P 2 / 2 := by
  let g : ℝ → ℝ := fun t => P (t,0)
  let lin : ℝ → ℝ × ℝ := fun t => (t,0)
  have hl : AnalyticAt ℝ lin 0 := analyticAt_id.prod analyticAt_const
  have hg' : AnalyticAt ℝ (P ∘ lin) 0 :=
    AnalyticAt.comp_of_eq (g := P) (f := lin) hP hl rfl
  have hg : AnalyticAt ℝ g 0 := hg'
  have hf : ContDiffAt ℝ 4 P (invariantRay 0) := by
    rw [show invariantRay 0 = 0 by simp [invariantRay]]
    exact hP.contDiffAt
  have hr : ContDiffAt ℝ 4 P (radialRay 0) := by
    rw [show radialRay 0 = 0 by simp [radialRay]]
    exact hP.contDiffAt
  have e : iteratedDeriv 4 (P ∘ invariantRay) 0 =
      iteratedDeriv 4 (P ∘ radialRay) 0 := by
    rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hf invariantRay_analytic.contDiffAt (by norm_num),
        iteratedDeriv_vcomp_eq_sum_orderedFinpartition hr radialRay_analytic.contDiffAt (by norm_num)]
    rw [show invariantRay 0 = 0 by simp [invariantRay], show radialRay 0 = 0 by simp [radialRay]]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    funext j
    exact pathsMatch _ (c.partSize_le j)
  change coeff (P ∘ invariantRay) 4 = _
  have H : coeff (P ∘ invariantRay) 4 = coeff (P ∘ radialRay) 4 := by unfold coeff; rw [e]
  rw [H]
  change coeff (fun r => g (r^2)) 4 = _
  rw [squareCoeff g hg]
  norm_num [coeff,g,radialDer,Nat.factorial]

end Sphere.Proofs.M613Work
