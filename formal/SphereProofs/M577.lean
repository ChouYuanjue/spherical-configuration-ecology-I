import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part5
import SphereWork.M577.AtZero
import SphereWork.M577.Curvature

namespace Sphere.Proofs
open Sphere.Tasks M577Work Filter
open scoped Topology

private lemma M577Work.exponent_zero {s : ℝ → ℝ} (hs : smallPath s) :
    Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have he : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have sq : Tendsto (fun ε => s ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have c := hs.2.mul (he.pow 3)
    rw [zero_mul] at c
    refine c.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hp
    exact div_mul_cancel₀ _ (pow_ne_zero 3 (show 0 < ε from hp).ne')
  have root := sq.sqrt
  rw [Real.sqrt_zero] at root
  exact root.congr' (hs.1.mono fun _ h => Real.sqrt_sq h)

theorem verifiedM577 (hM124 : M124) (hM351 : M351) (hM575 : M575) (hM576 : M576) : M577 := by
  -- The curve and its zero-angle model are constructed directly, independently
  -- of the location or existence of minimizers.
  clear hM351 hM575 hM576
  intro s hs
  obtain ⟨B⟩ := branch_exists
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp (B.positive_near hM124)
  refine ⟨r,hr,?_⟩
  have he : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hx : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using he.sqrt
  have hz := hx.prodMk_nhds ((exponent_zero hs).prodMk_nhds hs.2)
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp hz _ hr] with ε hp ht
  change 0 < ε at hp
  let x := Real.sqrt ε
  have xp : 0 < x := Real.sqrt_pos.mpr hp
  have x2 : x^2 = ε := Real.sq_sqrt hp.le
  have q : cap x = 1/3 - ε := by rw [cap,x2]
  have good (θ : ℝ) (hθ : θ ∈ Set.Ioo (-r) r) : B.Good (x,θ) (s ε) := by
    have close : dist ((x,θ),s ε,s ε ^ 2 / ε ^ 3) (0 : Param × ℝ × ℝ) < r := by
      simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff,Real.dist_eq,sub_zero] at ht ⊢
      exact ⟨⟨ht.1,abs_lt.mpr hθ⟩,ht.2⟩
    apply near close xp
    change s ε ^ 2 / ε ^ 3 * x^6 = s ε ^ 2
    rw [show x^6 = (x^2)^3 by ring,x2,div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
  dsimp only
  rw [← q]
  refine ⟨fun θ => B.curve (x,θ),?_,B.at_zero xp (good 0 ⟨neg_lt_zero.mpr hr,hr⟩).2.1,?_⟩
  · intro θ hθ
    exact (slice_smooth (good θ hθ).1).contDiffWithinAt
  · intro θ hθ
    obtain ⟨_,pair,wpos,curv⟩ := good θ hθ
    exact ⟨pair.feasible,pair.contacts,⟨x * Real.sqrt (B.w (x,θ)),
      mul_pos xp (Real.sqrt_pos.mpr wpos),B.curve_direction _ pair⟩,curv⟩

end Sphere.Proofs
