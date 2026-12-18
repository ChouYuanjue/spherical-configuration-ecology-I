import SphereTasks.Part1B
import SphereTasks.Part5
import SphereWork.M581.ArcPositivity

namespace Sphere.Proofs
open Sphere Sphere.Tasks M581Work Filter
open scoped Topology

/- At a double four-point orbit the two horizontal weights agree. The
   explicit velocity realizes both logarithms, and the force is radial
   even before restricting to centered variations. The positive angular
   second derivative then tests the only nonrotational direction in the kernel. -/
theorem verifiedM581 (hM125 : M125) (hM576 : M576) (hM577 : M577) (hM580 : M580) :
    M581 := by
  obtain ⟨r,hr,hcurve⟩ := hM577 atomScale atomScale_small
  have hI : Set.Ioo (-r) r ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) hr
  unfold M581
  unfold M580 at hM580
  filter_upwards [eventual_small_ratio,hcurve,hM580] with ε hsmall hγ hrank
  obtain ⟨hε,he,hs,hm⟩ := hsmall
  let q : ℝ := 1/3-ε
  have hlo : (8:ℝ)/25 < q := by unfold q; linarith
  have hhi : q < 1/3 := by unfold q; linarith
  obtain ⟨γ,hc,ha,hall⟩ := hγ
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), centerCap q (γ t) ∧ allCubeContacts (γ t) q := by
    filter_upwards [hI] with t ht
    exact ⟨(hall t ht).1,(hall t ht).2.1⟩
  have hp := (hall 0 (mem_of_mem_nhds hI)).2.2.2
  have hn := (hrank (γ 0) ha).1
  change ∀ X, AsZ X q → centeredPositive X q (leftAtom ε)
  intro X hX
  have harc := arc_at hs hlo hhi (hc.contDiffAt hI) ha hn hnear hp hX
  exact positive_at hε he hs hm rfl hX (hrank X hX).1 (hrank X hX).2 harc

end Sphere.Proofs
