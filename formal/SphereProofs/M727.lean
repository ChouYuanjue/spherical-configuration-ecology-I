import SphereWork.M727.Separated

namespace Sphere.Proofs
open Sphere.Tasks M727Geometry M727Data

theorem verifiedM727 (hM411 : M411) (hM415 : M415) : M727 := by
  intro X w hr hm htwo
  have hx : Configuration X := by obtain ⟨_,_,h⟩ := hr;exact h.1
  have hI := (hM411 8 (Or.inr rfl) X hr).2.1
  obtain ⟨hmax,_,hfront⟩ := hM415.2 X hr
  obtain ⟨Q,hQ⟩ := normalize w hm.1
  have hscale : (0.530 : ℝ) = 0.53 := by norm_num
  rw [hscale] at hmax
  obtain ⟨L,A,p,q,hpq,ha,hab,hzero,hlat,hapart,hC⟩ :=
    profile hx hm hQ htwo hmax hfront
  let c : M727Data.Cycle (cloud X Q) := ⟨L,A,cyclic_of_interior hI hC ha hab,
    (fun i hi => ⟨(hlat i hi).1,(hlat i hi).2.le⟩),hapart,hC⟩
  obtain ⟨c',h'|h'⟩ := canonical c hpq hzero
  · obtain ⟨R,σ,hR,hY⟩ := adj hQ hx c' h'
    exact ⟨R,σ,hR,Or.inl hY⟩
  · obtain ⟨R,σ,hR,hY⟩ := sep hQ hx c' h'
    exact ⟨R,σ,hR,Or.inr hY⟩
end Sphere.Proofs
