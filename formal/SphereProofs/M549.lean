import SphereTasks.Part5
import SphereWork.M549.Tune
import SphereWork.M549.Continuation

namespace Sphere.Proofs
open Sphere.Tasks
open M549Work Filter

/-- For a moving spectrum the localization estimates must be uniform.
The proof repeats the half-turn reduction with the parameter included,
then takes the strict constrained minimum through to the finite penalty. -/
theorem verifiedM549 (hM507 : M507) (hM509 : M509) (hM512 : M512) (hM519 : M519)
    (hM534 : M534) (hM535 : M535) (hM536 : M536) (hM537 : M537) (hM546 : M546)
    (hM547 : M547) (hM548 : M548) : M549 := by
  intro f ℓ c hc hf ab h
  obtain ⟨P,e,r⟩ := Spectrum.family_exists hM535 hM536 hM546 hM547 ℓ hf
  have a : P.a = ab.1 := by rw [Family.a,e]
  have b : P.b = ab.2 := by rw [Family.b,e]
  have s : P.strict := by rwa [Family.strict,a,b]
  refine ⟨P.g,r,?_⟩
  have u := Family.continue_phase hM507 hM509 hM512 hM519 hM534 hM535 hM548 s hc
  rw [a,b] at u
  filter_upwards [P.tuned.filter_mono nhdsWithin_le_nhds,
    P.spectrum.filter_mono nhdsWithin_le_nhds,u] with δ t k v
  exact ⟨t,k,v⟩

end Sphere.Proofs
