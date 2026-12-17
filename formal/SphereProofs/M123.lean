import SphereTasks.Part1B
import SphereWork.M123.Harmonics

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM123 : M123 := by
  intro l
  obtain ⟨Y, hY⟩ := Sphere.Work.M123.harmonic_basis l
  exact ⟨Y, hY, Sphere.Work.M123.energy_identity l Y hY⟩

end Sphere.Proofs
