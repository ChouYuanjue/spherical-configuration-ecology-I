import SphereTasks.Part1A
import SphereTasks.Part5
import SphereTasks.Part6

namespace Sphere.Proofs
open Sphere.Tasks MeasureTheory

theorem verifiedM627 (hM626 : M626) (hM505 : M505) (hM103 : M103) : M627 := by
  obtain ⟨f, X, k, hspec, _, hmin, hreg, htype, _, hrank⟩ := hM626
  have hdim : dimH (Shapes (fun _ : Points 7 => True)) ≤ 11 := by
    have bound := hM103 7 (by decide)
    norm_num at bound
    exact bound
  have hsub : Shapes (fun Y : Points 7 => HasType Y C1 [1,1,1,1,1,1,1]) ⊆
      Shapes (fun _ : Points 7 => True) := by
    rintro K ⟨Y, hY, _, hK⟩
    exact ⟨Y, hY, trivial, hK⟩
  exact hM505 7 k 11 f X C1 [1,1,1,1,1,1,1] (Or.inl rfl)
    hspec ⟨hmin, hreg⟩ htype hrank ((dimH_mono hsub).trans hdim)

end Sphere.Proofs
