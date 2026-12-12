import SphereTasks.Finals
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereTasks.Part6

namespace Sphere.Proofs
open Sphere.Tasks MeasureTheory

theorem verifiedM901
    (hM103 : M103) (hM106 : M106) (hM107 : M107) (hM108 : M108) (hM109 : M109) (hM532 : M532) (hM533 : M533) (hM552 : M552) (hM553 : M553) (hM554 : M554) (hM555 : M555) (hM568 : M568) (hM585 : M585) (hM607 : M607) (hM620 : M620) (hM627 : M627) : M901 := by
  have h7 : dimH (Shapes (fun _ : Points 7 => True)) ≤ 11 := by
    have b := hM103 7 (by decide)
    norm_num at b
    exact b
  have sub : Shapes (fun X : Points 7 => HasType X C1 [1,1,1,1,1,1,1]) ⊆
      Shapes (fun _ : Points 7 => True) := shapes_mono (fun _ _ _ => trivial)
  have hc : UpperDim 7 C1 [1,1,1,1,1,1,1] 11 := (dimH_mono sub).trans h7
  exact ⟨⟨hM106.2.1, hM607.2⟩, ⟨hM109.1, hM532⟩, ⟨hM107.1, hM533⟩,
    ⟨hM107.2.1, hM620⟩, ⟨hM108.1, hM568⟩, ⟨hc, hM627⟩,
    ⟨hM109.2, hM552⟩, ⟨hM108.2.2.1, hM553⟩, ⟨hM108.2.1, hM554⟩,
    ⟨hM107.2.2.1, hM555⟩, ⟨hM108.2.2.2.1, hM585⟩, hM106.2.2⟩

end Sphere.Proofs
