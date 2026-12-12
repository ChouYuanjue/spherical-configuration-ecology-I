import SphereTasks.Finals
import SphereTasks.Part1C

namespace Sphere.Proofs
open Sphere.Tasks MeasureTheory

private theorem exactDim {n d : ℕ} {G : Set (E → E)} {L : List ℕ}
    (h : Row n G L d) : TypeDim n G L d := by
  obtain ⟨hu, U, _, _, he, _⟩ := h
  exact le_antisymm hu (he.ge.trans (dimH_mono Set.inter_subset_right))

theorem verifiedM113 (hM901 : M901) (hM111 : M111) (hM112 : M112) : M113 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,_⟩ := hM901
  exact ⟨exactDim a, exactDim b, exactDim e, exactDim d, exactDim c,
    hM111.1, exactDim f, exactDim g, exactDim h, exactDim k, exactDim i,
    hM112.1, exactDim j, hM111.2.1, hM111.2.2, hM112.2⟩

end Sphere.Proofs
