import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part5
import SphereWork.M506.Winner
import SphereWork.M506.Patch

namespace Sphere.Proofs
open Sphere.Tasks M506Work Filter
open scoped Topology

theorem verifiedM506 (hM501 : M501) (hM502 : M502) (hM125 : M125) (hM129 : M129) (hM204 : M204) (hM203 : M203) (hM128 : M128) : M506 := by
  classical
  intro n k r f hn hf A hne hfinite hall ε he
  let : Finite A := hfinite.to_subtype
  let : Nonempty A := hne.to_subtype
  obtain ⟨g,hg,eq⟩ := extend hf
  -- Only the potential below one is specified. Work on the closed space
  -- with the canonical extension, indexing branches by the original shapes.
  have reps (i : A) : ∃ X : Points n, Minimum (dot f) X ∧ i.val = shape X := by
    obtain ⟨X,_,hx,h⟩ := i.property
    exact ⟨X,hx,h⟩
  choose X hx using reps
  have hmin (i : A) : Minimum (dot g) (X i) := (min_iff eq).mp (hx i).1
  have hcover (Y : Points n) (hy : Minimum (dot g) Y) : ∃ i : A, shape (X i) = shape Y := by
    let i : A := ⟨shape Y,Y,hy.1,(min_iff eq).mpr hy,rfl⟩
    exact ⟨i,(hx i).2.symm⟩
  -- All branches have their own rank witnesses before any winner is selected.
  have allBranches (i : A) :
      ∃ b : Branch (X i) (n*n) r, ∀ᶠ w in 𝓝 0, b.Ready g ε w := by
    obtain ⟨hd,hr⟩ := hall (X i) (hx i).1
    have hR := hM128 n hn (X i) (realizes_of_finite (finite_of_spectrum_minimum hf (hx i).1))
    exact prepare hM501 hM502 hM125 hM129 hg.smooth (hmin i) hR
      (nondeg (hx i).1.1 eq hd) hr le_rfl he
  choose b hb using allBranches
  obtain ⟨i,w,hw⟩ := winner hM203 hM204 hn hg X hmin hcover b hb
  obtain ⟨p,U,h⟩ := patch hg.finite (hmin i).1 hw
  exact ⟨X i,p,U,(hx i).1,h⟩

end Sphere.Proofs
