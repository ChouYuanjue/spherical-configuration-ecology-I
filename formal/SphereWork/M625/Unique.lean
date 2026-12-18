import SphereWork.M625.Gap
import SphereWork.M625.Orbit
import SphereWork.M625.Cardinality

/-!
# Exhaustion of the invariant fibre

The twenty actions give twenty critical coordinates because every
minimizing stable coordinate is forced, and the 21 distinct edge values
detect every change in the labelling.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


theorem fibre_count (hi : M611) {r : ℝ} (hr : 0 < r) :
    {y | pentInvariant y = pentInvariant (r • axis)}.ncard = 20 := by
  have hp : 0 < (r^2)^5 := by positivity
  rw [zero_phase hi,hi.2.2 _ _ (by positivity) (by simpa using hp.le),
    abs_zero,ite_eq_right hp.ne]

variable {L c δ : ℝ} {q z : Plane} {W : Family} {P : Profile}

theorem exhaust (d : Region L c W P δ) (hq : ‖q‖ < δ) (hz : ‖z‖ < δ)
    (hg : stationary P q z) (hc : (InnerValues (chart (solution W q z))).ncard = 21)
    (ha : CopiesIn δ (solution W q z))
    (hf : {y | pentInvariant y = pentInvariant z}.ncard = 20) :
    ∀ x : Slice, ‖x‖ < δ → lifted L c q x ≤ lifted L c q (solution W q z) →
      shape (chart x) = shape (chart (solution W q z)) := by
  let X := chart (solution W q z)
  unfold CopiesIn at ha
  choose Q y hsize he using ha
  have hu (a : OrbitLabel) : pentInvariant (y a).1 = pentInvariant z ∧
      y a = solution W q (y a).1 := by
    refine d.rigidity hq hz hg (hsize a) ?_
    change Energy (dot (potential L c q)) (chart (y a)) ≤ Energy (dot (potential L c q)) X
    rw [he a,diagonalAction_energy]
  let u := fun a => (y a).1
  have hj : Function.Injective u := by
    intro a b hab
    have hy : y a = y b := (hu a).2.trans ((congrArg (solution W q) hab).trans (hu b).2.symm)
    have he' : diagonalAction (Q a) (index a) X = diagonalAction (Q b) (index b) X :=
      (he a).symm.trans ((congrArg chart hy).trans (he b))
    exact index_injective (label_rigid hc he')
  let F := {y | pentInvariant y = pentInvariant z}
  have hs : range u ⊆ F := by
    rintro _ ⟨a,rfl⟩
    exact (hu a).1
  have n : F.ncard = 20 := hf
  have hall : range u = F := by
    refine eq_of_subset_of_ncard_le hs ?_ (finite_of_ncard_pos (by rw [n]; decide))
    rw [n,ncard_range_of_injective hj,Nat.card_eq_fintype_card]
    simp [OrbitLabel]
  intro x hx hx'
  obtain ⟨hF,hx''⟩ := d.rigidity hq hz hg hx hx'
  have hm : x.1 ∈ range u := hall.symm ▸ (show x.1 ∈ F from hF)
  obtain ⟨a,ha⟩ := hm
  have hxy : x = y a := hx''.trans ((congrArg (solution W q) ha.symm).trans (hu a).2.symm)
  rw [hxy,he a,action_shape]

theorem unique (d : Region L c W P δ) (hq : ‖q‖ < δ) (hz : ‖z‖ < δ)
    (hg : stationary P q z) (hc : (InnerValues (chart (solution W q z))).ncard = 21)
    (ha : CopiesIn δ (solution W q z))
    (hf : {y | pentInvariant y = pentInvariant z}.ncard = 20)
    (hcfg : Configuration (chart (solution W q z)))
    (hl : Located L c δ (q,chart (solution W q z))) :
    UniqueMin (potential L c q) (chart (solution W q z)) := by
  let X := chart (solution W q z)
  let f := potential L c q
  have hs (Y : V) (hY : Configuration Y) (he : Energy (dot f) Y ≤ Energy (dot f) X) :
      shape Y = shape X := by
    obtain ⟨x,hx,hxy⟩ := hl Y hY he
    exact hxy.trans (exhaust d hq hz hg hc ha hf x hx ((same_energy f hxy).ge.trans he))
  refine ⟨⟨hcfg,fun Y hY => ?_⟩,fun Y hY => hs Y hY.1 (hY.2 _ hcfg)⟩
  rcases le_total (Energy (dot f) X) (Energy (dot f) Y) with h | h
  · exact h
  exact (same_energy f (hs Y hY h)).ge

end
end Sphere.Proofs.M625
