import SphereTasks.Part8C
import Mathlib.Analysis.Analytic.Uniqueness

namespace Sphere.Proofs
open Sphere.Tasks Set

theorem verifiedM851 : M851 := by
  classical
  intro n m U Y f h
  obtain ⟨hu, hc, _, ha⟩ := h
  have an (e : ChordIndex n) : AnalyticOnNhd ℝ (fun a => gramEdges (Y a) e) U := by
    intro a haU
    have hy := (ha a haU).1
    exact ((innerSL ℝ).analyticAt_bilinear _).comp <|
      (analyticAt_pi_iff.mp hy e.val.1).prod (analyticAt_pi_iff.mp hy e.val.2)
  let F (p : ChordIndex n × ChordIndex n) :
      Set U := if EqOn (fun a => gramEdges (Y a) p.1) (fun a => gramEdges (Y a) p.2) U
      then univ else {a | gramEdges (Y a.val) p.1 ≠ gramEdges (Y a.val) p.2}
  have ho : ∀ p, IsOpen (F p) := by
    intro p
    unfold F
    split
    · exact isOpen_univ
    · exact isOpen_ne_fun (an p.1).continuousOn.domRestrict (an p.2).continuousOn.domRestrict
  have hd : ∀ p, Dense (F p) := by
    intro p
    unfold F
    split
    · exact dense_univ
    · rename_i hn
      rw [dense_iff_inter_open]
      intro V hv hV
      by_contra hempty
      obtain ⟨a, hav⟩ := hV
      apply hn
      refine (an p.1).eqOn_of_preconnected_of_eventuallyEq (an p.2) hc a.property ?_
      filter_upwards [(hu.isOpenMap_subtype_val V hv).mem_nhds (mem_image_of_mem _ hav)] with b hb
      obtain ⟨c, hcv, rfl⟩ := hb
      by_contra hne
      exact hempty ⟨c, hcv, hne⟩
  let S : Set U := ⋂ p, F p
  have hs : IsOpen S := isOpen_iInter_of_finite ho
  have ds : Dense S := by
    rw [show S = ⋂₀ range F by simp [S]]
    exact (finite_range F).dense_sInter (by rintro _ ⟨p, rfl⟩; exact ho p)
      (by rintro _ ⟨p, rfl⟩; exact hd p)
  have he : Subtype.val '' S = {a | stableGrouping U Y a} := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b.property, ?_⟩
      intro e g heg
      have hm := mem_iInter.mp hb (e, g)
      unfold F at hm
      split at hm
      · assumption
      · exact (hm heg).elim
    · intro ha
      refine ⟨⟨a, ha.1⟩, mem_iInter.mpr ?_, rfl⟩
      intro ⟨e,g⟩
      unfold F
      split
      · trivial
      · rename_i hn
        exact fun heg => hn (ha.2 e g heg)
  rw [← he]
  exact ⟨hu.isOpenMap_subtype_val S hs, fun a haU => closure_subtype.mp (ds ⟨a, haU⟩)⟩

end Sphere.Proofs
