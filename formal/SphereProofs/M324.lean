import SphereTasks.Part3
import SphereWork.M324.Ordering
import SphereWork.M324.PairData
import SphereWork.M324.Reference

namespace Sphere.Proofs
open Sphere.Tasks

/- We cover all six graph types at once. A matching on six vertices and
an edge to the seventh give the same four lower bounds in every case.
No exclusion based on an unrecorded upper bound or an open endpoint is
required. The cubic certificate controls a sum over the 21 labelled edges. -/

open M324Work

theorem verifiedM324 (hM321 : M321) (hM302 : M302) (hM320 : M320) : M324 := by
  intro X hx hm
  have hw := make_moments hM302 hM320 hx hm
  obtain ⟨p,hp⟩ := cover (make_links hM321 hx hm) hw
  have hy : Moments (relabel (negTable X) p) := hw.relabel p
  have hc := pair_certificate hy hp
  have edge (i j : Vertex) (hij : i < j) :
      |dGram X (p i) (p j) - dGram reference7 (refPerm i) (refPerm j)| ≤ 1/400 := by
    obtain ⟨r,hr,ha⟩ := ref_close hM320 i j hij
    have hb := near_target hy hc i j r hr
    simp only [relabel, negTable, p.injective.eq_iff, hij.ne, ite_false] at hb
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  have all_edges (i j : Vertex) :
      |dGram X (p i) (p j) - dGram reference7 (refPerm i) (refPerm j)| ≤ 1/400 := by
    rcases lt_trichotomy i j with h | h | h
    · exact edge i j h
    · subst j
      rw [gram_self hx.1, gram_self hM320.1.2]
      norm_num
    · simpa only [dGram, real_inner_comm (X (p j)), real_inner_comm (reference7 (refPerm j))]
        using edge j i h
  refine ⟨refPerm.symm.trans p, ?_⟩
  intro i j
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
    all_edges (refPerm.symm i) (refPerm.symm j)

end Sphere.Proofs
