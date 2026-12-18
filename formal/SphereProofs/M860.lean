import SphereTasks.Part8C
import SphereWork.M860.Pencil

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM860 (hM856 : M856) (hM857 : M857) (hM858 : M858) (hM859 : M859) (hM852 : M852) (hM855 : M855) : M860 := by
  intro X hx hp he
  by_contra! h
  have hsmall : (repeatedEdges X).ncard ≤ 10 := by omega
  have hc := hM858 X hx hp he
  obtain ⟨ht,hd⟩ := M860.family_size hM857 hM859 hM852 hM855 hx hp he hc hsmall
  have hr : M860.RankTwo X := fun _ hm hn => M860.family_rank hM855 hM856 hx hp he ht hm hn
  exact M860.too_many_edges hM855 hx hc hsmall hr hd

end Sphere.Proofs
