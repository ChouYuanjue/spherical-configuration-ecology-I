import SphereTasks.Part5
import SphereWork.M582.Atom
import SphereWork.M582.Span
import SphereWork.M582.Recover

namespace Sphere.Proofs
open Sphere.Tasks M582Work Filter
open scoped Topology

theorem verifiedM582 (hM501 : M501) (hM507 : M507) (hM512 : M512) (hM578 : M578) (hM580 : M580) (hM581 : M581) (hM583 : M583) : M582 := by
  -- M581 already supplies the kernel test for M512, for any contact rank.
  suffices M580 → M582 from this hM580
  intro _
  unfold M582
  unfold M581 at hM581
  unfold M583 at hM583
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hM578 rate rate_small,hM581,hM583,he] with ε hmin hp ht pos
  intro r hr
  obtain ⟨⟨Z,m⟩,z,unique⟩ := hmin
  have hz := (z Z).mp m
  have cap := capped_of_min pos (by linarith : 1/3-ε < 1) m (unique Z · m)
  have p := recover hM501 hM507 hM512 cap (z_spans hz) (ht Z hz).1
    (atom_reg ε) (hp Z hz) hr
  filter_upwards [p] with H h
  obtain ⟨X,d,c,t⟩ := h
  exact ⟨X,Z,hz,d,c,t⟩

end Sphere.Proofs
