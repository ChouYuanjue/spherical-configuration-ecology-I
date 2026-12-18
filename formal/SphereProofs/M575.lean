import SphereTasks.Part3
import SphereTasks.Part5
import SphereWork.M575.Orient
import SphereWork.M575.Limit

namespace Sphere.Proofs
open Sphere.Tasks M575Work Filter
open scoped Topology

theorem verifiedM575 (hM353 : M353) (hM569 : M569) (hM573 : M573) (hM574 : M574) : M575 := by
  -- The Heron defect controls the squared differences directly, so a
  -- separate a priori bound on cubeD from M573 is unnecessary.
  clear hM573
  intro s hs η hη
  obtain ⟨δ,hδ,reg⟩ := regular_near
  obtain ⟨t,tp,ts,tt,close⟩ := uniform hM353 hη
  let r := min δ t
  have rp : 0 < r := lt_min hδ tp
  have rt : r ≤ t := min_le_right _ _
  filter_upwards [hM569 s hs t tp,hM574 s hs r rp,self_mem_nhdsWithin,
    (eventually_lt_nhds tp).filter_mono nhdsWithin_le_nhds] with ε hm hh he et
  change 0 < ε at he
  intro X hx
  obtain ⟨Y,xy,ny,dy,ay⟩ := hh X hx
  have ry := reg (ny.2.trans_le (min_le_left _ _))
  obtain ⟨Z,yz,rz,nz,dz,az,ap,dp⟩ := orient Y ε ry ny
  have eq := xy.trans yz
  obtain ⟨u,c,m⟩ := transfer eq hx.1.1.2 hx.1.2.2
  have d : offset Z < t * ε := dz.trans_lt (dy.trans_le (mul_le_mul_of_nonneg_right rt he.le))
  have a : |radius (scaledA ε Z) - 6| < t := by
    rw [az,radius]
    simp only [scaledA_val]
    exact ay.trans_le rt
  have e : Estimates Z ε t :=
    ⟨he,et,tt,rz,u,c,m.trans_le (hm.2 X hx).1,d.le,a,ap,dp⟩
  exact ⟨Z,eq,⟨nz.1,nz.2.trans (rt.trans_lt ts)⟩,
    d.trans (mul_lt_mul_of_pos_right ts he),close Z ε e⟩

end Sphere.Proofs
