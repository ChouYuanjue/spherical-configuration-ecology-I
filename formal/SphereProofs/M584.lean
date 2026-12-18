import SphereTasks.Part1B
import SphereTasks.Part5
import SphereWork.M584.Span
import SphereWork.M584.Global
import SphereWork.M584.Spectrum

namespace Sphere.Proofs
open Sphere.Tasks M584Work Filter
open scoped Topology

theorem verifiedM584 (hM122 : M122) (hM124 : M124) (hM501 : M501) (hM514 : M514) (hM582 : M582) (hM583 : M583) : M584 := by
  -- The exact smooth factorization and the fixed-penalty argument give
  -- the two estimates directly, including the moving normal spaces.
  suffices M124 → M514 → M584 from this hM124 hM514
  intro _ _
  unfold M582 at hM582
  unfold M583 at hM583
  unfold M584
  filter_upwards [hM582,hM583,self_mem_nhdsWithin] with ε h₂ h₃ he
  change 0 < ε at he
  let s := ε^((7:ℝ)/4)
  have sp : 0 < s := Real.rpow_pos_of_pos he _
  -- Freeze one representative before taking the large-H limit.
  obtain ⟨_,X₀,Z,hZ,_,c₀,_⟩ := (h₂ 1 zero_lt_one).exists
  obtain ⟨tZ,d,hd,rank⟩ := h₃ Z hZ
  obtain ⟨r,hr,span⟩ := rank_radius (z_spans hZ)
  filter_upwards [h₂ (min d r) (lt_min hd hr),separate_collisions he c₀.1,
    eventually_gt_atTop s] with H hex hcol sh
  obtain ⟨X,W,hW,near,cx,tx⟩ := hex
  rw [← same_shape hZ hW tZ] at near
  have rx := span X (near.trans_le (min_le_right _ _))
  have cr := near.trans_le (min_le_left _ _)
  have rank' : ∀ᶠ Y in 𝓝 X, Configuration Y → HasType Y D2d [4,4] → EdgeRank Y 2 := by
    have c : Continuous (fun Y : Points 8 => dist (shape Y) (shape Z)) :=
      shape_lipschitz.continuous.dist continuous_const
    filter_upwards [(c.tendsto X).eventually (gt_mem_nhds cr)] with Y hY
    exact fun cy ty => rank Y cy ty hY
  have no : NoCollision (centeredDouble ε H) X :=
    fun Y cy bad => (cx.2.2.1 X₀ c₀.1 c₀.2.1).1.trans_lt (hcol Y cy bad)
  filter_upwards [release hM122 hM501 (double_reg ε H) cx no rx tx rank', small_rate sp]
    with B hB b
  exact ⟨b.1,b.2.1,b.2.2,sh,spectrum he (sp.trans sh) b.1,hB⟩

end Sphere.Proofs
