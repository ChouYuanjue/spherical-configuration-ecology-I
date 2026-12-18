import SphereWork.M722.Small
import SphereWork.M722.Large
import SphereWork.M722.Antiprism

namespace Sphere.Proofs
open Sphere.Tasks
open Sphere.Work.M722
open scoped BigOperators

theorem verifiedM722 : M722 := by
  intro a b u v x y z hc
  let X := fourFixed a b u v x y z
  let t := edgeVals a b u v x y z
  obtain ⟨ilo,_,hilo⟩ := Finset.univ.exists_min_image t Finset.univ_nonempty
  obtain ⟨ihi,_,hihi⟩ := Finset.univ.exists_max_image t Finset.univ_nonempty
  have hr := to_radiusData hc
  have ha := radius_unit hr.aBox
  have hb := radius_unit hr.bBox
  have hu := radius_unit hr.uBox
  have hv := radius_unit hr.vBox
  have hbox (i : Fin 12) : t ilo ≤ t i ∧ t i ≤ t ihi :=
    ⟨hilo i (Finset.mem_univ _),hihi i (Finset.mem_univ _)⟩
  have hd := angle_data hr hc.2.1 hc.2.2.1 hc.2.2.2.1 hbox
  have hs := shifts hr hd
  have hp := radial_data hr hs
  change fourSmall a b u v x y z ∨
    ∀ (n : ℕ) (h : ℝ), 64 ≤ n → 0.282 ≤ h → h ≤ max 0.282 (innerHeight X) →
      shiftSum (antiprism h) n < shiftSum X n
  by_cases hsmall : t ihi-t ilo < 0.1*(a-b)^2
  · exact Or.inl (small_spread hr hd hs hp hsmall)
  · right
    intro n h hn hl hh
    let H := heightLin a b u v x y z
    have hH : 0.298 ≤ H := heightLin_lower hr hd
    have hm : H ≤ edgeAverage t+(t ihi-t ilo)/50 :=
      large_spread hr hd hs hp (le_of_not_gt hsmall)
    have hInner : innerHeight X ≤ H := innerHeight_le_heightLin a b u v x y z ha hb hu hv
    have hhH : h ≤ H := hh.trans (max_le (by linarith) hInner)
    have hhU : h ≤ 1/3 := hh.trans (max_le (by norm_num) (by
      unfold innerHeight
      have h := Real.sqrt_nonneg ((‖∑ i, X i‖^2+frameError X)/96)
      linarith))
    have h₁ := antiprism_upper hn hl hhU hhH hH
    have h₂ := edge_power t ilo ihi (le_trans (by decide : 3 ≤ 64) hn)
      (by linarith : 0 < 1+H) (edgeVals_nonnegative a b u v x y z ha hb hu hv) hm
    exact h₁.trans (h₂.trans_le (edgeVals_sum_le a b u v x y z ha hb hu hv n))

end Sphere.Proofs
