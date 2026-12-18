import SphereWork.M618.Moment
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped RealInnerProductSpace
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Module

variable {X : Points 7} {F : Frame X}

private theorem kernel_fixed (a : Axis F) (hc : Configuration X)
    (v : LinearMap.ker (constraints a)) : fixedSlice X (liftV F v.val) := by
  have hk : constraints a v.val = 0 := v.property
  have ht (i : Fin 3) : ⟪X (F.σ (pick i)), v.val i⟫ = 0 :=
    congrFun (congrArg Prod.fst hk) i
  have hz : ∑ i, a.area (v.val i) (X (F.σ (pick i))) = 0 := congrArg Prod.snd hk
  have flip (i : Fin 7) : liftV F v.val (F.σ (flip7 i)) = F.R (liftV F v.val (F.σ i)) := by
    rw [liftV_apply,liftV_apply]
    fin_cases i <;> simp [flip7,F.invol]
  apply a.fixed hc _ flip
  constructor
  · have pair (i : Fin 3) :
        ⟪X (F.σ (flip7 (pick i))), F.R (v.val i)⟫ = 0 := by
      rw [← F.acts,F.R.inner_map_map,ht]
    intro j
    obtain ⟨i,rfl⟩ := F.σ.surjective j
    rw [liftV_apply]
    fin_cases i
    · exact ht 0
    · exact pair 0
    · simp
    · exact ht 1
    · exact ht 2
    · exact pair 2
    · exact pair 1
  · rintro w ⟨A,ha,hw⟩
    let t := fun i => ⟪liftV F v.val (F.σ i),w (F.σ i)⟫
    have pair (i : Fin 3) : t (pick i) + t (flip7 (pick i)) =
        2 * ⟪a.b0,A a.b1⟫ * a.area (v.val i) (X (F.σ (pick i))) := by
      have e : liftV F v.val (F.σ (pick i)) = v.val i := by
        rw [liftV_apply]; fin_cases i <;> rfl
      unfold t
      rw [flip,e,hw,hw,← F.acts,a.pair ha]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => pair i)
    rw [← Finset.mul_sum,hz,mul_zero] at hsum
    rw [← Equiv.sum_comp F.σ (fun i => ⟪liftV F v.val i,w i⟫)]
    change ∑ i, t i = 0
    have h2 : t 2 = 0 := by simp [t,liftV_apply]
    rw [Fin.sum_univ_three] at hsum
    change t 0 + t 1 + (t 3 + t 6) + (t 4 + t 5) = 0 at hsum
    simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one]
    change t 0 + (t 1 + (t 2 + (t 3 + (t 4 + (t 5 + (t 6 + 0)))))) = 0
    linear_combination hsum + h2

theorem Frame.rank (F : Frame X) (hc : Configuration X) (ht : HasType X C2 [1,2,2,2])
    (hs : Function.Injective (values X F.σ)) (hM503 : M503) : EdgeRank X 5 := by
  obtain ⟨a⟩ := F.axis hc ht
  let L := constraints a
  have dim : 5 ≤ finrank ℝ (LinearMap.ker L) := by
    have h := L.finrank_range_add_finrank_ker
    have hu := Submodule.finrank_le (LinearMap.range L)
    simp [Triple,E,finrank_pi_fintype] at h hu
    exact Nat.le_of_add_le_add_left (a := 4) (calc
      4 + 5 = finrank ℝ (LinearMap.range L) + finrank ℝ (LinearMap.ker L) := h.symm
      _ ≤ _ := Nat.add_le_add_right hu _)
  let K := LinearMap.ker L
  let b := finBasis ℝ K
  let ι := Fin.castLEEmb dim
  have hli := (b.linearIndependent.comp ι ι.injective).map' K.subtype
    (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  exact (hM503 7 X hc (a.full F hc)).1 (F.grouped hs) 5 _
    (fun i => kernel_fixed a hc (b (ι i)))
    (hli.map' (liftV F) (LinearMap.ker_eq_bot.mpr (liftV_inj F)))

theorem Frame.conclusion (F : Frame X) (hc : Configuration X) (ht : HasType X C2 [1,2,2,2])
    (hs : Function.Injective (values X F.σ)) (hM503 : M503) :
    (InnerValues X).ncard = 12 ∧ EdgeRank X 5 :=
  ⟨F.count hs,F.rank hc ht hs hM503⟩

end Sphere.Proofs.M618Work
