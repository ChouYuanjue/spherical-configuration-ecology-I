import SphereWork.M581.ArcEnergy

namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks Filter Module
open scoped Topology BigOperators RealInnerProductSpace

noncomputable section

private def cubePairs : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p => p.1.val < 4 ∧ 4 ≤ p.2.val ∧ cubeTag p.1 p.2 ≠ 0

private theorem cube_pair_inner (i j : Fin 8) (hi : i.val < 4) (hj : 4 ≤ j.val)
    (ht : cubeTag i j ≠ 0) : ⟪cubeRep i,cubeRep j⟫ = 1/3 := by
  obtain ⟨h₁,h₂⟩ := cross_signs i j hi hj ht
  have he : cubeSigns i 0*cubeSigns j 0 + cubeSigns i 1*cubeSigns j 1 +
      cubeSigns i 2*cubeSigns j 2 = 1 := by
    rw [h₁,h₂]
    split_ifs <;> norm_num
  unfold cubeRep
  dsimp only
  rw [real_inner_smul_left,real_inner_smul_right]
  rw [show ⟪xyz (cubeSigns i 0) (cubeSigns i 1) (cubeSigns i 2),
      xyz (cubeSigns j 0) (cubeSigns j 1) (cubeSigns j 2)⟫ = (1:ℝ) by
    rw [innerCoords,Fin.sum_univ_three]
    exact he]
  rw [mul_one,div_mul_div_comm,mul_one,← sq,Real.sq_sqrt (by norm_num)]

set_option maxHeartbeats 600000 in
theorem cube_active_all {X : Points 8} {q : ℝ} (h : allCubeContacts X q)
    (hn : (activeAt X q).ncard = 12) : (↑cubePairs : Set _) = activeAt X q := by
  have hh : (↑cubePairs : Set (Fin 8 × Fin 8)) ⊆ activeAt X q := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj,ht⟩ := (Finset.mem_filter.mp hij).2
    exact ⟨show i.val < j.val from lt_of_lt_of_le (show i.val < 4 from hi) (show 4 ≤ j.val from hj),h.2 i j (cube_pair_inner i j hi hj ht)⟩
  apply Set.eq_of_subset_of_ncard_le hh
  rw [Set.ncard_coe_finset,hn]
  decide

theorem persist_contacts {X Y : Points 8} {q : ℝ} (hq : q < 1/3) (hx : UnitPoints X)
    (hX : allCubeContacts X q) (hY : allCubeContacts Y q)
    (hn : (activeAt X q).ncard = 12) (i j : Fin 8)
    (he : ⟪X i,X j⟫ = q) : ⟪Y i,Y j⟫ = q := by
  have hup (a b : Fin 8) (hab : a < b) (hg : ⟪X a,X b⟫ = q) : ⟪Y a,Y b⟫ = q := by
    have hm : (a,b) ∈ activeAt X q := ⟨hab,hg⟩
    rw [← cube_active_all hX hn] at hm
    obtain ⟨ha,hb,ht⟩ := (Finset.mem_filter.mp hm).2
    exact hY.2 _ _ (cube_pair_inner a b ha hb ht)
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact hup i j hl he
  · rw [real_inner_self_eq_norm_sq,hx i,one_pow] at he
    linarith
  · rw [real_inner_comm] at he ⊢
    exact hup j i hl he

def goodArc (X : Points 8) (q : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ γ : ℝ → Points 8, γ 0 = X ∧ ContDiffAt ℝ 2 γ 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), UnitPoints (γ t) ∧ Centered (γ t) ∧
      ∀ i j, ⟪X i,X j⟫ = q → ⟪γ t i,γ t j⟫ = q) ∧
    0 < iteratedDeriv 2 (fun t => Energy (dot f) (γ t)) 0

theorem arc_at {ε q : ℝ} (hs : 0 < atomScale ε) (hl : (8:ℝ)/25 < q) (hu : q < 1/3)
    {γ : ℝ → Points 8} (hc : ContDiffAt ℝ 2 γ 0)
    (ha : AsZ (γ 0) q) (hn : (activeAt (γ 0) q).ncard = 12)
    (hne : ∀ᶠ t in 𝓝 (0 : ℝ), centerCap q (γ t) ∧ allCubeContacts (γ t) q)
    (hp : 0 < iteratedDeriv 2 (fun t => Energy (dot (thresholdPot (atomScale ε))) (γ t)) 0)
    {X : Points 8} (hX : AsZ X q) : goodArc X q (leftAtom ε) := by
  obtain ⟨Q,σ,hQ⟩ := carry_between hl hu hX ha
  let Γ := fun t => carry Q σ (γ t)
  refine ⟨Γ,hQ,carry_smooth Q σ hc,?_,?_⟩
  · obtain ⟨h₀,hC⟩ := hne.self_of_nhds
    filter_upwards [hne] with t ht
    refine ⟨carry_unit Q σ ht.1.1.2,carry_center Q σ ht.1.2.1,?_⟩
    intro i j he
    rw [← hQ,carry_inner] at he
    unfold Γ
    rw [carry_inner]
    exact persist_contacts hu h₀.1.2 hC ht.2 hn _ _ he
  · refine hp.trans_eq (same_second (c:=atomOffset (atomScale ε)) ?_)
    filter_upwards [hne] with t ht
    unfold Γ
    rw [energy_carry,energy_threshold hs ht.1.1.2 ht.1.2.1]

end
end Sphere.Proofs.M581Work
