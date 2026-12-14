import SphereTasks.Part2

open scoped BigOperators RealInnerProductSpace
open Set Sphere Sphere.Tasks

namespace Sphere.Proofs

private lemma energy_mix {n : ℕ} (X : Points n) (a b w : ℝ) :
    Energy (dot (fun t => (1-w)*expPot a t+w*expPot b t)) X =
      (1-w)*Energy (dot (expPot a)) X + w*Energy (dot (expPot b)) X := by
  classical
  simp only [Energy, dot, Finset.mul_sum, Finset.sum_add_distrib]

theorem verifiedM216 (hM203 : M203) : M216 := by
  classical
  intro n X a b hX ha hb
  let E : ℝ → Points n → ℝ := fun w Y => Energy (dot (fun t => (1-w)*expPot a t+w*expPot b t)) Y
  have hE (w : ℝ) (Y : Points n) : E w Y =
      (1-w)*Energy (dot (expPot a)) Y + w*Energy (dot (expPot b)) Y := energy_mix Y a b w
  have hcont (Y : Points n) : Continuous (fun w => E w Y) := by
    simp_rw [hE]
    fun_prop
  let S : Set ℝ := {w | w ∈ Icc (0:ℝ) 1 ∧ Minimum (dot (fun t => (1-w)*expPot a t+w*expPot b t)) X}
  have hS : S = Icc (0:ℝ) 1 ∩ ⋂ Y : Points n, ⋂ (_ : Configuration Y), {w | E w X ≤ E w Y} := by
    ext w
    simp only [S, mem_setOf_eq, mem_inter_iff, mem_iInter]
    simp only [Minimum, hX, true_and]
    rfl
  have hclosed : IsClosed S := by
    rw [hS]
    exact isClosed_Icc.inter (isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_le (hcont X) (hcont Y))
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed (by intro x hx; exact hx.1)
  have hconv : Convex ℝ S := by
    intro p hp q hq u v hu hv huv
    have hp' := hp.2.2
    have hq' := hq.2.2
    constructor
    · have hc := (convex_Icc (0:ℝ) 1) hp.1 hq.1 hu hv huv
      simpa only [smul_eq_mul] using hc
    · constructor
      · exact hX
      · intro Y hY
        change E (u*p+v*q) X ≤ E (u*p+v*q) Y
        have hpY := hp' Y hY
        have hqY := hq' Y hY
        change E p X ≤ E p Y at hpY
        change E q X ≤ E q Y at hqY
        rw [hE, hE] at hpY hqY
        rw [hE, hE]
        nlinarith [mul_nonneg hu (sub_nonneg.mpr hpY), mul_nonneg hv (sub_nonneg.mpr hqY), congrArg (fun t : ℝ => t * Energy (dot (expPot a)) X) huv, congrArg (fun t : ℝ => t * Energy (dot (expPot a)) Y) huv]
  constructor
  · by_cases hn : S.Nonempty
    · obtain ⟨l, hl, hlmin⟩ := hcomp.exists_isMinOn hn continuous_id.continuousOn
      obtain ⟨u, hu, humax⟩ := hcomp.exists_isMaxOn hn continuous_id.continuousOn
      right
      refine ⟨l,u,hlmin hu, ?_⟩
      ext x
      constructor
      · intro hx
        exact ⟨hlmin hx, humax hx⟩
      · intro hx
        exact (convex_iff_ordConnected.mp hconv).out hl hu hx
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hn
  · intro Y p hp q hq w hw hY
    have hYP := hp.2.2 Y hY.1
    have hYQ := hq.2.2 Y hY.1
    have hmid := hY.2 X hX
    change E p X ≤ E p Y at hYP
    change E q X ≤ E q Y at hYQ
    change E ((1-w)*p+w*q) Y ≤ E ((1-w)*p+w*q) X at hmid
    have hweighted : (1-w)*(E p Y-E p X)+w*(E q Y-E q X) ≤ 0 := by
      simp only [hE] at hmid ⊢
      nlinarith
    have hpEq : E p Y = E p X := by
      by_contra hn
      have ht : 0 < E p Y-E p X := sub_pos.mpr (lt_of_le_of_ne hYP (Ne.symm hn))
      have hpos := mul_pos (sub_pos.mpr hw.2) ht
      have hnon := mul_nonneg (le_of_lt hw.1) (sub_nonneg.mpr hYQ)
      linarith
    have hqEq : E q Y = E q X := by
      by_contra hn
      have ht : 0 < E q Y-E q X := sub_pos.mpr (lt_of_le_of_ne hYQ (Ne.symm hn))
      have hpos := mul_pos hw.1 ht
      have hnon := mul_nonneg (le_of_lt (sub_pos.mpr hw.2)) (sub_nonneg.mpr hYP)
      linarith
    constructor <;> constructor
    · exact hY.1
    · intro Z hZ
      have hPX := hp.2.2 Z hZ
      change E p X ≤ E p Z at hPX
      change E p Y ≤ E p Z
      linarith
    · exact hY.1
    · intro Z hZ
      have hQX := hq.2.2 Z hZ
      change E q X ≤ E q Z at hQX
      change E q Y ≤ E q Z
      linarith

end Sphere.Proofs
