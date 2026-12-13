import SphereTasks.Part2
import SphereTasks.Part8AB
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Topology

namespace M801Aux

private lemma simplex_sum_zero {d : ℕ} (hd : 2 ≤ d) {A : Fin (d + 1) → VecD d}
    (hA : SimplexAt A) : (∑ i, A i) = 0 := by
  let S : VecD d := ∑ i : Fin (d + 1), A i
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSS : ⟪S, S⟫ = 0 := by
    dsimp [S]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_sum, ← Finset.add_sum_erase Finset.univ (fun j => ⟪A i, A j⟫) (Finset.mem_univ i)]
    have hdiag : ⟪A i, A i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hA.1 i]
      ring
    have hoff :
        ∑ j ∈ Finset.univ.erase i, ⟪A i, A j⟫ =
          ∑ _j ∈ Finset.univ.erase i, (-1 / (d : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      exact hA.2 i j (Finset.ne_of_mem_erase hj).symm
    rw [hdiag, hoff, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
    have hcard : ((d + 1 - 1 : ℕ) : ℝ) = (d : ℝ) := by simp
    rw [hcard]
    field_simp [hd_ne]
    ring
  rw [real_inner_self_eq_norm_sq] at hSS
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hSS)

private lemma simplex_linear_rel {d : ℕ} (hd : 2 ≤ d) {A : Fin (d + 1) → VecD d}
    (hA : SimplexAt A) (w : Fin (d + 1) → ℝ) (hw : (∑ i, w i • A i) = 0) :
    ∀ i j : Fin (d + 1), w i = w j := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  let W := ∑ m : Fin (d + 1), w m
  have hval (k : Fin (d + 1)) : w k = W / ((d : ℝ) + 1) := by
    have hk0 : ⟪∑ i, w i • A i, A k⟫ = 0 := by rw [hw, inner_zero_left]
    rw [sum_inner] at hk0
    simp_rw [real_inner_smul_left] at hk0
    rw [← Finset.add_sum_erase Finset.univ (fun i => w i * ⟪A i, A k⟫) (Finset.mem_univ k)] at hk0
    have hdiag : w k * ⟪A k, A k⟫ = w k := by
      rw [real_inner_self_eq_norm_sq, hA.1 k]
      ring
    have hoff :
        ∑ i ∈ Finset.univ.erase k, w i * ⟪A i, A k⟫ =
          (-1 / (d : ℝ)) * (W - w k) := by
      have hcon :
          ∑ i ∈ Finset.univ.erase k, w i * ⟪A i, A k⟫ =
            ∑ i ∈ Finset.univ.erase k, (-1 / (d : ℝ)) * w i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hA.2 i k (Finset.ne_of_mem_erase hi)]
        ring
      rw [hcon, ← Finset.mul_sum]
      have hsub : ∑ i ∈ Finset.univ.erase k, w i = W - w k := by
        have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ k)
        dsimp [W]
        linarith
      rw [hsub]
    rw [hdiag, hoff] at hk0
    have hmul : ((d : ℝ) + 1) * w k = W := by
      have hk1 : (d : ℝ) * (w k + -1 / (d : ℝ) * (W - w k)) = (d : ℝ) * 0 := by rw [hk0]
      field_simp [hd_ne] at hk1
      linarith
    exact (eq_div_iff hd1_ne).mpr (by linarith)
  intro i j
  rw [hval i, hval j]

private lemma simplex_tight_frame {d : ℕ} (hd : 2 ≤ d) {A : Fin (d + 1) → VecD d}
    (hA : SimplexAt A) (v : VecD d) :
    (∑ i, ⟪A i, v⟫ • A i) = (((d : ℝ) + 1) / (d : ℝ)) • v := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hli : LinearIndependent ℝ (fun j : Fin d => A j.succ) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    let w : Fin (d + 1) → ℝ := Fin.cases 0 c
    have hw : (∑ i : Fin (d + 1), w i • A i) = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.cases_zero, Fin.cases_succ, zero_smul, zero_add]
      exact hc
    have hrel := simplex_linear_rel hd hA w hw j.succ 0
    simpa [w] using hrel
  have hspan_sub : Submodule.span ℝ (Set.range (fun j : Fin d => A j.succ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hspan : Submodule.span ℝ (Set.range A) = ⊤ := by
    rw [eq_top_iff, ← hspan_sub]
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.succ, rfl⟩)
  let T : VecD d →ₗ[ℝ] VecD d :=
    { toFun := fun u => ∑ i, ⟪A i, u⟫ • A i
      map_add' := fun u₁ u₂ => by
        simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [real_inner_smul_right, RingHom.id_apply, mul_smul] }
  let S : VecD d →ₗ[ℝ] VecD d := (((d : ℝ) + 1) / (d : ℝ)) • LinearMap.id
  have hTA (k : Fin (d + 1)) : T (A k) = S (A k) := by
    dsimp [T, S]
    rw [← Finset.add_sum_erase Finset.univ (fun i => ⟪A i, A k⟫ • A i) (Finset.mem_univ k)]
    have hdiag : ⟪A k, A k⟫ • A k = A k := by
      rw [real_inner_self_eq_norm_sq, hA.1 k]
      simp
    have hoff :
        ∑ i ∈ Finset.univ.erase k, ⟪A i, A k⟫ • A i = (-1 / (d : ℝ)) • (-A k) := by
      have hcon :
          ∑ i ∈ Finset.univ.erase k, ⟪A i, A k⟫ • A i =
            ∑ i ∈ Finset.univ.erase k, (-1 / (d : ℝ)) • A i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hA.2 i k (Finset.ne_of_mem_erase hi)]
      rw [hcon, ← Finset.smul_sum]
      have hsum_erase : ∑ i ∈ Finset.univ.erase k, A i = -A k := by
        have hadd := Finset.add_sum_erase Finset.univ A (Finset.mem_univ k)
        rw [simplex_sum_zero hd hA] at hadd
        exact eq_neg_of_add_eq_zero_right hadd
      rw [hsum_erase]
    rw [hdiag, hoff, smul_neg]
    have hcoef : (1 : ℝ) - (-1 / (d : ℝ)) = ((d : ℝ) + 1) / (d : ℝ) := by
      field_simp [hd_ne]
      ring
    calc
      A k + -((-1 / (d : ℝ)) • A k) = (1 : ℝ) • A k - (-1 / (d : ℝ)) • A k := by
        rw [one_smul, sub_eq_add_neg]
      _ = ((1 : ℝ) - (-1 / (d : ℝ))) • A k := (sub_smul _ _ _).symm
      _ = (((d : ℝ) + 1) / (d : ℝ)) • A k := by rw [hcoef]
  have hv_mem : v ∈ Submodule.span ℝ (Set.range A) := by
    rw [hspan]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_mem
  · rintro _ ⟨k, rfl⟩
    exact hTA k
  · simp
  · intro u₁ u₂ _ _ hu₁ hu₂
    change T u₁ = S u₁ at hu₁
    change T u₂ = S u₂ at hu₂
    change T (u₁ + u₂) = S (u₁ + u₂)
    rw [map_add, map_add, hu₁, hu₂]
  · intro r u _ hu
    change T u = S u at hu
    change T (r • u) = S (r • u)
    rw [map_smul, map_smul, hu]

private lemma deriv_f_at_most_two {f : ℝ → ℝ} (hf : Spectrum f) (hM201 : M201) (hM202 : M202)
    (α β t₁ t₂ t₃ : ℝ) (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h3 : t₃ < 1)
    (hf1 : deriv f t₁ = α * t₁ + β) (hf2 : deriv f t₂ = α * t₂ + β)
    (hf3 : deriv f t₃ = α * t₃ + β) : False := by
  obtain ⟨μ, c₀, hμ, hf_eq⟩ := (hM201 f).mp hf
  let g₁ : ℝ → ℝ := iteratedDeriv 1 (Laplace μ)
  let g₂ : ℝ → ℝ := iteratedDeriv 2 (Laplace μ)
  let g₃ : ℝ → ℝ := iteratedDeriv 3 (Laplace μ)
  have hderiv_eq (u : ℝ) (hu : u < 1) : deriv f u = g₁ u := by
    have hev : f =ᶠ[𝓝 u] fun t => c₀ + Laplace μ t := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with t ht
      exact hf_eq t ht
    rw [hev.deriv_eq]
    have hd0 : HasDerivAt (Laplace μ) (g₁ u) u := by
      simpa [g₁, iteratedDeriv_zero, iteratedDeriv_one] using (hM202 μ hμ 0 u hu).1.hasDerivAt
    exact (hd0.const_add c₀).deriv
  have hg₁_deriv (u : ℝ) (hu : u < 1) : HasDerivAt g₁ (g₂ u) u := by
    have hd1 := (hM202 μ hμ 1 u hu).1.hasDerivAt
    simpa [g₁, g₂, iteratedDeriv_succ] using hd1
  have hg₂_deriv (u : ℝ) (hu : u < 1) : HasDerivAt g₂ (g₃ u) u := by
    have hd2 := (hM202 μ hμ 2 u hu).1.hasDerivAt
    simpa [g₂, g₃, iteratedDeriv_succ] using hd2
  have hg₃_pos (u : ℝ) (hu : u < 1) : 0 < g₃ u := (hM202 μ hμ 3 u hu).2.2
  have hg₁_1 : g₁ t₁ = α * t₁ + β := by rw [← hderiv_eq t₁ (lt_trans h12 (lt_trans h23 h3)), hf1]
  have hg₁_2 : g₁ t₂ = α * t₂ + β := by rw [← hderiv_eq t₂ (lt_trans h23 h3), hf2]
  have hg₁_3 : g₁ t₃ = α * t₃ + β := by rw [← hderiv_eq t₃ h3, hf3]
  have hcont12 : ContinuousOn g₁ (Set.Icc t₁ t₂) := fun u hu =>
    (hg₁_deriv u (lt_of_le_of_lt hu.2 (lt_trans h23 h3))).continuousAt.continuousWithinAt
  have hder12 : ∀ u ∈ Set.Ioo t₁ t₂, HasDerivAt g₁ (g₂ u) u := fun u hu =>
    hg₁_deriv u (lt_trans hu.2 (lt_trans h23 h3))
  obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope g₁ g₂ h12 hcont12 hder12
  have hcont23 : ContinuousOn g₁ (Set.Icc t₂ t₃) := fun u hu =>
    (hg₁_deriv u (lt_of_le_of_lt hu.2 h3)).continuousAt.continuousWithinAt
  have hder23 : ∀ u ∈ Set.Ioo t₂ t₃, HasDerivAt g₁ (g₂ u) u := fun u hu =>
    hg₁_deriv u (lt_trans hu.2 h3)
  obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope g₁ g₂ h23 hcont23 hder23
  have hξ₁_val : g₂ ξ₁ = α := by
    rw [hsl₁, hg₁_1, hg₁_2]
    have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
    field_simp [hne]
    ring
  have hξ₂_val : g₂ ξ₂ = α := by
    rw [hsl₂, hg₁_2, hg₁_3]
    have hne : t₃ - t₂ ≠ 0 := sub_ne_zero.mpr h23.ne'
    field_simp [hne]
    ring
  have hξ12 : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  have hξ₂_lt : ξ₂ < 1 := hξ₂.2.trans h3
  have hcont_ξ : ContinuousOn g₂ (Set.Icc ξ₁ ξ₂) := fun u hu =>
    (hg₂_deriv u (lt_of_le_of_lt hu.2 hξ₂_lt)).continuousAt.continuousWithinAt
  have hder_ξ : ∀ u ∈ Set.Ioo ξ₁ ξ₂, HasDerivAt g₂ (g₃ u) u := fun u hu =>
    hg₂_deriv u (lt_trans hu.2 hξ₂_lt)
  obtain ⟨η, hη, hsl_η⟩ := exists_hasDerivAt_eq_slope g₂ g₃ hξ12 hcont_ξ hder_ξ
  have hη_zero : g₃ η = 0 := by
    rw [hsl_η, hξ₁_val, hξ₂_val, sub_self, zero_div]
  have hη_pos : 0 < g₃ η := hg₃_pos η (lt_trans hη.2 hξ₂_lt)
  linarith

end M801Aux

theorem verifiedM801 (hM201 : M201) (hM202 : M202) : M801 := by
  intro d A x f hd hA hx hxA hf ⟨c, hc⟩
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let t : Fin (d + 1) → ℝ := fun i => ⟪A i, x⟫
  have ht_lt : ∀ i, t i < 1 := by
    intro i
    have hle : t i ≤ 1 := by
      have habs : |t i| ≤ 1 := by
        simpa [t, hA.1 i, hx] using abs_real_inner_le_norm (A i) x
      exact (le_abs_self (t i)).trans habs
    refine lt_of_le_of_ne hle fun heq => hxA ⟨i, ?_⟩
    have hsq : ‖A i - x‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hA.1 i, hx]
      dsimp [t] at heq
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hsum_t : (∑ i, t i) = 0 := by
    dsimp [t]
    rw [← sum_inner, M801Aux.simplex_sum_zero hd hA, inner_zero_left]
  have hsum_t2 : (∑ i, t i ^ 2) = ((d : ℝ) + 1) / (d : ℝ) := by
    have hframe := M801Aux.simplex_tight_frame hd hA x
    have hinn : ⟪∑ i, t i • A i, x⟫ = ⟪(((d : ℝ) + 1) / (d : ℝ)) • x, x⟫ := by
      dsimp [t]
      rw [hframe]
    rw [sum_inner] at hinn
    simp_rw [real_inner_smul_left] at hinn
    have hlhs : ∑ i, t i * ⟪A i, x⟫ = ∑ i, t i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [t]
      ring
    rw [hlhs, real_inner_self_eq_norm_sq, hx] at hinn
    linarith
  let α : ℝ := c * ((d : ℝ) / ((d : ℝ) + 1))
  have hcomb : (∑ i, (deriv f (t i) - α * t i) • A i) = 0 := by
    have hcx : c • x = ∑ i, (α * t i) • A i := by
      have hx_eq : x = ((d : ℝ) / ((d : ℝ) + 1)) • ∑ i, t i • A i := by
        rw [M801Aux.simplex_tight_frame hd hA x, smul_smul]
        have hmul : ((d : ℝ) / ((d : ℝ) + 1)) * (((d : ℝ) + 1) / (d : ℝ)) = 1 := by
          field_simp [hd_ne, hd1_pos.ne']
        rw [hmul, one_smul]
      calc
        c • x = (c * ((d : ℝ) / ((d : ℝ) + 1))) • ∑ i, t i • A i := by
          conv_lhs => rw [hx_eq, smul_smul]
        _ = ∑ i, (α * t i) • A i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, ← hcx]
    exact sub_eq_zero.mpr hc
  let β : ℝ := deriv f (t 0) - α * t 0
  have haff (i : Fin (d + 1)) : deriv f (t i) = α * t i + β := by
    have hrel := M801Aux.simplex_linear_rel hd hA (fun i => deriv f (t i) - α * t i) hcomb i 0
    dsimp [β]
    linarith
  have hne : (Finset.univ : Finset (Fin (d + 1))).Nonempty := Finset.univ_nonempty
  let tMax := Finset.univ.sup' hne t
  let tMin := Finset.univ.inf' hne t
  obtain ⟨iMax, _, hiMax0⟩ := Finset.exists_mem_eq_sup' hne t
  obtain ⟨iMin, _, hiMin0⟩ := Finset.exists_mem_eq_inf' hne t
  have hiMax : tMax = t iMax := hiMax0
  have hiMin : tMin = t iMin := hiMin0
  have htMax_lt : tMax < 1 := by rw [hiMax]; exact ht_lt iMax
  have hmin_lt_max : tMin < tMax := by
    have hle : tMin ≤ tMax := by
      rw [hiMax]
      exact Finset.inf'_le t (Finset.mem_univ iMax)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hall_eq (i : Fin (d + 1)) : t i = tMax := by
      have h1 : tMin ≤ t i := Finset.inf'_le t (Finset.mem_univ i)
      have h2 : t i ≤ tMax := Finset.le_sup' t (Finset.mem_univ i)
      linarith
    have hsum0 : ((d : ℝ) + 1) * tMax = 0 := by
      calc
        ((d : ℝ) + 1) * tMax = ∑ _i : Fin (d + 1), tMax := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_fin]
          simp
        _ = ∑ i, t i := Finset.sum_congr rfl fun i _ => (hall_eq i).symm
        _ = 0 := hsum_t
    have ht0 : tMax = 0 := (mul_eq_zero.mp hsum0).resolve_left hd1_pos.ne'
    have hsq0 : ∑ i, t i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hall_eq i, ht0]
      ring
    rw [hsq0] at hsum_t2
    have hpos : (0 : ℝ) < ((d : ℝ) + 1) / (d : ℝ) := by positivity
    linarith
  have htwo (i : Fin (d + 1)) : t i = tMin ∨ t i = tMax := by
    by_contra hnot
    push Not at hnot
    have h1 : tMin < t i := lt_of_le_of_ne (Finset.inf'_le t (Finset.mem_univ i)) hnot.1.symm
    have h2 : t i < tMax := lt_of_le_of_ne (Finset.le_sup' t (Finset.mem_univ i)) hnot.2
    have h1eq : deriv f tMin = α * tMin + β := by rw [hiMin]; exact haff iMin
    have h2eq : deriv f (t i) = α * (t i) + β := haff i
    have h3eq : deriv f tMax = α * tMax + β := by rw [hiMax]; exact haff iMax
    exact M801Aux.deriv_f_at_most_two hf hM201 hM202 α β tMin (t i) tMax h1 h2 htMax_lt h1eq h2eq h3eq
  have htMin_neg : tMin < 0 := by
    by_contra hge
    rw [not_lt] at hge
    have hall_nonneg : ∀ i : Fin (d + 1), 0 ≤ t i := fun i =>
      le_trans hge (Finset.inf'_le t (Finset.mem_univ i))
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hall_nonneg i).mp hsum_t
    have h0 := hall_zero iMax (Finset.mem_univ iMax)
    have h1 := hall_zero iMin (Finset.mem_univ iMin)
    linarith
  have htMax_pos : 0 < tMax := by
    by_contra hle
    rw [not_lt] at hle
    have hall_nonpos : ∀ i : Fin (d + 1), t i ≤ 0 := fun i =>
      le_trans (Finset.le_sup' t (Finset.mem_univ i)) hle
    have hneg_zero : ∑ i, -t i = 0 := by rw [Finset.sum_neg_distrib, hsum_t, neg_zero]
    have hall_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => neg_nonneg.mpr (hall_nonpos i)).mp hneg_zero
    have h0 := hall_zero iMax (Finset.mem_univ iMax)
    have h1 := hall_zero iMin (Finset.mem_univ iMin)
    linarith
  let P : Finset (Fin (d + 1)) := Finset.univ.filter (fun i => t i = tMax)
  let k : ℕ := P.card
  let m : ℕ := d + 1 - k
  have hk_pos : 1 ≤ k := by
    refine Finset.card_pos.mpr ⟨iMax, Finset.mem_filter.mpr ⟨Finset.mem_univ iMax, hiMax.symm⟩⟩
  have hk_le : k ≤ d := by
    have hss : P ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ P, fun hpe => ?_⟩
      have hmem : iMin ∈ P := hpe ▸ Finset.mem_univ iMin
      have hmin_eq : t iMin = tMax := (Finset.mem_filter.mp hmem).2
      linarith
    have hlt := Finset.card_lt_card hss
    rw [Finset.card_fin] at hlt
    omega
  have hm_pos : 1 ≤ m := by omega
  have hcomp_card : (Finset.univ \ P).card = m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_fin]
  have hsum_split : (k : ℝ) * tMax + (m : ℝ) * tMin = 0 := by
    have hpart : (∑ i ∈ Finset.univ \ P, t i) + ∑ i ∈ P, t i = ∑ i, t i :=
      Finset.sum_sdiff (Finset.subset_univ P)
    have hP : ∑ i ∈ P, t i = (k : ℝ) * tMax := by
      have hcon : ∑ i ∈ P, t i = ∑ _i ∈ P, tMax :=
        Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
    have hQ : ∑ i ∈ Finset.univ \ P, t i = (m : ℝ) * tMin := by
      have hcon : ∑ i ∈ Finset.univ \ P, t i = ∑ _i ∈ Finset.univ \ P, tMin := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hnotP : t i ≠ tMax := by
          intro heq
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        exact (htwo i).resolve_right hnotP
      rw [hcon, Finset.sum_const, nsmul_eq_mul, hcomp_card]
    rw [hP, hQ, hsum_t] at hpart
    linarith
  have hsum2_split : (k : ℝ) * tMax ^ 2 + (m : ℝ) * tMin ^ 2 = ((d : ℝ) + 1) / (d : ℝ) := by
    have hpart : (∑ i ∈ Finset.univ \ P, t i ^ 2) + ∑ i ∈ P, t i ^ 2 = ∑ i, t i ^ 2 :=
      Finset.sum_sdiff (Finset.subset_univ P)
    have hP : ∑ i ∈ P, t i ^ 2 = (k : ℝ) * tMax ^ 2 := by
      have hcon : ∑ i ∈ P, t i ^ 2 = ∑ _i ∈ P, tMax ^ 2 :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
    have hQ : ∑ i ∈ Finset.univ \ P, t i ^ 2 = (m : ℝ) * tMin ^ 2 := by
      have hcon : ∑ i ∈ Finset.univ \ P, t i ^ 2 = ∑ _i ∈ Finset.univ \ P, tMin ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hnotP : t i ≠ tMax := by
          intro heq
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        rw [(htwo i).resolve_right hnotP]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, hcomp_card]
    rw [hP, hQ, hsum_t2] at hpart
    linarith
  have hm_eq : (m : ℝ) = (d : ℝ) + 1 - (k : ℝ) := by
    have : k ≤ d + 1 := by omega
    dsimp [m]
    rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htMax_sq : tMax ^ 2 = ((d : ℝ) + 1 - (k : ℝ)) / ((d : ℝ) * (k : ℝ)) := by
    have hm_tMin : tMin = -((k : ℝ) / (m : ℝ)) * tMax := by
      field_simp [hm_ne]
      linarith
    rw [hm_tMin] at hsum2_split
    have hkm : (k : ℝ) + (m : ℝ) = (d : ℝ) + 1 := by linarith [hm_eq]
    have hmul :
        (k : ℝ) * tMax ^ 2 + (m : ℝ) * (-((k : ℝ) / (m : ℝ)) * tMax) ^ 2 =
          ((k : ℝ) * ((d : ℝ) + 1) / (m : ℝ)) * tMax ^ 2 := by
      field_simp [hm_ne]
      rw [← hkm]
      ring
    rw [hmul] at hsum2_split
    have hdm :
        ((k : ℝ) * ((d : ℝ) + 1) / (m : ℝ)) * tMax ^ 2 * ((d : ℝ) * (m : ℝ)) =
          ((d : ℝ) + 1) / (d : ℝ) * ((d : ℝ) * (m : ℝ)) :=
      congrArg (· * ((d : ℝ) * (m : ℝ))) hsum2_split
    field_simp [hm_ne, hd_ne] at hdm
    rw [← hm_eq]
    exact (eq_div_iff (mul_ne_zero hd_ne hk_ne)).mpr (by rw [← hdm]; ring)
  have htMin_sq : tMin ^ 2 = (k : ℝ) / ((d : ℝ) * ((d : ℝ) + 1 - (k : ℝ))) := by
    rw [← hm_eq]
    have htMax_eq_m : tMax ^ 2 = (m : ℝ) / ((d : ℝ) * (k : ℝ)) := by rw [htMax_sq, ← hm_eq]
    have htMin_tMax : (m : ℝ) ^ 2 * tMin ^ 2 = (k : ℝ) ^ 2 * tMax ^ 2 := by
      have h1 : (m : ℝ) * tMin = -(k : ℝ) * tMax := by linarith
      calc
        (m : ℝ) ^ 2 * tMin ^ 2 = ((m : ℝ) * tMin) ^ 2 := by ring
        _ = (-(k : ℝ) * tMax) ^ 2 := by rw [h1]
        _ = (k : ℝ) ^ 2 * tMax ^ 2 := by ring
    rw [htMax_eq_m] at htMin_tMax
    have hmul := congrArg (· * ((d : ℝ) * (k : ℝ))) htMin_tMax
    field_simp [hd_ne, hk_ne] at hmul
    exact (eq_div_iff (mul_ne_zero hd_ne hm_ne)).mpr (by rw [← hmul]; ring)
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk1 : k = 1 := by omega
    rw [hk1] at htMax_sq
    have h1 : tMax ^ 2 = 1 := by
      rw [htMax_sq]
      field_simp [hd_ne]
      ring
    have hpos : tMax = 1 := by nlinarith
    linarith
  have htMax_eq : tMax = Real.sqrt (((d : ℝ) + 1 - (k : ℝ)) / ((d : ℝ) * (k : ℝ))) := by
    rw [← htMax_sq, Real.sqrt_sq htMax_pos.le]
  have htMin_eq : tMin = -Real.sqrt ((k : ℝ) / ((d : ℝ) * ((d : ℝ) + 1 - (k : ℝ)))) := by
    have hsq : (-tMin) ^ 2 = (k : ℝ) / ((d : ℝ) * ((d : ℝ) + 1 - (k : ℝ))) := by
      linarith [htMin_sq]
    have hpos : 0 ≤ -tMin := by linarith
    have hsq2 : -tMin = Real.sqrt ((k : ℝ) / ((d : ℝ) * ((d : ℝ) + 1 - (k : ℝ)))) := by
      rw [← hsq, Real.sqrt_sq hpos]
    linarith
  refine ⟨k, hk2, hk_le, fun i => ?_⟩
  rcases htwo i with hmin | hmax
  · exact Or.inr (hmin.trans htMin_eq)
  · exact Or.inl (hmax.trans htMax_eq)

end Sphere.Proofs
