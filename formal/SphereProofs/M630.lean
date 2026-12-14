import SphereWork.M630.Tree

/-! Verification of Task M630 (seven-point half-turn energy lower bound). -/
noncomputable section

namespace Sphere.Proofs

open scoped RealInnerProductSpace BigOperators Matrix
open Sphere Sphere.Tasks Sphere.Work.M630

private lemma halfTurn_inner_u {u : E} (hu : ‖u‖ = 1) (x : E) :
    ⟪halfTurn u x, u⟫ = ⟪x, u⟫ := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  unfold halfTurn
  rw [inner_sub_left, real_inner_smul_left, huu]
  ring

private lemma halfTurn_invol {u : E} (hu : ‖u‖ = 1) (x : E) :
    halfTurn u (halfTurn u x) = x := by
  have h1 := halfTurn_inner_u hu x
  change (2 * ⟪halfTurn u x, u⟫) • u - halfTurn u x = x
  rw [h1]
  unfold halfTurn
  abel

private lemma halfTurn_inner {u : E} (hu : ‖u‖ = 1) (x y : E) :
    ⟪halfTurn u x, halfTurn u y⟫ = ⟪x, y⟫ := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  unfold halfTurn
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, huu]
  rw [real_inner_comm y u]
  ring

private lemma halfTurn_neg_u (u x : E) : halfTurn (-u) x = halfTurn u x := by
  unfold halfTurn
  simp only [inner_neg_right, smul_neg, neg_smul, mul_neg, neg_neg]

private lemma halfTurn_fixed_iff {u : E} (hu : ‖u‖ = 1) {x : E} (hx : ‖x‖ = 1) :
    halfTurn u x = x ↔ x = u ∨ x = -u := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  constructor
  · intro h
    unfold halfTurn at h
    have h2 : (2 * ⟪x, u⟫) • u = (2 : ℝ) • x := by
      rw [two_smul]
      exact eq_add_of_sub_eq h
    have h1 : ⟪x, u⟫ • u = x := by
      have hm := congrArg (fun v : E => ((1 / 2 : ℝ) • v)) h2
      simpa [smul_smul] using hm
    have hn : |⟪x, u⟫| = 1 := by
      have hnorm := congrArg norm h1
      rw [hx, norm_smul, hu, mul_one, Real.norm_eq_abs] at hnorm
      exact hnorm
    rcases abs_eq zero_le_one |>.mp hn with hc | hc
    · left; rw [← h1, hc, one_smul]
    · right; rw [← h1, hc, neg_one_smul]
  · rintro (rfl | rfl)
    · unfold halfTurn; rw [huu]; module
    · unfold halfTurn; rw [inner_neg_left, huu]; module

private lemma dot_decomp_add (u w1 w2 : E) (a1 a2 : ℝ)
    (huu : ⟪u, u⟫ = 1) (hw1 : ⟪w1, u⟫ = 0) (hw2 : ⟪w2, u⟫ = 0) :
    ⟪a1 • u + w1, a2 • u + w2⟫ = a1 * a2 + ⟪w1, w2⟫ := by
  have hu2 : ⟪u, w2⟫ = 0 := by rw [real_inner_comm]; exact hw2
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hu2, hw1, huu]
  ring

private lemma dot_decomp_sub (u w1 w2 : E) (a1 a2 : ℝ)
    (huu : ⟪u, u⟫ = 1) (hw1 : ⟪w1, u⟫ = 0) (hw2 : ⟪w2, u⟫ = 0) :
    ⟪a1 • u + w1, a2 • u - w2⟫ = a1 * a2 - ⟪w1, w2⟫ := by
  have hn : ⟪-w2, u⟫ = 0 := by rw [inner_neg_left, hw2, neg_zero]
  simpa [sub_eq_add_neg, inner_neg_right] using dot_decomp_add u w1 (-w2) a1 a2 huu hw1 hn

private lemma cosh_abs_div2 (x : ℝ) : Real.cosh (x / 2) = Real.cosh (|x| / 2) := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, neg_div, Real.cosh_neg]

private lemma sort3_perm (f : Fin 3 → ℝ) :
    ∃ π : Equiv.Perm (Fin 3), f (π 0) ≤ f (π 1) ∧ f (π 1) ≤ f (π 2) := by
  let π1 : Equiv.Perm (Fin 3) := if f 0 ≤ f 1 then 1 else Equiv.swap 0 1
  let g1 : Fin 3 → ℝ := fun i => f (π1 i)
  have hg1 : g1 0 ≤ g1 1 := by
    dsimp only [g1, π1]
    split_ifs with h
    · exact h
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact (lt_of_not_ge h).le
  let π2 : Equiv.Perm (Fin 3) := if g1 1 ≤ g1 2 then 1 else Equiv.swap 1 2
  let g2 : Fin 3 → ℝ := fun i => g1 (π2 i)
  have hg2_12 : g2 1 ≤ g2 2 := by
    dsimp only [g2, π2]
    split_ifs with h
    · exact h
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact (lt_of_not_ge h).le
  have hg2_02 : g2 0 ≤ g2 2 := by
    dsimp only [g2, π2]
    split_ifs with h
    · exact hg1.trans h
    · simpa [Equiv.swap_apply_of_ne_of_ne] using hg1
  let π3 : Equiv.Perm (Fin 3) := if g2 0 ≤ g2 1 then 1 else Equiv.swap 0 1
  let g3 : Fin 3 → ℝ := fun i => g2 (π3 i)
  refine ⟨π3.trans (π2.trans π1), ?_, ?_⟩
  · show g3 0 ≤ g3 1
    dsimp only [g3, π3]
    split_ifs with h
    · exact h
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact (lt_of_not_ge h).le
  · show g3 1 ≤ g3 2
    dsimp only [g3, π3]
    split_ifs with h
    · exact hg2_12
    · simpa [Equiv.swap_apply_of_ne_of_ne] using hg2_02

private lemma softSeven_pair_sum (x s : ℝ) :
    softSeven (x + s) + softSeven (x - s) = 2 * softSeven x * Real.cosh (s / 2) := by
  unfold softSeven
  rw [Real.cosh_eq]
  have h1 : (x + s) / 2 = x / 2 + s / 2 := by ring
  have h2 : (x - s) / 2 = x / 2 + (-(s / 2)) := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add]
  ring

private lemma energy_eq_half_offdiag (K : E → E → ℝ) (hK : ∀ x y, K x y = K y x) (X : Points 7) :
    2 * Energy K X = ∑ i : Fin 7, ∑ j : Fin 7, (if i = j then 0 else K (X i) (X j)) := by
  have hsplit : ∀ i j : Fin 7,
      (if i = j then (0 : ℝ) else K (X i) (X j)) =
      (if i < j then K (X i) (X j) else 0) + (if j < i then K (X i) (X j) else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, not_lt.mpr hij.le]
    · simp
    · simp [hji, hji.ne', not_lt.mpr hji.le]
  have hlt1 : ∑ i : Fin 7, ∑ j : Fin 7, (if i < j then K (X i) (X j) else 0) = Energy K X := by
    unfold Energy
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  have hlt2 : ∑ i : Fin 7, ∑ j : Fin 7, (if j < i then K (X i) (X j) else 0) = Energy K X := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_).trans hlt1
    simp_rw [hK (X i) (X j)]
  have hsum_eq : ∑ i : Fin 7, ∑ j : Fin 7, (if i = j then (0 : ℝ) else K (X i) (X j)) =
      (∑ i : Fin 7, ∑ j : Fin 7, (if i < j then K (X i) (X j) else 0)) +
      (∑ i : Fin 7, ∑ j : Fin 7, (if j < i then K (X i) (X j) else 0)) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hsum_eq, hlt1, hlt2]
  ring

theorem verifiedM630 : M630 := by
  intro X hcfg hmax hhalf
  rcases hhalf with ⟨u₀, hu₀, hpres₀⟩
  let τ : E → E := halfTurn u₀
  have hf_ex : ∀ i : Fin 7, ∃ j : Fin 7, X j = τ (X i) := by
    intro i
    have him : τ (X i) ∈ Set.range X := by
      rw [← hpres₀]
      exact ⟨X i, ⟨i, rfl⟩, rfl⟩
    exact him
  let f : Fin 7 → Fin 7 := fun i => Classical.choose (hf_ex i)
  have hf_spec : ∀ i, X (f i) = τ (X i) := fun i => Classical.choose_spec (hf_ex i)
  have hff : ∀ i, f (f i) = i := fun i => hcfg.1 (by
    rw [hf_spec, hf_spec]; exact halfTurn_invol hu₀ (X i))
  let σ : Equiv.Perm (Fin 7) := ⟨f, f, hff, hff⟩
  have hσ : ∀ i, X (σ i) = τ (X i) := hf_spec
  have hσ2 : ∀ i, σ (σ i) = i := hff
  let fix : Finset (Fin 7) := Finset.univ.filter (fun i => σ i = i)
  let S : Finset (Fin 7) := Finset.univ.filter (fun i => i < σ i)
  have hS_inj : Set.InjOn σ S := fun _ _ _ _ h => σ.injective h
  have hdisj_fS : Disjoint fix S := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
  have hdisj_fSi : Disjoint fix (S.image σ) := Finset.disjoint_left.mpr fun i h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at h1 hj
    rw [hσ2] at h1
    omega
  have hdisj_SSi : Disjoint S (S.image σ) := Finset.disjoint_left.mpr fun i h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at h1 hj
    rw [hσ2] at h1
    omega
  have hunion : fix ∪ (S ∪ S.image σ) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases lt_trichotomy i (σ i) with h | h | h
    · right; left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩
    · right; right; exact Finset.mem_image.mpr ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hσ2 i] using h⟩, hσ2 i⟩
  have hcard_sum : fix.card + 2 * S.card = 7 := by
    have h7 : (Finset.univ : Finset (Fin 7)).card = 7 := Fintype.card_fin 7
    rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_fS, hdisj_fSi⟩),
        Finset.card_union_of_disjoint hdisj_SSi, Finset.card_image_of_injOn hS_inj] at h7
    omega
  have hfix_sub : fix.image X ⊆ ({u₀, -u₀} : Finset E) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    have hτ : τ (X i) = X i := by rw [← hσ i, hi.2]
    rcases (halfTurn_fixed_iff hu₀ (hcfg.2 i)).mp hτ with h | h <;> simp [h]
  have hfix_le : fix.card ≤ 2 := by
    have him := (Finset.card_image_of_injective fix hcfg.1).symm
    have hsub := Finset.card_le_card hfix_sub
    have h2 : ({u₀, -u₀} : Finset E).card ≤ 2 := Finset.card_le_two
    omega
  have hfix1 : fix.card = 1 := by omega
  have hS3 : S.card = 3 := by omega
  rcases Finset.card_eq_one.mp hfix1 with ⟨hub, hfix_eq⟩
  have hhub_mem : hub ∈ fix := hfix_eq ▸ Finset.mem_singleton_self hub
  have hσ_hub : σ hub = hub := (Finset.mem_filter.mp hhub_mem).2
  let u : E := X hub
  have hu : ‖u‖ = 1 := hcfg.2 hub
  have hu_eq : u = u₀ ∨ u = -u₀ := by
    have hτ : τ (X hub) = X hub := by rw [← hσ hub, hσ_hub]
    exact (halfTurn_fixed_iff hu₀ hu).mp hτ
  have hτ_eq : ∀ x, τ x = halfTurn u x := by
    intro x
    rcases hu_eq with heq | heq
    · simp [τ, heq]
    · simp [τ, heq, halfTurn_neg_u]
  let p₀ : Fin 3 → Fin 7 := fun k => S.orderEmbOfFin hS3 k
  have hp₀_mem : ∀ k, p₀ k ∈ S := fun k => Finset.orderEmbOfFin_mem S hS3 k
  have hp₀_inj : Function.Injective p₀ := (S.orderEmbOfFin hS3).injective
  obtain ⟨π, hπ01, hπ12⟩ := sort3_perm (fun k => ⟪X (p₀ k), u⟫)
  let p : Fin 3 → Fin 7 := fun k => p₀ (π k)
  let q : Fin 3 → Fin 7 := fun k => σ (p k)
  have hp_mem : ∀ k, p k ∈ S := fun k => hp₀_mem (π k)
  have hp_lt_q : ∀ k, p k < q k := fun k => (Finset.mem_filter.mp (hp_mem k)).2
  have hp_ne_q : ∀ k, p k ≠ q k := fun k => (hp_lt_q k).ne
  have hp_ne_hub : ∀ k, p k ≠ hub := fun k h => by
    have := h ▸ hp_mem k
    exact Finset.disjoint_left.mp hdisj_fS hhub_mem this
  have hq_ne_hub : ∀ k, q k ≠ hub := fun k h => by
    have hqs : q k ∈ S.image σ := Finset.mem_image_of_mem σ (hp_mem k)
    have := h ▸ hqs
    exact Finset.disjoint_left.mp hdisj_fSi hhub_mem this
  have hp_inj : Function.Injective p := fun i j h => π.injective (hp₀_inj h)
  have hq_inj : Function.Injective q := fun i j h => hp_inj (σ.injective h)
  have hp_ne_qm : ∀ i j, p i ≠ q j := fun i j h => by
    have h1 := hp_mem i
    have h2 : q j ∈ S.image σ := Finset.mem_image_of_mem σ (hp_mem j)
    rw [← h] at h2
    exact Finset.disjoint_left.mp hdisj_SSi h1 h2
  let a : Fin 3 → ℝ := fun k => ⟪X (p k), u⟫
  let w : Fin 3 → E := fun k => X (p k) - a k • u
  have hw_u : ∀ k, ⟪w k, u⟫ = 0 := fun k => by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    dsimp only [w, a]
    rw [inner_sub_left, real_inner_smul_left, huu]
    ring
  have hXp_eq : ∀ k, X (p k) = a k • u + w k := fun k => by dsimp only [w]; abel
  have hxq : ∀ k, X (q k) = a k • u - w k := fun k => by
    have := hσ (p k)
    rw [hτ_eq] at this
    dsimp only [q, a, w, halfTurn] at this ⊢
    rw [this]; module
  -- Keep original hXq_eq name below:
  have hXq_eq := hxq
  have hw_norm2 : ∀ k, ‖w k‖ ^ 2 = 1 - (a k) ^ 2 := fun k => by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have h1 : ‖X (p k)‖ ^ 2 = 1 := by rw [hcfg.2 (p k), one_pow]
    have hxp : ‖X (p k)‖ ^ 2 = a k * a k + ⟪w k, w k⟫ := by
      rw [← real_inner_self_eq_norm_sq, hXp_eq k]
      exact dot_decomp_add u (w k) (w k) (a k) (a k) huu (hw_u k) (hw_u k)
    rw [h1, real_inner_self_eq_norm_sq] at hxp
    linarith
  have hmax_sym : ∀ i j : Fin 7, i ≠ j → ⟪X i, X j⟫ ≤ sevenCut := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hmax i j h
    · rw [real_inner_comm]; exact hmax j i h
  have hinner_pq : ∀ k, ⟪X (p k), X (q k)⟫ = 2 * (a k) ^ 2 - 1 := fun k => by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [hXp_eq k, hXq_eq k, dot_decomp_sub u (w k) (w k) (a k) (a k) huu (hw_u k) (hw_u k),
      real_inner_self_eq_norm_sq, hw_norm2 k]
    ring
  have hcapA : ∀ k, a k ≤ sevenCut ∧ 2 * (a k) ^ 2 - 1 ≤ sevenCut := fun k => by
    refine ⟨?_, ?_⟩
    · simpa [a, u] using hmax_sym (p k) hub (hp_ne_hub k)
    · rw [← hinner_pq k]; exact hmax_sym (p k) (q k) (hp_ne_q k)
  have ha_lt1 : ∀ k, 0 < 1 - (a k) ^ 2 := fun k => by
    have hq : sevenCut < 1 := by unfold sevenCut; norm_num
    linarith [(hcapA k).2]
  have hw_norm_eq : ∀ k, ‖w k‖ = Real.sqrt (1 - (a k) ^ 2) := fun k => by
    rw [← hw_norm2 k, Real.sqrt_sq (norm_nonneg _)]
  have hw_pos : ∀ k, 0 < ‖w k‖ := fun k => by rw [hw_norm_eq k]; exact Real.sqrt_pos.mpr (ha_lt1 k)
  let d : Fin 3 → ℝ := fun e => |⟪w (i1 e), w (i2 e)⟫|
  let g : Fin 3 → ℝ := fun e => ⟪w (i1 e), w (i2 e)⟫ / (‖w (i1 e)‖ * ‖w (i2 e)‖)
  have hinner_pp : ∀ i j : Fin 3, ⟪X (p i), X (p j)⟫ = a i * a j + ⟪w i, w j⟫ := fun i j => by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [hXp_eq i, hXp_eq j]
    exact dot_decomp_add u (w i) (w j) (a i) (a j) huu (hw_u i) (hw_u j)
  have hinner_pq_cross : ∀ i j : Fin 3, ⟪X (p i), X (q j)⟫ = a i * a j - ⟪w i, w j⟫ := fun i j => by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [hXp_eq i, hXq_eq j]
    exact dot_decomp_sub u (w i) (w j) (a i) (a j) huu (hw_u i) (hw_u j)
  have hcapD : ∀ e, a (i1 e) * a (i2 e) + d e ≤ sevenCut := fun e => by
    have hne_idx : i1 e ≠ i2 e := by fin_cases e <;> decide
    have h1 := hmax_sym (p (i1 e)) (p (i2 e)) (fun h => hne_idx (hp_inj h))
    have h2 := hmax_sym (p (i1 e)) (q (i2 e)) (hp_ne_qm _ _)
    rw [hinner_pp] at h1
    rw [hinner_pq_cross] at h2
    dsimp only [d]
    rcases abs_cases ⟪w (i1 e), w (i2 e)⟫ with ⟨hab, _⟩ | ⟨hab, _⟩ <;> linarith
  have hg_abs : ∀ e, |g e| * (Real.sqrt (1 - (a (i1 e)) ^ 2) * Real.sqrt (1 - (a (i2 e)) ^ 2)) = d e := fun e => by
    rw [← hw_norm_eq (i1 e), ← hw_norm_eq (i2 e)]
    have hpos : 0 < ‖w (i1 e)‖ * ‖w (i2 e)‖ := mul_pos (hw_pos _) (hw_pos _)
    dsimp only [g, d]
    rw [abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']
  have hg_bnd : ∀ e, |g e| ≤ 1 := fun e => by
    have hpos : 0 < ‖w (i1 e)‖ * ‖w (i2 e)‖ := mul_pos (hw_pos _) (hw_pos _)
    dsimp only [g]
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_real_inner_le_norm _ _
  have hg_det : 1 - (g 0) ^ 2 - (g 1) ^ 2 - (g 2) ^ 2 + 2 * g 0 * g 1 * g 2 = 0 := by
    let z : Fin 3 → E := fun k => (1 / ‖w k‖) • w k
    have hz_norm : ∀ k, ⟪z k, z k⟫ = 1 := fun k => by
      dsimp only [z]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [(hw_pos k).ne']
    have hz_u : ∀ k, ⟪u, z k⟫ = 0 := fun k => by
      dsimp only [z]
      rw [real_inner_smul_right, real_inner_comm, hw_u k, mul_zero]
    have hz_inner : ∀ e, ⟪z (i1 e), z (i2 e)⟫ = g e := fun e => by
      dsimp only [z, g]
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    let y : Fin 4 → E := Fin.cons u z
    have hnot_ind : ¬ LinearIndependent ℝ y := by
      intro hind
      have hcard := hind.fintype_card_le_finrank
      rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hnot_ind
    push Not at hnot_ind
    rcases hnot_ind with ⟨c, hc_sum, i₀, hi₀⟩
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hc0 : c 0 = 0 := by
      have hi := congrArg (fun v => ⟪u, v⟫) hc_sum
      rw [inner_zero_right, inner_sum, Fin.sum_univ_succ] at hi
      simp only [real_inner_smul_right, y, Fin.cons_zero, Fin.cons_succ, huu, hz_u, mul_zero,
        Finset.sum_const_zero, add_zero, mul_one] at hi
      exact hi
    let v : Fin 3 → ℝ := fun k => c k.succ
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hi₀
      rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨j, rfl⟩
      · exact hc0
      · exact congrFun hv0 j
    have hv_sum : ∑ k : Fin 3, v k • z k = 0 := by
      rw [Fin.sum_univ_succ] at hc_sum
      simp only [y, Fin.cons_zero, Fin.cons_succ, hc0, zero_smul, zero_add] at hc_sum
      exact hc_sum
    let G : Fin 3 → Fin 3 → ℝ := fun i j => ⟪z i, z j⟫
    have hGv_eq : ∀ i : Fin 3, ∑ j : Fin 3, G i j * v j = 0 := fun i => by
      calc ∑ j : Fin 3, G i j * v j
          = ∑ j : Fin 3, ⟪z i, v j • z j⟫ := by refine Finset.sum_congr rfl fun j _ => ?_; simp only [G, real_inner_smul_right]; ring
        _ = ⟪z i, ∑ j : Fin 3, v j • z j⟫ := (inner_sum _ _ _).symm
        _ = 0 := by rw [hv_sum, inner_zero_right]
    have e0 := hGv_eq 0; have e1 := hGv_eq 1; have e2 := hGv_eq 2
    rw [Fin.sum_univ_three] at e0 e1 e2
    have g01 : G 0 1 = g 0 := hz_inner 0
    have g10 : G 1 0 = g 0 := by show ⟪z 1, z 0⟫ = g 0; rw [real_inner_comm]; exact hz_inner 0
    have g02 : G 0 2 = g 1 := hz_inner 1
    have g20 : G 2 0 = g 1 := by show ⟪z 2, z 0⟫ = g 1; rw [real_inner_comm]; exact hz_inner 1
    have g12 : G 1 2 = g 2 := hz_inner 2
    have g21 : G 2 1 = g 2 := by show ⟪z 2, z 1⟫ = g 2; rw [real_inner_comm]; exact hz_inner 2
    have g00 : G 0 0 = 1 := hz_norm 0
    have g11 : G 1 1 = 1 := hz_norm 1
    have g22 : G 2 2 = 1 := hz_norm 2
    rw [g00, g01, g02] at e0
    rw [g10, g11, g12] at e1
    rw [g20, g21, g22] at e2
    have hmul0 : (1 - (g 0) ^ 2 - (g 1) ^ 2 - (g 2) ^ 2 + 2 * g 0 * g 1 * g 2) * v 0 = 0 := by
      have hid : (1 - (g 0) ^ 2 - (g 1) ^ 2 - (g 2) ^ 2 + 2 * g 0 * g 1 * g 2) * v 0 =
          (1 - (g 2) ^ 2) * (1 * v 0 + g 0 * v 1 + g 1 * v 2) +
          (g 1 * g 2 - g 0) * (g 0 * v 0 + 1 * v 1 + g 2 * v 2) +
          (g 0 * g 2 - g 1) * (g 1 * v 0 + g 2 * v 1 + 1 * v 2) := by ring
      rw [hid, e0, e1, e2]; ring
    have hmul1 : (1 - (g 0) ^ 2 - (g 1) ^ 2 - (g 2) ^ 2 + 2 * g 0 * g 1 * g 2) * v 1 = 0 := by
      have hid : (1 - (g 0) ^ 2 - (g 1) ^ 2 - (g 2) ^ 2 + 2 * g 0 * g 1 * g 2) * v 1 =
          (g 1 * g 2 - g 0) * (1 * v 0 + g 0 * v 1 + g 1 * v 2) +
          (1 - (g 1) ^ 2) * (g 0 * v 0 + 1 * v 1 + g 2 * v 2) +
          (g 0 * g 1 - g 2) * (g 1 * v 0 + g 2 * v 1 + 1 * v 2) := by ring
      rw [hid, e0, e1, e2]; ring
    have hmul2 : (1 - (g 0) ^ 2 - (g 1) ^ 2 - (g 2) ^ 2 + 2 * g 0 * g 1 * g 2) * v 2 = 0 := by
      have hid : (1 - (g 0) ^ 2 - (g 1) ^ 2 - (g 2) ^ 2 + 2 * g 0 * g 1 * g 2) * v 2 =
          (g 0 * g 2 - g 1) * (1 * v 0 + g 0 * v 1 + g 1 * v 2) +
          (g 0 * g 1 - g 2) * (g 0 * v 0 + 1 * v 1 + g 2 * v 2) +
          (1 - (g 0) ^ 2) * (g 1 * v 0 + g 2 * v 1 + 1 * v 2) := by ring
      rw [hid, e0, e1, e2]; ring
    by_cases hv0 : v 0 ≠ 0
    · exact (mul_eq_zero.mp hmul0).resolve_right hv0
    · by_cases hv1 : v 1 ≠ 0
      · exact (mul_eq_zero.mp hmul1).resolve_right hv1
      · have hv2 : v 2 ≠ 0 := fun h => hv_ne (funext fun i => by fin_cases i <;> simp_all [ne_eq])
        exact (mul_eq_zero.mp hmul2).resolve_right hv2
  have hfeas : Feasible a d g :=
    { ord := ⟨hπ01, hπ12⟩
      capA := hcapA
      d_nn := fun e => abs_nonneg _
      capD := hcapD
      g_abs := hg_abs
      g_bnd := hg_bnd
      g_det := hg_det }
  have htree := m630_tree_sound hfeas
  -- Relate Energy (dot softSeven) X to trueEnergy a d via Unit ⊕ (Fin 3 × Bool) ≃ Fin 7
  let mapIdx : Unit ⊕ (Fin 3 × Bool) → Fin 7
    | Sum.inl () => hub
    | Sum.inr (k, false) => p k
    | Sum.inr (k, true) => q k
  have hmap_inj : Function.Injective mapIdx := by
    rintro (⟨⟩ | ⟨k1, b1⟩) (⟨⟩ | ⟨k2, b2⟩) h
    · rfl
    · cases b2
      · exact False.elim (hp_ne_hub k2 h.symm)
      · exact False.elim (hq_ne_hub k2 h.symm)
    · cases b1
      · exact False.elim (hp_ne_hub k1 h)
      · exact False.elim (hq_ne_hub k1 h)
    · cases b1 <;> cases b2
      · rw [hp_inj h]
      · exact False.elim (hp_ne_qm k1 k2 h)
      · exact False.elim (hp_ne_qm k2 k1 h.symm)
      · rw [hq_inj h]
  have hbij : Function.Bijective mapIdx :=
    (Fintype.bijective_iff_injective_and_card mapIdx).mpr ⟨hmap_inj, by decide⟩
  let eIdx : (Unit ⊕ (Fin 3 × Bool)) ≃ Fin 7 := Equiv.ofBijective mapIdx hbij
  have he_hub : eIdx (Sum.inl ()) = hub := rfl
  have he_p : ∀ k, eIdx (Sum.inr (k, false)) = p k := fun _ => rfl
  have he_q : ∀ k, eIdx (Sum.inr (k, true)) = q k := fun _ => rfl
  have hσ_p : ∀ k, X (q k) = halfTurn u (X (p k)) := fun k => by rw [← hτ_eq, ← hσ (p k)]
  have hσ_q : ∀ k, X (p k) = halfTurn u (X (q k)) := fun k => by rw [← hτ_eq, ← hσ (q k), hσ2 (p k)]
  have hKsym : ∀ x y : E, dot softSeven x y = dot softSeven y x := fun x y => by
    unfold dot; rw [real_inner_comm]
  have h2E := energy_eq_half_offdiag (dot softSeven) hKsym X
  have hrew : (∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0 : ℝ) else dot softSeven (X i) (X j)) =
      ∑ x : Unit ⊕ (Fin 3 × Bool), ∑ y : Unit ⊕ (Fin 3 × Bool),
        if x = y then (0 : ℝ) else dot softSeven (X (eIdx x)) (X (eIdx y)) := by
    rw [← Equiv.sum_comp eIdx]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp eIdx]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [eIdx.apply_eq_iff_eq]
  rw [hrew] at h2E
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Finset.sum_add_distrib, ite_true,
    Sum.inr.injEq, reduceCtorEq, ite_false, zero_add] at h2E
  have hhub_pairs : ∑ k : Fin 3, ∑ b : Bool, dot softSeven (X (eIdx (Sum.inl ()))) (X (eIdx (Sum.inr (k, b)))) =
      ∑ k : Fin 3, 2 * softSeven (a k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool, he_hub, he_p, he_q]
    have h1 : dot softSeven (X hub) (X (p k)) = softSeven (a k) := by
      unfold dot; rw [real_inner_comm]
    have h2 : dot softSeven (X hub) (X (q k)) = softSeven (a k) := by
      unfold dot
      rw [real_inner_comm, hXq_eq k, inner_sub_left, real_inner_smul_left,
          show X hub = u from rfl, real_inner_self_eq_norm_sq, hu, one_pow, hw_u k]
      ring_nf
    rw [h1, h2]; ring
  have hpairs_hub : ∑ k : Fin 3, ∑ b : Bool, dot softSeven (X (eIdx (Sum.inr (k, b)))) (X (eIdx (Sum.inl ()))) =
      ∑ k : Fin 3, 2 * softSeven (a k) := by
    calc _ = ∑ k : Fin 3, ∑ b : Bool, dot softSeven (X (eIdx (Sum.inl ()))) (X (eIdx (Sum.inr (k, b)))) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => hKsym _ _
      _ = _ := hhub_pairs
  have hself_pair : ∀ k : Fin 3, ∀ b : Bool,
      (∑ k2 : Fin 3, ∑ b2 : Bool, if (k, b) = (k2, b2) then (0 : ℝ) else
        dot softSeven (X (eIdx (Sum.inr (k, b)))) (X (eIdx (Sum.inr (k2, b2))))) =
      softSeven (2 * (a k) ^ 2 - 1) +
        ∑ k2 ∈ Finset.univ.filter (· ≠ k),
          (dot softSeven (X (eIdx (Sum.inr (k, b)))) (X (p k2)) +
           dot softSeven (X (eIdx (Sum.inr (k, b)))) (X (q k2))) := by
    intro k b
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have heq_k : (∑ b2 : Bool, if (k, b) = (k, b2) then (0 : ℝ) else
        dot softSeven (X (eIdx (Sum.inr (k, b)))) (X (eIdx (Sum.inr (k, b2))))) =
        softSeven (2 * (a k) ^ 2 - 1) := by
      rw [Fintype.sum_bool]
      cases b <;> simp only [he_p, he_q, Prod.mk.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false,
        ite_true, ite_false, zero_add, add_zero] <;> unfold dot
      · rw [hinner_pq k]
      · rw [real_inner_comm, hinner_pq k]
    rw [heq_k]
    congr 1
    rw [Finset.filter_ne']
    refine Finset.sum_congr rfl fun k2 hk2 => ?_
    have hne : k ≠ k2 := (Finset.mem_erase.mp hk2).1.symm
    rw [Fintype.sum_bool]
    simp only [he_p, he_q, Prod.mk.injEq, hne, false_and, ite_false]
    ring
  have hcross_sum : ∀ k1 k2 : Fin 3, k1 ≠ k2 →
      (dot softSeven (X (p k1)) (X (p k2)) + dot softSeven (X (p k1)) (X (q k2)) +
       dot softSeven (X (q k1)) (X (p k2)) + dot softSeven (X (q k1)) (X (q k2))) =
      4 * softSeven (a k1 * a k2) * Real.cosh (⟪w k1, w k2⟫ / 2) := by
    intro k1 k2 _
    have hqq : ⟪X (q k1), X (q k2)⟫ = ⟪X (p k1), X (p k2)⟫ := by
      rw [hσ_p k1, hσ_p k2, halfTurn_inner hu]
    have hqp : ⟪X (q k1), X (p k2)⟫ = ⟪X (p k1), X (q k2)⟫ := by
      rw [hσ_p k1, hσ_q k2, halfTurn_inner hu]
    have hpair := softSeven_pair_sum (a k1 * a k2) ⟪w k1, w k2⟫
    unfold dot
    rw [hqq, hqp, hinner_pp k1 k2, hinner_pq_cross k1 k2]
    linarith
  have hinner_block : (∑ k : Fin 3, ∑ b : Bool, ∑ k2 : Fin 3, ∑ b2 : Bool,
      if (k, b) = (k2, b2) then (0 : ℝ) else
        dot softSeven (X (eIdx (Sum.inr (k, b)))) (X (eIdx (Sum.inr (k2, b2))))) =
      (∑ k : Fin 3, 2 * softSeven (2 * (a k) ^ 2 - 1)) +
        2 * ∑ e : Fin 3, 4 * softSeven (a (i1 e) * a (i2 e)) * Real.cosh (d e / 2) := by
    have hrew1 : ∀ k : Fin 3,
        (∑ b : Bool, ∑ k2 : Fin 3, ∑ b2 : Bool,
          if (k, b) = (k2, b2) then (0 : ℝ) else
            dot softSeven (X (eIdx (Sum.inr (k, b)))) (X (eIdx (Sum.inr (k2, b2))))) =
        2 * softSeven (2 * (a k) ^ 2 - 1) +
          ∑ k2 ∈ Finset.univ.filter (· ≠ k),
            4 * softSeven (a k * a k2) * Real.cosh (⟪w k, w k2⟫ / 2) := fun k => by
      rw [Fintype.sum_bool, hself_pair k false, hself_pair k true]
      have hss : (∑ k2 ∈ Finset.univ.filter (· ≠ k),
          (dot softSeven (X (eIdx (Sum.inr (k, false)))) (X (p k2)) +
           dot softSeven (X (eIdx (Sum.inr (k, false)))) (X (q k2)))) +
          (∑ k2 ∈ Finset.univ.filter (· ≠ k),
          (dot softSeven (X (eIdx (Sum.inr (k, true)))) (X (p k2)) +
           dot softSeven (X (eIdx (Sum.inr (k, true)))) (X (q k2)))) =
          ∑ k2 ∈ Finset.univ.filter (· ≠ k),
            4 * softSeven (a k * a k2) * Real.cosh (⟪w k, w k2⟫ / 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k2 hk2 => ?_
        have hne : k ≠ k2 := (Finset.mem_filter.mp hk2).2.symm
        simp only [he_p, he_q]
        linarith [hcross_sum k k2 hne]
      linarith
    simp_rw [hrew1, Finset.sum_add_distrib]
    congr 1
    have hcos_sym : ∀ k1 k2, Real.cosh (⟪w k1, w k2⟫ / 2) = Real.cosh (|⟪w k2, w k1⟫| / 2) := fun k1 k2 => by
      rw [real_inner_comm (w k1) (w k2)]
      exact cosh_abs_div2 _
    have hcos_eq : ∀ k1 k2, Real.cosh (⟪w k1, w k2⟫ / 2) = Real.cosh (|⟪w k1, w k2⟫| / 2) := fun k1 k2 =>
      cosh_abs_div2 _
    have h01 : 4 * softSeven (a 1 * a 0) * Real.cosh (⟪w 1, w 0⟫ / 2) =
        4 * softSeven (a 0 * a 1) * Real.cosh (d 0 / 2) := by
      rw [mul_comm (a 1) (a 0), hcos_sym 1 0]; rfl
    have h02 : 4 * softSeven (a 2 * a 0) * Real.cosh (⟪w 2, w 0⟫ / 2) =
        4 * softSeven (a 0 * a 2) * Real.cosh (d 1 / 2) := by
      rw [mul_comm (a 2) (a 0), hcos_sym 2 0]; rfl
    have h12 : 4 * softSeven (a 2 * a 1) * Real.cosh (⟪w 2, w 1⟫ / 2) =
        4 * softSeven (a 1 * a 2) * Real.cosh (d 2 / 2) := by
      rw [mul_comm (a 2) (a 1), hcos_sym 2 1]; rfl
    have c01 : 4 * softSeven (a 0 * a 1) * Real.cosh (⟪w 0, w 1⟫ / 2) =
        4 * softSeven (a 0 * a 1) * Real.cosh (d 0 / 2) := by
      rw [hcos_eq 0 1]; rfl
    have c02 : 4 * softSeven (a 0 * a 2) * Real.cosh (⟪w 0, w 2⟫ / 2) =
        4 * softSeven (a 0 * a 2) * Real.cosh (d 1 / 2) := by
      rw [hcos_eq 0 2]; rfl
    have c12 : 4 * softSeven (a 1 * a 2) * Real.cosh (⟪w 1, w 2⟫ / 2) =
        4 * softSeven (a 1 * a 2) * Real.cosh (d 2 / 2) := by
      rw [hcos_eq 1 2]; rfl
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Finset.sum_filter, Fin.sum_univ_three, ne_eq]
    norm_num
    rw [show i1 0 = 0 from rfl, show i2 0 = 1 from rfl,
      show i1 1 = 0 from rfl, show i2 1 = 2 from rfl,
      show i1 2 = 1 from rfl, show i2 2 = 2 from rfl,
      h01, h02, h12, c01, c02, c12]
    ring
  have hrew2 : 2 * Energy (dot softSeven) X = 2 * trueEnergy a d := by
    simp only [Fintype.sum_prod_type] at h2E
    rw [hhub_pairs, hpairs_hub, hinner_block] at h2E
    unfold trueEnergy
    simp only [Fin.sum_univ_three] at h2E ⊢
    linarith [h2E]
  have hE : Energy (dot softSeven) X = trueEnergy a d := by linarith
  simpa [hE] using htree

end Sphere.Proofs
