import SphereWork.M864.KernelGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Independence of the seven diagonal evaluations on symmetric `4 × 4`
matrices at the affine-lift points `(x_i, 1)`. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

def posPart (r : ℝ) : ℝ := max r 0
def negPart (r : ℝ) : ℝ := max (-r) 0

lemma posPart_nonneg (r : ℝ) : 0 ≤ posPart r := le_max_right _ _
lemma negPart_nonneg (r : ℝ) : 0 ≤ negPart r := le_max_right _ _
lemma posPart_sub_negPart (r : ℝ) : posPart r - negPart r = r := by
  unfold posPart negPart
  rcases le_total 0 r with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
lemma posPart_pos {r : ℝ} (h : 0 < r) : 0 < posPart r := by
  unfold posPart; rw [max_eq_left h.le]; exact h
lemma negPart_pos {r : ℝ} (h : r < 0) : 0 < negPart r := by
  unfold negPart; rw [max_eq_left (by linarith)]; linarith
lemma posPart_eq_zero_of_nonpos {r : ℝ} (h : r ≤ 0) : posPart r = 0 := by
  unfold posPart; exact max_eq_right h
lemma negPart_eq_zero_of_nonneg {r : ℝ} (h : 0 ≤ r) : negPart r = 0 := by
  unfold negPart; exact max_eq_right (by linarith)

lemma weighted_inner_sq_sum (X : Points 7) (w : Fin 7 → ℝ) (v : E) :
    ∑ i, w i * (⟪X i, v⟫)^2 =
      ∑ a : Fin 3, ∑ b : Fin 3,
        (v a * v b) * ∑ i, w i * (X i a * X i b) := by
  have hexp (i : Fin 7) : (⟪X i, v⟫)^2 =
      ∑ a : Fin 3, ∑ b : Fin 3, v a * v b * (X i a * X i b) := by
    rw [Cap.coord_inner]
    simp only [Fin.sum_univ_three]
    ring
  calc
    ∑ i, w i * (⟪X i, v⟫)^2
        = ∑ i, ∑ a : Fin 3, ∑ b : Fin 3,
            (v a * v b) * (w i * (X i a * X i b)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hexp i]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          ring
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i,
            (v a * v b) * (w i * (X i a * X i b)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
            (v a * v b) * ∑ i, w i * (X i a * X i b) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [Finset.mul_sum]

lemma weighted_inner_sq_eq {X : Points 7} {p q : Fin 7 → ℝ}
    (hmat : ∀ a b : Fin 3,
      ∑ i, p i * (X i a * X i b) = ∑ i, q i * (X i a * X i b))
    (v : E) :
    ∑ i, p i * (⟪X i, v⟫) ^ 2 = ∑ i, q i * (⟪X i, v⟫) ^ 2 := by
  rw [weighted_inner_sq_sum, weighted_inner_sq_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [hmat a b]

lemma trace_outer_zero {X : Points 7} (hunit : ∀ i, ‖X i‖ = 1)
    (c : Fin 7 → ℝ)
    (houter : ∀ a b : Fin 3, ∑ i, c i * (X i a * X i b) = 0) :
    ∑ i, c i = 0 := by
  have hcoord (i : Fin 7) : ∑ a : Fin 3, X i a * X i a = 1 := by
    have h := Cap.coord_inner (X i) (X i)
    rw [real_inner_self_eq_norm_sq, hunit i] at h
    norm_num at h
    rw [Fin.sum_univ_three]
    exact h.symm
  calc
    ∑ i, c i = ∑ i, c i * (∑ a : Fin 3, X i a * X i a) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hcoord i, mul_one]
    _ = ∑ i, ∑ a : Fin 3, c i * (X i a * X i a) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    _ = ∑ a : Fin 3, ∑ i, c i * (X i a * X i a) := Finset.sum_comm
    _ = 0 := by simp [houter]

lemma variance_formula (X : Points 7) (p : Fin 7 → ℝ) (hp_sum : ∑ i, p i = 1)
    (μ : E) (hμ : μ = ∑ i, p i • X i) (v : E) :
    ∑ i, p i * (⟪X i - μ, v⟫)^2 =
      ∑ i, p i * (⟪X i, v⟫)^2 - (⟪μ, v⟫)^2 := by
  have hinner : ∑ i, p i * ⟪X i, v⟫ = ⟪μ, v⟫ := by
    rw [hμ, sum_inner]
    exact Finset.sum_congr rfl (fun i _ => by simp [inner_smul_left])
  calc
    ∑ i, p i * (⟪X i - μ, v⟫)^2
        = ∑ i, p i * ((⟪X i, v⟫)^2 - 2 * ⟪X i, v⟫ * ⟪μ, v⟫ + (⟪μ, v⟫)^2) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [inner_sub_left]
          ring
    _ = ∑ i, (p i * (⟪X i, v⟫)^2 - (2 * (p i * ⟪X i, v⟫)) * ⟪μ, v⟫
          + p i * (⟪μ, v⟫)^2) := by
          refine Finset.sum_congr rfl (fun i _ => by ring)
    _ = (∑ i, p i * (⟪X i, v⟫)^2) - 2 * (∑ i, p i * ⟪X i, v⟫) * ⟪μ, v⟫
          + (∑ i, p i) * (⟪μ, v⟫)^2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h2 : ∑ i, (2 * (p i * ⟪X i, v⟫)) * ⟪μ, v⟫ =
              2 * (∑ i, p i * ⟪X i, v⟫) * ⟪μ, v⟫ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          have h3 : ∑ i, p i * (⟪μ, v⟫)^2 = (∑ i, p i) * (⟪μ, v⟫)^2 := by
            rw [← Finset.sum_mul]
          rw [h2, h3]
    _ = _ := by rw [hinner, hp_sum]; ring

lemma weighted_sub_inner_zero {X : Points 7} {p : Fin 7 → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (v : E) :
    (∑ i, p i * (⟪X i - μ, v⟫)^2 = 0) ↔
      ∀ i, 0 < p i → ⟪X i - μ, v⟫ = 0 := by
  constructor
  · intro h i hi
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 7)), 0 ≤ p j * (⟪X j - μ, v⟫)^2 := by
      intro j _
      exact mul_nonneg (hp_nonneg j) (sq_nonneg _)
    have hle : p i * (⟪X i - μ, v⟫)^2 ≤ 0 := by
      have := Finset.single_le_sum hnonneg (Finset.mem_univ i)
      linarith
    have hge : 0 ≤ p i * (⟪X i - μ, v⟫)^2 := mul_nonneg (hp_nonneg i) (sq_nonneg _)
    have hzero : p i * (⟪X i - μ, v⟫)^2 = 0 := le_antisymm hle hge
    have hsq : (⟪X i - μ, v⟫)^2 = 0 := (mul_eq_zero.mp hzero).resolve_left hi.ne'
    exact sq_eq_zero_iff.mp hsq
  · intro h
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hi : 0 < p i
    · simp [h i hi]
    · have hp0 : p i = 0 := le_antisymm (le_of_not_gt hi) (hp_nonneg i)
      simp [hp0]

lemma finrank_affine_span_le {X : Points 7} (p : Fin 7 → ℝ) (S : Finset (Fin 7))
    (hS : S.Nonempty) (hp_sum : ∑ i, p i = 1)
    (hp_out : ∀ i ∉ S, p i = 0) :
    Module.finrank ℝ (Submodule.span ℝ {v : E | ∃ i ∈ S,
      v = X i - (∑ j, p j • X j)}) ≤ S.card - 1 := by
  classical
  obtain ⟨i0, hi0⟩ := hS
  let μ : E := ∑ j, p j • X j
  change Module.finrank ℝ (Submodule.span ℝ {v : E | ∃ i ∈ S, v = X i - μ}) ≤ S.card - 1
  let D : Finset E := (S.erase i0).image (fun j => X j - X i0)
  let M : Submodule ℝ E := Submodule.span ℝ (D : Set E)
  have hsumS : ∑ j ∈ S, p j = 1 := by
    have h := Finset.sum_subset (Finset.subset_univ S)
      (fun x _ hx => hp_out x hx)
    exact h.trans hp_sum
  have hμS : μ = ∑ j ∈ S, p j • X j := by
    simp only [μ]
    exact (Finset.sum_subset (Finset.subset_univ S)
      (fun x _ hx => by simp [hp_out x hx])).symm
  have hmemD : ∀ j ∈ S, j ≠ i0 → X j - X i0 ∈ M := by
    intro j hjS hji
    exact Submodule.subset_span (Finset.mem_image.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hji, hjS⟩, rfl⟩)
  have hgen : ∀ i ∈ S, X i - μ ∈ M := by
    intro i hiS
    have heq : X i - μ = ∑ j ∈ S, p j • (X i - X j) := by
      calc
        X i - μ = (∑ j ∈ S, p j) • X i - ∑ j ∈ S, p j • X j := by
          rw [hsumS, one_smul, hμS]
        _ = ∑ j ∈ S, p j • X i - ∑ j ∈ S, p j • X j := by rw [Finset.sum_smul]
        _ = ∑ j ∈ S, (p j • X i - p j • X j) := by rw [Finset.sum_sub_distrib]
        _ = ∑ j ∈ S, p j • (X i - X j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [smul_sub]
    rw [heq]
    refine Submodule.sum_mem M (fun j hjS => ?_)
    refine M.smul_mem (p j) ?_
    by_cases hji : j = i0
    · subst j
      by_cases hii : i = i0
      · subst i; simp
      · simpa using hmemD i hiS hii
    · have h1 : X i - X i0 ∈ M := by
        by_cases hii : i = i0
        · subst i; simp
        · exact hmemD i hiS hii
      have h2 : X j - X i0 ∈ M := hmemD j hjS hji
      have : X i - X j = (X i - X i0) - (X j - X i0) := by abel
      rw [this]
      exact M.sub_mem h1 h2
  have hle : Submodule.span ℝ {v : E | ∃ i ∈ S, v = X i - μ} ≤ M := by
    rw [Submodule.span_le]
    rintro v ⟨i, hi, rfl⟩
    exact hgen i hi
  have hfr : Module.finrank ℝ M ≤ D.card := by
    have h := finrank_span_le_card (R := ℝ) (D : Set E)
    have hD : (D : Set E).toFinset = D := by ext x; simp
    rw [hD] at h
    simpa [M] using h
  have hDle : D.card ≤ (S.erase i0).card := Finset.card_image_le
  have herase : (S.erase i0).card = S.card - 1 := Finset.card_erase_of_mem hi0
  have hlefr := Submodule.finrank_mono hle
  omega

lemma four_points_not_in_two_dim (hM855 : M855) {X : Points 7} (hsmall : smallSeven X)
    (p4 : Fin 4 → Fin 7) (hp4 : Function.Injective p4) (u v : E)
    (h : ∀ k, X (p4 k) ∈ Submodule.span ℝ ({u, v} : Set E)) : False := by
  have hfull := (hM855 X hsmall).2.1 p4 hp4
  have hle : Submodule.span ℝ (Set.range (X ∘ p4)) ≤
      Submodule.span ℝ ({u, v} : Set E) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact h k
  have htop : Submodule.span ℝ (Set.range (X ∘ p4)) = ⊤ := hfull
  have hfrle := Submodule.finrank_mono hle
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfrle
  have hcard : ({u, v} : Set E).toFinset.card ≤ 2 := by
    have hsub : ({u, v} : Set E).toFinset ⊆ ({u, v} : Finset E) := by
      intro x hx
      simpa using hx
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have htwo : Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set E)) ≤ 2 :=
    (finrank_span_le_card (R := ℝ) ({u, v} : Set E)).trans hcard
  omega



lemma mem_orthogonal_span {S : Set E} {v : E}
    (h : ∀ u ∈ S, ⟪u, v⟫ = 0) : v ∈ (Submodule.span ℝ S)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
  | smul a x _ hx => simp [inner_smul_left, hx]

/-- The geometric independence statement for seven points satisfying the
small-cap and four-point rank conditions. -/
theorem outer_diag_independent (hM855 : M855) {X : Points 7}
    (hsmall : smallSeven X) (c : Fin 7 → ℝ)
    (houter : ∀ a b : Fin 3, ∑ i, c i * (X i a * X i b) = 0)
    (hvec : (∑ i, c i • X i) = 0) :
    ∀ i, c i = 0 := by
  classical
  have hconf : Configuration X := hsmall.1
  have hcap : MaxLe X sevenCut := hsmall.2.1
  have hunit : ∀ i, ‖X i‖ = 1 := hconf.2
  have hsum : ∑ i, c i = 0 := trace_outer_zero hunit c houter
  by_contra hne
  push_neg at hne
  obtain ⟨i₁, hi₁⟩ := hne
  let cp : Fin 7 → ℝ := fun i => posPart (c i)
  let cn : Fin 7 → ℝ := fun i => negPart (c i)
  have hcp_nonneg : ∀ i, 0 ≤ cp i := fun i => posPart_nonneg _
  have hcn_nonneg : ∀ i, 0 ≤ cn i := fun i => negPart_nonneg _
  have hcp_cn : ∀ i, cp i - cn i = c i := fun i => posPart_sub_negPart _
  let lam : ℝ := ∑ i, cp i
  have hlam_eq : lam = ∑ i, cn i := by
    have h : ∑ i, cp i - ∑ i, cn i = 0 := by
      rw [← Finset.sum_sub_distrib]
      simp only [hcp_cn]
      exact hsum
    linarith
  have hlam_pos : 0 < lam := by
    rcases lt_or_gt_of_ne hi₁ with hneg | hpos
    · have : 0 < cn i₁ := negPart_pos hneg
      have hle : cn i₁ ≤ ∑ i, cn i :=
        Finset.single_le_sum (fun j _ => hcn_nonneg j) (Finset.mem_univ i₁)
      rw [← hlam_eq] at hle
      linarith
    · have : 0 < cp i₁ := posPart_pos hpos
      have hle : cp i₁ ≤ ∑ i, cp i :=
        Finset.single_le_sum (fun j _ => hcp_nonneg j) (Finset.mem_univ i₁)
      linarith
  let p : Fin 7 → ℝ := fun i => cp i / lam
  let q : Fin 7 → ℝ := fun i => cn i / lam
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => div_nonneg (hcp_nonneg i) hlam_pos.le
  have hq_nonneg : ∀ i, 0 ≤ q i := fun i => div_nonneg (hcn_nonneg i) hlam_pos.le
  have hp_sum : ∑ i, p i = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hlam_pos.ne'
  have hq_sum : ∑ i, q i = 1 := by
    simp only [q, ← Finset.sum_div, ← hlam_eq]
    exact div_self hlam_pos.ne'
  have hpq_c : ∀ i, p i - q i = c i / lam := by
    intro i
    simp only [p, q, ← sub_div, hcp_cn i]
  let μ : E := ∑ i, p i • X i
  have hμq : μ = ∑ i, q i • X i := by
    have hdiff : ∑ i, p i • X i - ∑ i, q i • X i = 0 := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∑ i, (p i • X i - q i • X i) = ∑ i, (p i - q i) • X i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [sub_smul]
      rw [h1]
      have hsc : ∑ i, (p i - q i) • X i = lam⁻¹ • ∑ i, c i • X i := by
        calc
          ∑ i, (p i - q i) • X i = ∑ i, (lam⁻¹ * c i) • X i := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hpq_c i, div_eq_mul_inv, mul_comm]
          _ = lam⁻¹ • ∑ i, c i • X i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [smul_smul]
      rw [hsc, hvec, smul_zero]
    exact sub_eq_zero.mp hdiff
  have hmoment : ∀ a b : Fin 3,
      ∑ i, p i * (X i a * X i b) = ∑ i, q i * (X i a * X i b) := by
    intro a b
    have h : ∑ i, p i * (X i a * X i b) - ∑ i, q i * (X i a * X i b) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have h2 : ∑ i, (p i * (X i a * X i b) - q i * (X i a * X i b)) =
          ∑ i, (p i - q i) * (X i a * X i b) := by
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [h2]
      have h3 : ∑ i, (p i - q i) * (X i a * X i b) =
          lam⁻¹ * ∑ i, c i * (X i a * X i b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hpq_c i, div_eq_mul_inv]
        ring
      rw [h3, houter a b, mul_zero]
    exact sub_eq_zero.mp h
  let P : Finset (Fin 7) := Finset.univ.filter (fun i => 0 < c i)
  let N : Finset (Fin 7) := Finset.univ.filter (fun i => c i < 0)
  have hmemP : ∀ i, i ∈ P ↔ 0 < c i := by intro i; simp [P]
  have hmemN : ∀ i, i ∈ N ↔ c i < 0 := by intro i; simp [N]
  have hp_eq_zero_of_nonpos : ∀ i, c i ≤ 0 → p i = 0 := by
    intro i h
    simp only [p, cp, posPart_eq_zero_of_nonpos h, zero_div]
  have hq_eq_zero_of_nonneg : ∀ i, 0 ≤ c i → q i = 0 := by
    intro i h
    simp only [q, cn, negPart_eq_zero_of_nonneg h, zero_div]
  have hp_pos_of_mem : ∀ i ∈ P, 0 < p i := by
    intro i hi
    have hci : 0 < c i := (hmemP i).mp hi
    exact div_pos (posPart_pos hci) hlam_pos
  have hq_pos_of_mem : ∀ i ∈ N, 0 < q i := by
    intro i hi
    have hci : c i < 0 := (hmemN i).mp hi
    exact div_pos (negPart_pos hci) hlam_pos
  have hp_out : ∀ i ∉ P, p i = 0 := by
    intro i hi
    exact hp_eq_zero_of_nonpos i (le_of_not_gt (by simpa [hmemP] using hi))
  have hq_out : ∀ i ∉ N, q i = 0 := by
    intro i hi
    exact hq_eq_zero_of_nonneg i (le_of_not_gt (by simpa [hmemN] using hi))
  have hP_ne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hcp0 : ∀ i, cp i = 0 := by
      intro i
      by_cases hpos : 0 < c i
      · have hiP : i ∈ P := (hmemP i).mpr hpos
        rw [h] at hiP; simp at hiP
      · push_neg at hpos
        exact posPart_eq_zero_of_nonpos hpos
    have : lam = 0 := by simp [lam, hcp0]
    linarith
  have hN_ne : N.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hcn0 : ∀ i, cn i = 0 := by
      intro i
      by_cases hneg : c i < 0
      · have hiN : i ∈ N := (hmemN i).mpr hneg
        rw [h] at hiN; simp at hiN
      · push_neg at hneg
        exact negPart_eq_zero_of_nonneg hneg
    have : lam = 0 := by rw [hlam_eq]; simp [hcn0]
    linarith
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    have h1 : 0 < c a := (hmemP a).mp ha
    have h2 : c b < 0 := (hmemN b).mp hb
    subst hab
    linarith
  have hcardPN : P.card + N.card ≤ 7 := by
    have h := Finset.card_union_of_disjoint hdisj
    have hle := Finset.card_le_univ (P ∪ N)
    rw [Fintype.card_fin] at hle
    omega
  let Wp : Submodule ℝ E := Submodule.span ℝ {v : E | ∃ i ∈ P, v = X i - μ}
  let Wn : Submodule ℝ E := Submodule.span ℝ {v : E | ∃ i ∈ N, v = X i - μ}
  have horth : Wpᗮ = Wnᗮ := by
    apply le_antisymm
    · intro v hv
      rw [Submodule.mem_orthogonal] at hv
      refine mem_orthogonal_span ?_
      rintro u ⟨j, hjN, rfl⟩
      have hvP : ∀ i ∈ P, ⟪X i - μ, v⟫ = 0 :=
        fun i hi => hv _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      have hvp : ∑ i, p i * (⟪X i - μ, v⟫)^2 = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        by_cases hi : i ∈ P
        · simp [hvP i hi]
        · have hp0 : p i = 0 := hp_out i hi
          simp [hp0]
      have hvq : ∑ i, q i * (⟪X i - μ, v⟫)^2 = 0 := by
        have hvp' := variance_formula X p hp_sum μ rfl v
        have hvq' := variance_formula X q hq_sum μ hμq v
        have hweq := weighted_inner_sq_eq hmoment v
        calc
          ∑ i, q i * (⟪X i - μ, v⟫)^2
              = ∑ i, q i * (⟪X i, v⟫)^2 - (⟪μ, v⟫)^2 := hvq'
          _ = ∑ i, p i * (⟪X i, v⟫)^2 - (⟪μ, v⟫)^2 := by rw [← hweq]
          _ = ∑ i, p i * (⟪X i - μ, v⟫)^2 := hvp'.symm
          _ = 0 := hvp
      have hqj : 0 < q j := hq_pos_of_mem j hjN
      have hterm : q j * (⟪X j - μ, v⟫)^2 = 0 := by
        have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin 7)),
            0 ≤ q k * (⟪X k - μ, v⟫)^2 := by
          intro k _
          exact mul_nonneg (hq_nonneg k) (sq_nonneg _)
        have hle : q j * (⟪X j - μ, v⟫)^2 ≤ 0 := by
          have := Finset.single_le_sum hnonneg (Finset.mem_univ j)
          linarith
        exact le_antisymm hle (hnonneg j (Finset.mem_univ j))
      have hsq : (⟪X j - μ, v⟫)^2 = 0 :=
        (mul_eq_zero.mp hterm).resolve_left hqj.ne'
      exact sq_eq_zero_iff.mp hsq
    · intro v hv
      rw [Submodule.mem_orthogonal] at hv
      refine mem_orthogonal_span ?_
      rintro u ⟨i, hiP, rfl⟩
      have hvN : ∀ j ∈ N, ⟪X j - μ, v⟫ = 0 :=
        fun j hj => hv _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      have hvq : ∑ j, q j * (⟪X j - μ, v⟫)^2 = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        by_cases hj : j ∈ N
        · simp [hvN j hj]
        · have hq0 : q j = 0 := hq_out j hj
          simp [hq0]
      have hvp : ∑ j, p j * (⟪X j - μ, v⟫)^2 = 0 := by
        have hvp' := variance_formula X p hp_sum μ rfl v
        have hvq' := variance_formula X q hq_sum μ hμq v
        have hweq := weighted_inner_sq_eq hmoment v
        calc
          ∑ j, p j * (⟪X j - μ, v⟫)^2
              = ∑ j, p j * (⟪X j, v⟫)^2 - (⟪μ, v⟫)^2 := hvp'
          _ = ∑ j, q j * (⟪X j, v⟫)^2 - (⟪μ, v⟫)^2 := by rw [hweq]
          _ = ∑ j, q j * (⟪X j - μ, v⟫)^2 := hvq'.symm
          _ = 0 := hvq
      have hpi : 0 < p i := hp_pos_of_mem i hiP
      have hterm : p i * (⟪X i - μ, v⟫)^2 = 0 := by
        have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin 7)),
            0 ≤ p k * (⟪X k - μ, v⟫)^2 := by
          intro k _
          exact mul_nonneg (hp_nonneg k) (sq_nonneg _)
        have hle : p i * (⟪X i - μ, v⟫)^2 ≤ 0 := by
          have := Finset.single_le_sum hnonneg (Finset.mem_univ i)
          linarith
        exact le_antisymm hle (hnonneg i (Finset.mem_univ i))
      have hsq : (⟪X i - μ, v⟫)^2 = 0 :=
        (mul_eq_zero.mp hterm).resolve_left hpi.ne'
      exact sq_eq_zero_iff.mp hsq
  have hW : Wp = Wn := by
    have h1 : Wpᗮᗮ = Wnᗮᗮ := by rw [horth]
    rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h1
  have hfrP : Module.finrank ℝ Wp ≤ P.card - 1 := by
    have := finrank_affine_span_le (X := X) p P hP_ne hp_sum hp_out
    simpa [Wp] using this
  have hfrN : Module.finrank ℝ Wp ≤ N.card - 1 := by
    have h := finrank_affine_span_le (X := X) q N hN_ne hq_sum hq_out
    have h' : Module.finrank ℝ (Submodule.span ℝ {v : E | ∃ i ∈ N,
        v = X i - (∑ j, q j • X j)}) ≤ N.card - 1 := h
    rw [← hμq] at h'
    have hW' : Wn = Wp := hW.symm
    rw [← hW']
    simpa [Wn] using h'
  have hfr_le_two : Module.finrank ℝ Wp ≤ 2 := by
    have hPpos : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
    have hNpos : 1 ≤ N.card := Finset.card_pos.mpr hN_ne
    omega
  have hd_cases : Module.finrank ℝ Wp = 0 ∨ Module.finrank ℝ Wp = 1 ∨
      Module.finrank ℝ Wp = 2 := by omega
  rcases hd_cases with hd0 | hd1 | hd2
  · have hbot : Wp = ⊥ := Submodule.finrank_eq_zero.mp hd0
    have hbotN : Wn = ⊥ := by rw [← hW]; exact hbot
    obtain ⟨i, hiP⟩ := hP_ne
    obtain ⟨j, hjN⟩ := hN_ne
    have hXi : X i = μ := by
      have hmem : X i - μ ∈ Wp := Submodule.subset_span ⟨i, hiP, rfl⟩
      rw [hbot] at hmem
      exact sub_eq_zero.mp (by simpa using hmem)
    have hXj : X j = μ := by
      have hmem : X j - μ ∈ Wn := Submodule.subset_span ⟨j, hjN, rfl⟩
      rw [hbotN] at hmem
      exact sub_eq_zero.mp (by simpa using hmem)
    have hij : i ≠ j := by
      intro h
      subst h
      have h1 := (hmemP i).mp hiP
      have h2 := (hmemN i).mp hjN
      linarith
    exact hij (hconf.1 (hXi.trans hXj.symm))
  · let b : Module.Basis (Fin 1) ℝ Wp :=
      (Module.finBasis ℝ Wp).reindex (finCongr hd1)
    let v : E := (b 0).val
    have hv_ne : v ≠ 0 := by
      intro hv0
      exact (b.ne_zero 0) (Subtype.ext hv0)
    have hmem_span : ∀ i ∈ P ∪ N, X i ∈ Submodule.span ℝ ({μ, v} : Set E) := by
      intro i hi
      have hgen : X i - μ ∈ Wp := by
        rcases Finset.mem_union.mp hi with hiP | hiN
        · exact Submodule.subset_span ⟨i, hiP, rfl⟩
        · rw [hW]
          exact Submodule.subset_span ⟨i, hiN, rfl⟩
      let w : Wp := ⟨X i - μ, hgen⟩
      have hrepr := b.sum_repr w
      rw [Fin.sum_univ_one] at hrepr
      have hscalar : X i - μ = (b.repr w 0) • v := by
        have := congrArg Subtype.val hrepr
        simpa [w, v] using this.symm
      have hXi : X i = μ + (b.repr w 0) • v := by
        rw [← hscalar]; abel
      rw [hXi]
      refine Submodule.add_mem _ (Submodule.subset_span ?_) (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      · simp
      · simp
    have hPcard : 2 ≤ P.card := by
      have := hfrP
      have hpos : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
      omega
    have hNcard : 2 ≤ N.card := by
      have := hfrN
      have hpos : 1 ≤ N.card := Finset.card_pos.mpr hN_ne
      omega
    have hUcard : 4 ≤ (P ∪ N).card := by
      have h := Finset.card_union_of_disjoint hdisj
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hUcard
    let e : T ≃ Fin 4 := (Finset.equivFin T).trans (finCongr hTcard)
    let p4 : Fin 4 → Fin 7 := fun k => (e.symm k).val
    have hp4 : Function.Injective p4 := by
      intro a b hab
      have h1 : e.symm a = e.symm b := Subtype.ext hab
      exact e.symm.injective h1
    have hmem4 : ∀ k, X (p4 k) ∈ Submodule.span ℝ ({μ, v} : Set E) :=
      fun k => hmem_span (p4 k) (hTsub (e.symm k).property)
    exact four_points_not_in_two_dim hM855 hsmall p4 hp4 μ v hmem4
  · have hPcard : 3 ≤ P.card := by
      have := hfrP
      have hpos : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
      omega
    have hNcard : 3 ≤ N.card := by
      have := hfrN
      have hpos : 1 ≤ N.card := Finset.card_pos.mpr hN_ne
      omega
    have hUcard : 5 ≤ (P ∪ N).card := by
      have h := Finset.card_union_of_disjoint hdisj
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hUcard
    let e : T ≃ Fin 5 := (Finset.equivFin T).trans (finCongr hTcard)
    let p5 : Fin 5 → Fin 7 := fun k => (e.symm k).val
    have hp5 : Function.Injective p5 := by
      intro a b hab
      have h1 : e.symm a = e.symm b := Subtype.ext hab
      exact e.symm.injective h1
    have hfr_orth : Module.finrank ℝ Wpᗮ = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal Wp (𝕜 := ℝ)
      rw [finrank_euclideanSpace_fin] at hsum
      omega
    let borth : Module.Basis (Fin 1) ℝ Wpᗮ :=
      (Module.finBasis ℝ Wpᗮ).reindex (finCongr hfr_orth)
    let u : E := (borth 0).val
    have hu_ne : u ≠ 0 := by
      intro hu0
      exact (borth.ne_zero 0) (Subtype.ext hu0)
    have hu_orth : u ∈ Wpᗮ := (borth 0).property
    let D : Points 5 := fun k => X (p5 k)
    have hD : Configuration D :=
      ⟨hconf.1.comp hp5, fun k => hconf.2 (p5 k)⟩
    have hcapD : MaxLe D sevenCut := by
      intro i j hij
      exact Cap.maxLe_ne hcap (p5 i) (p5 j) (fun h => (ne_of_lt hij) (hp5 h))
    have hheight : ∀ k, ⟪D k, u⟫ = ⟪μ, u⟫ := by
      intro k
      have hgen : X (p5 k) - μ ∈ Wp := by
        have hk := hTsub (e.symm k).property
        rcases Finset.mem_union.mp hk with hP | hN
        · exact Submodule.subset_span ⟨p5 k, hP, rfl⟩
        · rw [hW]
          exact Submodule.subset_span ⟨p5 k, hN, rfl⟩
      have h0 : ⟪X (p5 k) - μ, u⟫ = 0 := by
        rw [Submodule.mem_orthogonal] at hu_orth
        exact hu_orth _ hgen
      rw [inner_sub_left] at h0
      exact sub_eq_zero.mp h0
    exact Cap.no_five_affine_plane D hD hcapD u hu_ne ⟪μ, u⟫ hheight

end Sphere.Proofs.M864Work
