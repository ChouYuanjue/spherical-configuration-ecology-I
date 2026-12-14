import SphereWork.M605.PolyOps
import SphereWork.M605.Combinatorics

namespace Sphere.Work.M605

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

lemma fBlock_center_term_nonneg (hM601 : M601) {n k : ℕ} {Y : Points 7} (hUnit : UnitPoints Y)
    (c : Fin 7) {den : ℤ} {Ms : List (List ℤ)}
    (hpsd : ∀ w : Fin n → ℝ,
      0 ≤ ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) * w a * w b) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7,
      (∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
        ⟪Y c, Y j⟫ ^ a.val * ⟪Y c, Y l⟫ ^ b.val) *
      projectedPower ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ k := by
  have hp := hM601 7 n k Y c
    (fun a b => (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ)) hUnit hpsd
  have hswap : (∑ j : Fin 7, ∑ l : Fin 7,
      (∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
        ⟪Y c, Y j⟫ ^ a.val * ⟪Y c, Y l⟫ ^ b.val) *
      projectedPower ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ k) =
      ∑ j : Fin 7, ∑ l : Fin 7, ∑ a : Fin n, ∑ b : Fin n,
        (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
          ⟪Y c, Y j⟫ ^ a.val * ⟪Y c, Y l⟫ ^ b.val *
          projectedPower ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ k := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_mul ..
  rw [hswap]
  exact hp

lemma cap_points_bounds (X : Points 7) (hcfg : Configuration X) (p q : Fin 7) (hpq : p < q)
    (a b : ℝ) (ha_ge : -(1 : ℝ) ≤ a) (hlo : a ≤ ⟪X p, X q⟫) (hhi : ⟪X p, X q⟫ ≤ b)
    (hmin : ∀ i j : Fin 7, i < j → ⟪X p, X q⟫ ≤ ⟪X i, X j⟫) :
    let σ := pairPerm p q
    let Y : Points 7 := X ∘ σ
    let u : Fin 7 → Fin 7 → ℝ := fun i j => ⟪Y i, Y j⟫
    UnitPoints Y ∧
    (∀ i j : Fin 7, u i j = u j i) ∧
    (∀ i : Fin 7, u i i = 1) ∧
    (a ≤ u 0 1 ∧ u 0 1 ≤ b) ∧
    (∀ i j : Fin 7, i ≠ j → a ≤ u i j ∧ u i j < 1) ∧
    (∀ x y z : Fin 7, x ≠ y → x ≠ z → y ≠ z →
      0 ≤ 1 - u x y ^ 2 - u x z ^ 2 - u y z ^ 2 + 2 * u x y * u x z * u y z) := by
  intro σ Y u
  have hUnitX : UnitPoints X := hcfg.2
  have hInjX : Function.Injective X := hcfg.1
  have hUnitY : UnitPoints Y := fun i => hUnitX (σ i)
  have hInjY : Function.Injective Y := hInjX.comp σ.injective
  have hsym : ∀ i j : Fin 7, u i j = u j i := fun i j => real_inner_comm (Y j) (Y i)
  have hdiag : ∀ i : Fin 7, u i i = 1 := fun i => by simp [u, hUnitY i]
  have h01 : u 0 1 = ⟪X p, X q⟫ := by
    simp only [u, Y, Function.comp_apply, σ]
    rw [pairPerm_zero hpq.ne, pairPerm_one hpq.ne]
  have hpair : ∀ i j : Fin 7, i ≠ j → a ≤ u i j ∧ u i j < 1 := by
    intro i j hij
    have hlt : u i j < 1 := inner_lt_one_of_ne (hUnitY i) (hUnitY j) (hInjY.ne hij)
    have hsij : σ i ≠ σ j := σ.injective.ne hij
    have hge : a ≤ u i j := by
      rcases lt_or_gt_of_ne hsij with h1 | h2
      · exact le_trans hlo (hmin (σ i) (σ j) h1)
      · rw [hsym i j]; exact le_trans hlo (hmin (σ j) (σ i) h2)
    exact ⟨hge, hlt⟩
  have hdet : ∀ x y z : Fin 7, x ≠ y → x ≠ z → y ≠ z →
      0 ≤ 1 - u x y ^ 2 - u x z ^ 2 - u y z ^ 2 + 2 * u x y * u x z * u y z := by
    intro x y z _hxy _hxz hyz
    have hyz_bd := hpair y z hyz
    exact dot_gram_nonneg_le (hUnitY x) (hUnitY y) (hUnitY z) (le_trans ha_ge hyz_bd.1) hyz_bd.2 rfl
  exact ⟨hUnitY, hsym, hdiag, ⟨h01 ▸ hlo, h01 ▸ hhi⟩, hpair, hdet⟩

lemma cap_conclude (X : Points 7) (p q : Fin 7) (hpq : p < q)
    (HA HB HC : ℝ → ℝ)
    (hHA : ∀ t : ℝ, (-1 : ℝ) ≤ t → t ≤ (-99 : ℝ) / 100 → HA t ≤ rieszTwo t ∧ (HA t = rieszTwo t → t = -1))
    (hHB : ∀ t : ℝ, (-1 : ℝ) ≤ t → t < 1 → HB t ≤ rieszTwo t ∧ (HB t = rieszTwo t → t = 0))
    (hHC : ∀ t : ℝ, (-1 : ℝ) ≤ t → t < 1 → HC t ≤ rieszTwo t ∧ (HC t = rieszTwo t → t = pentCos ∨ t = pentFar))
    (h01 : (-1 : ℝ) ≤ ⟪(X ∘ pairPerm p q) 0, (X ∘ pairPerm p q) 1⟫ ∧
      ⟪(X ∘ pairPerm p q) 0, (X ∘ pairPerm p q) 1⟫ ≤ (-99 : ℝ) / 100)
    (hpair : ∀ i j : Fin 7, i ≠ j →
      (-1 : ℝ) ≤ ⟪(X ∘ pairPerm p q) i, (X ∘ pairPerm p q) j⟫ ∧
      ⟪(X ∘ pairPerm p q) i, (X ∘ pairPerm p q) j⟫ < 1)
    (hsum : (41 : ℝ) / 4 ≤ HA ⟪(X ∘ pairPerm p q) 0, (X ∘ pairPerm p q) 1⟫ +
      (∑ pq ∈ B_pairs, HB ⟪(X ∘ pairPerm p q) pq.1, (X ∘ pairPerm p q) pq.2⟫) +
      (∑ pq ∈ G_pairs, HC ⟪(X ∘ pairPerm p q) pq.1, (X ∘ pairPerm p q) pq.2⟫)) :
    (41 : ℝ) / 4 ≤ Energy (dot rieszTwo) X ∧
      (Energy (dot rieszTwo) X = (41 : ℝ) / 4 → pentEqualities X) := by
  let Y := X ∘ pairPerm p q
  let u : Fin 7 → Fin 7 → ℝ := fun i j => ⟪Y i, Y j⟫
  have hE' : Energy (dot rieszTwo) X = ∑ pq ∈ S2_set, rieszTwo (u pq.1 pq.2) := by
    rw [← energy_perm X (pairPerm p q)]
    unfold Energy dot S2_set
    simp only [u, Y, Finset.sum_filter, Fintype.sum_prod_type]
  have hE : Energy (dot rieszTwo) X =
      rieszTwo (u 0 1) + (∑ pq ∈ B_pairs, rieszTwo (u pq.1 pq.2)) + ∑ pq ∈ G_pairs, rieszTwo (u pq.1 pq.2) := by
    rw [hE', sum_S2_split (fun i j => rieszTwo (u i j))]
  have hA := hHA (u 0 1) h01.1 h01.2
  have hB_mem : ∀ pq ∈ B_pairs, HB (u pq.1 pq.2) ≤ rieszTwo (u pq.1 pq.2) ∧ (HB (u pq.1 pq.2) = rieszTwo (u pq.1 pq.2) → u pq.1 pq.2 = 0) := by
    intro pq hpq
    have hne : pq.1 ≠ pq.2 := (by decide +kernel : ∀ x ∈ B_pairs, x.1 ≠ x.2) pq hpq
    exact hHB _ (hpair _ _ hne).1 (hpair _ _ hne).2
  have hG_mem : ∀ pq ∈ G_pairs, HC (u pq.1 pq.2) ≤ rieszTwo (u pq.1 pq.2) ∧
      (HC (u pq.1 pq.2) = rieszTwo (u pq.1 pq.2) → u pq.1 pq.2 = pentCos ∨ u pq.1 pq.2 = pentFar) := by
    intro pq hpq
    have hne : pq.1 ≠ pq.2 := (by decide +kernel : ∀ x ∈ G_pairs, x.1 ≠ x.2) pq hpq
    exact hHC _ (hpair _ _ hne).1 (hpair _ _ hne).2
  have hBsum : ∑ pq ∈ B_pairs, HB (u pq.1 pq.2) ≤ ∑ pq ∈ B_pairs, rieszTwo (u pq.1 pq.2) :=
    Finset.sum_le_sum fun pq hpq => (hB_mem pq hpq).1
  have hGsum : ∑ pq ∈ G_pairs, HC (u pq.1 pq.2) ≤ ∑ pq ∈ G_pairs, rieszTwo (u pq.1 pq.2) :=
    Finset.sum_le_sum fun pq hpq => (hG_mem pq hpq).1
  refine ⟨by linarith [hE, hsum, hA.1, hBsum, hGsum], fun hEq => ?_⟩
  have hA_eq : HA (u 0 1) = rieszTwo (u 0 1) := by linarith [hE, hsum, hA.1, hBsum, hGsum, hEq]
  have hB_diff0 : ∑ pq ∈ B_pairs, (rieszTwo (u pq.1 pq.2) - HB (u pq.1 pq.2)) = 0 := by
    rw [Finset.sum_sub_distrib]; linarith [hE, hsum, hA.1, hBsum, hGsum, hEq]
  have hG_diff0 : ∑ pq ∈ G_pairs, (rieszTwo (u pq.1 pq.2) - HC (u pq.1 pq.2)) = 0 := by
    rw [Finset.sum_sub_distrib]; linarith [hE, hsum, hA.1, hBsum, hGsum, hEq]
  have hu01 : u 0 1 = -1 := hA.2 hA_eq
  have hB0 : ∀ pq ∈ B_pairs, u pq.1 pq.2 = 0 := fun pq hpq =>
    (hB_mem pq hpq).2 (eq_of_sub_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg (fun x hx => sub_nonneg.mpr (hB_mem x hx).1)).mp hB_diff0 pq hpq)).symm
  have hG0 : ∀ pq ∈ G_pairs, u pq.1 pq.2 = pentCos ∨ u pq.1 pq.2 = pentFar := fun pq hpq =>
    (hG_mem pq hpq).2 (eq_of_sub_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg (fun x hx => sub_nonneg.mpr (hG_mem x hx).1)).mp hG_diff0 pq hpq)).symm
  have hY0 : Y 0 = X p := by dsimp [Y]; rw [pairPerm_zero hpq.ne]
  have hY1 : Y 1 = X q := by dsimp [Y]; rw [pairPerm_one hpq.ne]
  have h_ge2 : ∀ k : Fin 7, k ≠ p → k ≠ q → 2 ≤ ((pairPerm p q).symm k).val := by
    intro k hkp hkq
    by_contra hk2
    have hklt : ((pairPerm p q).symm k).val < 2 := Nat.lt_of_not_ge hk2
    have hkm : pairPerm p q ((pairPerm p q).symm k) = k := Equiv.apply_symm_apply _ k
    have h01' : (pairPerm p q).symm k = 0 ∨ (pairPerm p q).symm k = 1 := by
      simp only [Fin.ext_iff]; omega
    rcases h01' with h0 | h1
    · rw [h0, pairPerm_zero hpq.ne] at hkm; exact hkp hkm.symm
    · rw [h1, pairPerm_one hpq.ne] at hkm; exact hkq hkm.symm
  refine ⟨p, q, hpq, ?_, ?_, ?_⟩
  · simpa [u, hY0, hY1] using hu01
  · intro k hkp hkq
    let mk := (pairPerm p q).symm k
    have hmk : 2 ≤ mk.val := h_ge2 k hkp hkq
    have hYm : Y mk = X k := congrArg X (Equiv.apply_symm_apply _ k)
    have hmemB : (0, mk) ∈ B_pairs ∧ (1, mk) ∈ B_pairs := by
      have aux : ∀ x : Fin 7, 2 ≤ x.val → (0, x) ∈ B_pairs ∧ (1, x) ∈ B_pairs := by decide +kernel
      exact aux mk hmk
    exact ⟨by rw [← hY0, ← hYm]; exact hB0 (0, mk) hmemB.1, by rw [← hY1, ← hYm]; exact hB0 (1, mk) hmemB.2⟩
  · intro k l hkp hkq hlp hlq hkl
    let mk := (pairPerm p q).symm k
    let ml := (pairPerm p q).symm l
    have hmk : 2 ≤ mk.val := h_ge2 k hkp hkq
    have hml : 2 ≤ ml.val := h_ge2 l hlp hlq
    have hne : mk ≠ ml := (pairPerm p q).symm.injective.ne hkl.ne
    have hYk : Y mk = X k := congrArg X (Equiv.apply_symm_apply _ k)
    have hYl : Y ml = X l := congrArg X (Equiv.apply_symm_apply _ l)
    have hmemG : ∀ a b : Fin 7, 2 ≤ a.val → 2 ≤ b.val → a < b → (a, b) ∈ G_pairs := by decide +kernel
    rcases lt_or_gt_of_ne hne with h12 | h21
    · rw [← hYk, ← hYl]; exact hG0 (mk, ml) (hmemG mk ml hmk hml h12)
    · rw [← hYk, ← hYl, real_inner_comm]; exact hG0 (ml, mk) (hmemG ml mk hml hmk h21)

end Sphere.Work.M605
