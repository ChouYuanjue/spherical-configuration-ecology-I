import SphereTasks.Part2
import SphereTasks.Part8E
import Mathlib.Data.Sym.Card

namespace Sphere.Proofs
open Sphere.Tasks MeasureTheory
open scoped RealInnerProductSpace BigOperators

private def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2

private theorem cardEdges (n : ℕ) : (edges n).card = n.choose 2 := by
  classical
  let e (p : {p // p ∈ edges n}) : {a : Sym2 (Fin n) // ¬a.IsDiag} :=
    ⟨s(p.val.1,p.val.2), fun h => ((Finset.mem_filter.mp p.property).2).ne
      (Sym2.mk_isDiag_iff.mp h)⟩
  have hinj : Function.Injective e := by
    intro p q hpq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hpq) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Subtype.ext (Prod.ext h₁ h₂)
    · have hp := (Finset.mem_filter.mp p.property).2
      have hq := (Finset.mem_filter.mp q.property).2
      exact (lt_asymm hp (h₂ ▸ h₁ ▸ hq)).elim
  have hsur : Function.Surjective e := by
    intro ⟨p,hp⟩
    induction p using Sym2.inductionOn with
    | _ i j =>
      have hij : i ≠ j := fun h => hp (Sym2.mk_isDiag_iff.mpr h)
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,rfl⟩
      · exact ⟨⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,
          Subtype.ext Sym2.eq_swap⟩
  have H := Fintype.card_congr (Equiv.ofBijective e ⟨hinj,hsur⟩)
  rwa [Fintype.card_coe, Sym2.card_subtype_not_diag, Fintype.card_fin] at H

private theorem sumEdges {n : ℕ} (g : Fin n → Fin n → ℝ) :
    (∑ e ∈ edges n, g e.1 e.2) =
       ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j := by
  simp only [edges, Finset.sum_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product]

private theorem innerLtOne {n : ℕ} {X : Points n} (hX : Configuration X) {i j}
    (hij : i < j) : ⟪X i,X j⟫ < 1 := by
  have hp : 0 < ‖X i-X j‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hX.1.ne hij.ne)))
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, hX.2 i, real_inner_self_eq_norm_sq, hX.2 j,
    real_inner_comm (X i) (X j)] at hp
  linarith

private theorem innerSumBound {n : ℕ} (X : Points n) (hX : Configuration X) :
    -(n : ℝ)/2 ≤ ∑ e ∈ edges n, ⟪X e.1,X e.2⟫ := by
  rw [sumEdges (fun i j => ⟪X i,X j⟫)]
  have hd (i : Fin n) : ⟪X i,X i⟫ = 1 := by simp [hX.2 i]
  have H : 0 ≤ ⟪(∑ i, X i), (∑ i, X i)⟫ := real_inner_self_nonneg
  simp only [sum_inner, inner_sum] at H
  have hrow (i : Fin n) : ∑ j, ⟪X i,X j⟫ =
      1 + (∑ j, if i < j then ⟪X i,X j⟫ else 0) +
      (∑ j, if j < i then ⟪X i,X j⟫ else 0) := by
    have hdiag : (∑ j : Fin n, if i = j then ⟪X i,X j⟫ else 0) = 1 := by
      simp [hX.2 i]
    rw [← hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  have hswap : (∑ i, ∑ j, if j < i then ⟪X i,X j⟫ else 0) =
      ∑ i, ∑ j, if i < j then ⟪X i,X j⟫ else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (X j) (X i)]
  rw [Finset.sum_comm] at H
  simp_rw [hrow] at H
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hswap] at H
  simp only [Finset.sum_filter]
  linarith

private theorem tangentExp (s x y : ℝ) :
    expPot s y + s * expPot s y * (x-y) ≤ expPot s x := by
  have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*(x-y)))
    (Real.exp_pos (s*y)).le
  rw [← Real.exp_add, show s*y+s*(x-y) = s*x by ring] at H
  unfold expPot
  nlinarith only [H, show Real.exp (s*y)*(s*(x-y)+1) =
    Real.exp (s*y) + s * Real.exp (s*y) * (x-y) by ring]

theorem verifiedM829 (_hM201 : M201) (_hM202 : M202) : M829 := by
  classical
  intro n X Y r μ hn hX hY hr hr1 hrmax hμ
  simp only
  let p : ℝ := n.choose 2
  let u : ℝ := (-(n:ℝ)/2-r)/(p-1)
  have hpNat : 3 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
  have hp : 1 < p := by dsimp [p]; exact_mod_cast (by omega : 1 < n.choose 2)
  have hu : u < 0 := div_neg_of_neg_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  have hu1 : u < 1 := hu.trans (by norm_num)
  let val (Z : Points n) (e : Fin n × Fin n) := ⟪Z e.1,Z e.2⟫
  have hval (Z : Points n) (hZ : Configuration Z) (e) (he : e ∈ edges n) :
      val Z e < 1 := innerLtOne hZ (Finset.mem_filter.mp he).2
  have hent (Z : Points n) (g : ℝ → ℝ) :
      Energy (dot g) Z = ∑ e ∈ edges n, g (val Z e) := (sumEdges _).symm
  have hInt (Z : Points n) (hZ : Configuration Z) :
      Integrable (fun s => ∑ e ∈ edges n, expPot s (val Z e)) μ :=
    integrable_finsetSum _ fun e he => hμ.2.2 _ (hval Z hZ e he)
  have hIntEq (Z : Points n) (hZ : Configuration Z) :
      (∫ s, ∑ e ∈ edges n, expPot s (val Z e) ∂μ) =
        Energy (dot (Laplace μ)) Z := by
    rw [integral_finsetSum _ (fun e he => hμ.2.2 _ (hval Z hZ e he)), hent]
    rfl
  let B (s : ℝ) := expPot s r + (p-1)*expPot s u
  have hB : Integrable B μ := (hμ.2.2 r hr1).add ((hμ.2.2 u hu1).const_mul (p-1))
  have hBEq : (∫ s, B s ∂μ) = Laplace μ r + (p-1)*Laplace μ u := by
    unfold B Laplace
    rw [integral_add (hμ.2.2 r hr1) ((hμ.2.2 u hu1).const_mul _), integral_const_mul]
  have shift (s x : ℝ) : expPot s r * expPot s (x-r) = expPot s x := by
    unfold expPot
    rw [← Real.exp_add]
    congr 1
    ring
  have hEq : (fun s => expPot s r * (1 + (p-1)*expPot s (u-r) -
      Energy (dot (fun t => expPot s (t-r))) Y)) =
      fun s => B s - ∑ e ∈ edges n, expPot s (val Y e) := by
    funext s
    rw [hent]
    simp only [B, mul_sub, mul_add, mul_one, Finset.mul_sum]
    rw [show expPot s r * ((p-1)*expPot s (u-r)) = (p-1)*expPot s r*expPot s (u-r) by ring,
      mul_assoc, shift]
    simp only [shift]
  change (∫ s, expPot s r * (1 + (p-1)*expPot s (u-r) -
    Energy (dot (fun t => expPot s (t-r))) Y) ∂μ) = marginA Y r (Laplace μ) ∧ _
  rw [hEq, integral_sub hB (hInt Y hY), hBEq, hIntEq Y hY]
  refine ⟨rfl, fun hstrict => ?_⟩
  have hnE : (edges n).Nonempty := Finset.card_pos.mp (by rw [cardEdges]; omega)
  have hset : InnerValues X = val X '' (↑(edges n) : Set (Fin n × Fin n)) := by
    ext t
    constructor
    · rintro ⟨i,j,hij,rfl⟩
      exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩
    · rintro ⟨⟨i,j⟩,hij,rfl⟩
      exact ⟨i,j,(Finset.mem_filter.mp hij).2,rfl⟩
  obtain ⟨e,he,hev⟩ := hset ▸
    (show maxDot X ∈ InnerValues X from
      Set.Nonempty.csSup_mem (by rw [hset]; exact (show (↑(edges n) : Set (Fin n × Fin n)).Nonempty from hnE).image _) (by rw [hset]; exact (edges n).finite_toSet.image _))
  have hea : r ≤ val X e := hev ▸ hrmax
  let T := (edges n).erase e
  have hT : (T.card : ℝ) = p-1 := by
    dsimp [T,p]
    rw [Finset.card_erase_of_mem he, cardEdges, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum : -(n:ℝ)/2 ≤ (∑ j ∈ T, val X j) + val X e := by
    rw [show (∑ j ∈ T, val X j) + val X e = ∑ j ∈ edges n, val X j from
      Finset.sum_erase_add _ _ he]
    exact innerSumBound X hX
  have hpu : (p-1)*u = -(n:ℝ)/2-r := by
    dsimp [u]
    field_simp
  have hpt (s : ℝ) (hs : 0 ≤ s) : B s ≤ ∑ j ∈ edges n, expPot s (val X j) := by
    have hbase := tangentExp s (val X e) r
    have hrest := Finset.sum_le_sum (s := T) fun j _ => tangentExp s (val X j) u
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hT] at hrest
    have hpos : 0 ≤ s * expPot s u := by unfold expPot; positivity
    have hmono : s * expPot s u ≤ s * expPot s r :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hu.le.trans hr.le) hs)) hs
    have H₁ := mul_le_mul_of_nonneg_left
      (show 0 ≤ (∑ j ∈ T, val X j) + val X e - r - (p-1)*u by linarith)
      hpos
    have H₂ := mul_le_mul_of_nonneg_right hmono (sub_nonneg.mpr hea)
    rw [← Finset.sum_erase_add _ _ he]
    dsimp [B]
    linarith only [hbase, hrest, H₁, H₂]
  have hae : ∀ᵐ s ∂μ, 0 ≤ s := by
    have H : ∀ᵐ s ∂μ, s ∉ Set.Iic (0 : ℝ) := by
      rw [ae_iff]
      rw [show {a : ℝ | ¬ a ∉ Set.Iic 0} = Set.Iic 0 by ext a; simp]
      exact hμ.2.1
    exact H.mono fun s hs => le_of_lt (lt_of_not_ge hs)
  have hbound := integral_mono_ae hB (hInt X hX) (hae.mono hpt)
  rw [hBEq, hIntEq X hX] at hbound
  linarith
end Sphere.Proofs
