import SphereTasks.Part1B
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Analysis.InnerProductSpace.GramMatrix

open scoped BigOperators RealInnerProductSpace
open Sphere Sphere.Tasks
namespace Sphere.Proofs

private lemma coordinate_inner_bound {n : ℕ} (X : Points n) (i : Fin n) (b : Fin 3 ↪ Fin n)
    (u : Vec 3) (hu : ∀ j, |u j| ≤ 1) (hrep : X i = ∑ j, u j • X (b j))
    (hunit : ‖X i‖ = 1) : ∃ j, (1:ℝ)/3 ≤ |⟪X (b j), X i⟫| := by
  classical
  by_contra hn
  push_neg at hn
  have hinner : (⟪X i,X i⟫ : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hunit]; norm_num
  have hsum : (∑ j, u j * ⟪X (b j), X i⟫) = 1 := by
    have h := congrArg (fun z : E => (⟪z,X i⟫ : ℝ)) hrep
    simp only [sum_inner, inner_smul_left, starRingEnd_apply, star_trivial] at h
    linarith
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have t0 := abs_mul (u 0) (⟪X (b 0), X i⟫ : ℝ)
  have t1 := abs_mul (u 1) (⟪X (b 1), X i⟫ : ℝ)
  have t2 := abs_mul (u 2) (⟪X (b 2), X i⟫ : ℝ)
  have k0 := hu 0
  have k1 := hu 1
  have k2 := hu 2
  have a0 := abs_nonneg (u 0)
  have a1 := abs_nonneg (u 1)
  have a2 := abs_nonneg (u 2)
  have b0 := abs_nonneg (⟪X (b 0), X i⟫ : ℝ)
  have b1 := abs_nonneg (⟪X (b 1), X i⟫ : ℝ)
  have b2 := abs_nonneg (⟪X (b 2), X i⟫ : ℝ)
  have c0 := le_abs_self (u 0 * ⟪X (b 0), X i⟫)
  have c1 := le_abs_self (u 1 * ⟪X (b 1), X i⟫)
  have c2 := le_abs_self (u 2 * ⟪X (b 2), X i⟫)
  simp only [Fin.sum_univ_three] at hsum
  nlinarith

private lemma exists_independent_anchors {n : ℕ} (X : Points n) (hX : FullRank X) :
    ∃ b : Fin 3 ↪ Fin n, LinearIndependent ℝ (X ∘ b) := by
  classical
  have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range X)) = 3 := by
    rw [hX]
    simpa using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hex : ∃ f : Fin 3 → E, (∀ i, f i ∈ Set.range X) ∧ LinearIndependent ℝ f := by
    have hh := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range X)
    rw [hX] at hh
    rw [hX] at hd
    rw [hd] at hh
    obtain ⟨f, hf, _, hi⟩ := hh
    exact ⟨f, hf, hi⟩
  obtain ⟨f, hf, hind⟩ := hex
  choose g hg using hf
  have hinj : Function.Injective g := by
    intro i j h
    apply hind.injective
    rw [← hg i, ← hg j, h]
  let b : Fin 3 ↪ Fin n := ⟨g, hinj⟩
  refine ⟨b, ?_⟩
  have heq : X ∘ b = f := by
    funext i
    exact hg i
  rw [heq]
  exact hind

open Polynomial Matrix

private lemma principal_minor_sum {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℝ) :
    (A.transpose * A).det = ∑ s ∈ Finset.univ.powersetCard 3,
      ((A * A.transpose).submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
  classical
  let P : Matrix (Fin 3) (Fin n) (Polynomial ℝ) := (Polynomial.X : Polynomial ℝ) • A.transpose.map Polynomial.C
  let Q : Matrix (Fin n) (Fin 3) (Polynomial ℝ) := A.map Polynomial.C
  have hh := Matrix.det_one_add_mul_comm P Q
  have hp : P * Q = (Polynomial.X : Polynomial ℝ) • (A.transpose * A).map Polynomial.C := by
    simp [P, Q, Matrix.smul_mul, ← Matrix.map_mul]
  have hq : Q * P = (Polynomial.X : Polynomial ℝ) • (A * A.transpose).map Polynomial.C := by
    simp [P, Q, Matrix.mul_smul, ← Matrix.map_mul]
  rw [hp, hq] at hh
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff 3) hh
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors (A * A.transpose) 3] at hc
  have hl : ((1 + (Polynomial.X : Polynomial ℝ) • (A.transpose * A).map Polynomial.C).det).coeff 3 = (A.transpose * A).det := by
    convert Polynomial.coeff_det_X_add_C_card (A.transpose * A) 1 using 1 <;> simp [add_comm]
  rw [hl] at hc
  exact hc

private lemma maximal_anchors {n : ℕ} (X : Points n) (hX : FullRank X) :
    ∃ b : Fin 3 ↪ Fin n,
      0 < (vGram (X ∘ b)).det ∧
      (∀ c : Fin 3 ↪ Fin n, (vGram (X ∘ c)).det ≤ (vGram (X ∘ b)).det) ∧
      (vFrame X).det ≤ (Nat.choose n 3 : ℝ) * (vGram (X ∘ b)).det := by
  classical
  obtain ⟨b₀, hb₀⟩ := exists_independent_anchors X hX
  let f : (Fin 3 ↪ Fin n) → ℝ := fun b => (vGram (X ∘ b)).det
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ f ⟨b₀, Finset.mem_univ _⟩
  have hmax (c : Fin 3 ↪ Fin n) : f c ≤ f b := hb c (Finset.mem_univ _)
  have hpos0 : 0 < f b₀ := by
    have hnon : 0 ≤ (Matrix.gram ℝ (X ∘ b₀)).det := (Matrix.posSemidef_gram ℝ _).det_nonneg
    have hne : (Matrix.gram ℝ (X ∘ b₀)).det ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hb₀
    have heq : vGram (X ∘ b₀) = Matrix.gram ℝ (X ∘ b₀) := by ext i j; rfl
    change 0 < (vGram (X ∘ b₀)).det
    rw [heq]
    exact lt_of_le_of_ne hnon (Ne.symm hne)
  have hpos : 0 < f b := lt_of_lt_of_le hpos0 (hmax b₀)
  let A : Matrix (Fin n) (Fin 3) ℝ := fun i j => X i j
  have hframe : A.transpose * A = vFrame X := by
    ext i j
    change (∑ k : Fin n, X k i * X k j) = ∑ k : Fin n, X k i * X k j
    rfl
  have hgram : A * A.transpose = vGram X := by
    ext i j
    change (∑ k : Fin 3, X i k * X j k) = ⟪X i, X j⟫
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hsum : (vFrame X).det = ∑ s ∈ Finset.univ.powersetCard 3,
      ((vGram X).submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
    simpa [hframe, hgram] using principal_minor_sum A
  have hle : ∀ s ∈ Finset.univ.powersetCard 3,
      ((vGram X).submatrix (Subtype.val : s → Fin n) Subtype.val).det ≤ f b := by
    intro s hs
    have hc : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
    let e : Fin 3 ≃ s := (Finset.equivFinOfCardEq hc).symm
    let c : Fin 3 ↪ Fin n := ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
    have he : vGram (X ∘ c) = ((vGram X).submatrix (Subtype.val : s → Fin n) Subtype.val).submatrix e e := by
      ext i j
      rfl
    have hd : (vGram (X ∘ c)).det = ((vGram X).submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
      rw [he, Matrix.det_submatrix_equiv_self]
    simpa [f, hd] using hmax c
  refine ⟨b, hpos, hmax, ?_⟩
  rw [hsum]
  have hh := Finset.sum_le_card_nsmul (Finset.univ.powersetCard 3) _ (f b) hle
  simpa [Finset.card_powersetCard, f, nsmul_eq_mul] using hh

private lemma gram_determinant (w : Fin 3 → E) :
    (vGram w).det = (Matrix.of (fun i j => w i j)).det ^ 2 := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := fun i j => w i j
  have h : B * B.transpose = vGram w := by
    ext i j
    change (∑ k : Fin 3, w i k * w j k) = ⟪w i, w j⟫
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [← h, Matrix.det_mul, Matrix.det_transpose]
  change (Matrix.of (fun i j => w i j)).det * (Matrix.of (fun i j => w i j)).det = _
  ring

theorem verifiedM131 : M131 := by
  classical
  intro n X hunit hX
  obtain ⟨b, hbpos, hbmax, hframe⟩ := maximal_anchors X hX
  have hli : LinearIndependent ℝ (X ∘ b) := by
    apply Matrix.det_gram_ne_zero_iff_linearIndependent.mp
    have he : Matrix.gram ℝ (X ∘ b) = vGram (X ∘ b) := by ext i j; rfl
    rw [he]
    exact ne_of_gt hbpos
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (X ∘ b)) := by
    rw [hli.span_eq_top_of_card_eq_finrank (by simpa using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)]
  let B := Module.Basis.mk hli hspan
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => X (b i) j
  have hmpos : 0 < M.det ^ 2 := by
    have hh := gram_determinant (X ∘ b)
    change (vGram (X ∘ b)).det = M.det ^ 2 at hh
    linarith
  refine ⟨b, hframe, ?_⟩
  intro i
  let u : Vec 3 := fun j => B.repr (X i) j
  have hrep : X i = ∑ j, u j • X (b j) := by
    have hh := B.sum_repr (X i)
    simpa [B, u, Module.Basis.mk_apply] using hh.symm
  have hbound : ∀ j, |u j| ≤ 1 := by
    intro j
    let g : Fin 3 → Fin n := Function.update b j i
    let N : Matrix (Fin 3) (Fin 3) ℝ := fun k l => X (g k) l
    have hNbound : N.det ^ 2 ≤ M.det ^ 2 := by
      by_cases hg : Function.Injective g
      · let c : Fin 3 ↪ Fin n := ⟨g, hg⟩
        have hh := hbmax c
        rw [gram_determinant, gram_determinant] at hh
        exact hh
      · obtain ⟨k, l, heq, hkl⟩ := Function.not_injective_iff.mp hg
        have hz : N.det = 0 := by
          apply Matrix.det_zero_of_row_eq hkl
          funext t
          change X (g k) t = X (g l) t
          rw [heq]
        rw [hz]
        nlinarith [sq_nonneg M.det]
    have hN : N = M.updateRow j (fun t => X i t) := by
      ext k l
      change X (g k) l = (M.updateRow j (fun t => X i t)) k l
      rw [Matrix.updateRow_apply]
      by_cases hk : k = j
      · subst k
        simp [g]
      · simp [g, M, hk, Function.update_of_ne hk]
    have hrow : (fun t => X i t) = ∑ k, u k • M k := by
      funext t
      have hh := congrArg (fun z : E => z t) hrep
      simpa [M, Finset.sum_apply, smul_eq_mul] using hh
    rw [hN, hrow, Matrix.det_updateRow_sum] at hNbound
    simp only [smul_eq_mul] at hNbound
    have hsq : (u j)^2 ≤ 1 := by nlinarith [sq_nonneg ((u j)^2 - 1)]
    exact (sq_le_one_iff_abs_le_one (u j)).mp hsq
  exact ⟨u, hbound, hrep, coordinate_inner_bound X i b u hbound hrep (hunit i)⟩

end Sphere.Proofs
