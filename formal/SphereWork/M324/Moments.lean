import SphereTasks.Part3

noncomputable section
namespace Sphere.Proofs.M324Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/- Put zero on the diagonal and negate every off-diagonal Gram entry.
This removes the parameter q from both sets of moment equations. -/

abbrev Vertex := Fin 7
abbrev Table := Vertex → Vertex → ℝ

def negTable (X : Points 7) : Table := fun i j => if i = j then 0 else -dGram X i j

structure Moments (w : Table) : Prop where
  symm : ∀ i j, w i j = w j i
  diag : ∀ i, w i i = 0
  bound : ∀ i j, |w i j| ≤ 1
  lower : ∀ i j, -0.270701822747184 ≤ w i j
  rows : ∀ i, ∑ j, w i j = 1
  proj : ∀ i j, 3 * (∑ k, w i k * w j k) + w i j = if i = j then 4 else 0

lemma neg_symm (X : Points 7) (i j : Vertex) : negTable X i j = negTable X j i := by
  simp only [negTable, dGram, eq_comm (a := i), real_inner_comm (X i)]

lemma gram_self {X : Points 7} (h : UnitPoints X) (i : Vertex) : dGram X i i = 1 := by
  simp [dGram, h i]

lemma gap_formula (X : Points 7) (q : ℝ) (i j : Vertex) :
    gapEntry X q i j = negTable X i j + q - if i = j then q else 0 := by
  by_cases h : i = j <;> simp [gapEntry, negTable, h]
  ring

private lemma product_expand (w : Table) (hs : ∀ i j, w i j = w j i)
    (hr : ∀ i, ∑ j, w i j = 1) (i j : Vertex) (q : ℝ) :
    ∑ k, (w i k + q - (if i = k then 1 else 0)) *
        (w j k + q + (if j = k then 4/3 else 0)) =
    (∑ k, w i k * w j k) + w i j / 3 - (if i = j then 4/3 else 0) +
      q * (7 * q + 7/3) := by
  simp only [sub_mul, mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul, one_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hs j i]
  split <;> ring

lemma make_moments (hM302 : M302) (hM320 : M320) {X : Points 7}
    (hx : design7 X) (hm : MaxLe X qRef) : Moments (negTable X) := by
  let q := qRef
  obtain ⟨hs,hp⟩ := (hM302 7 (by decide) X q hx.1 hm).mp hx.2
  have hr (i : Vertex) : ∑ j, negTable X i j = 1 := by
    specialize hs i
    simp only [gap_formula, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at hs
    push_cast at hs
    linarith
  refine ⟨neg_symm X, fun i => by simp [negTable], ?_, ?_, hr, ?_⟩
  · intro i j
    by_cases hij : i = j
    · simp [negTable, hij]
    · simpa [negTable, hij, dGram, hx.1 i, hx.1 j] using abs_real_inner_le_norm (X i) (X j)
  · intro i j
    have hq := hM320.2.2.2.2.2.1
    rcases lt_trichotomy i j with h|h|h
    · simp only [negTable, ite_eq_right h.ne, dGram]
      linarith [hm i j h]
    · subst j
      norm_num [negTable]
    · rw [neg_symm]
      simp only [negTable, ite_eq_right h.ne, dGram]
      linarith [hm j i h]
  · intro i j
    have a (k : Vertex) :
        gapEntry X q i k - (if i = k then 1-q else 0) =
        negTable X i k + q - (if i = k then 1 else 0) := by
      rw [gap_formula]
      split <;> ring
    have b (k : Vertex) :
        gapEntry X q k j - (if k = j then 1-q-(7 : ℝ)/3 else 0) =
        negTable X j k + q + (if j = k then 4/3 else 0) := by
      simp only [gap_formula, neg_symm X k j, eq_comm (a := k) (b := j)]
      split <;> ring
    specialize hp i j
    push_cast at hp
    simp only [a, b] at hp
    rw [product_expand _ (neg_symm X) hr] at hp
    by_cases h : i = j <;> simp only [h, ite_true, ite_false] at hp ⊢ <;> linarith only [hp]

lemma Moments.relabel {w : Table} (hw : Moments w) (p : Equiv.Perm Vertex) :
    Moments (fun i j => w (p i) (p j)) := by
  refine ⟨fun i j => hw.symm _ _, fun i => hw.diag _, fun i j => hw.bound _ _,
    fun i j => hw.lower _ _, ?_, ?_⟩
  · intro i
    exact (Equiv.sum_comp p (w (p i))).trans (hw.rows _)
  · intro i j
    rw [Equiv.sum_comp p (fun k => w (p i) k * w (p j) k), hw.proj]
    simp only [p.injective.eq_iff]

end Sphere.Proofs.M324Work
