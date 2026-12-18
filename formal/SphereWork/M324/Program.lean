import SphereWork.M324.Coordinates

noncomputable section
namespace Sphere.Proofs.M324Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/- Each certificate compares a requested objective with a tiny remainder.
The difference is a sum of squares times nonnegative linear forms, plus
multiples of the moment equations. All scales are integral. -/

def scale : ℤ := 10 ^ 15

def shift (i j : Vertex) (r : ℤ) : Row := fun k => scale * H i j k - 2 * r * unitRow k
def diff (i j s t : Vertex) : Row := fun k => scale * (H i j k - H s t k)

lemma dot_shift {w : Table} (hw : Moments w) (i j : Vertex) (r : ℤ) :
    dot (coords w) (shift i j r) = 2 * ((scale : ℝ) * w i j - r) := by
  have h (k : Var) : ((shift i j r k : ℤ) : ℝ) * coords w k =
      (scale : ℝ) * ((H i j k : ℝ) * coords w k) -
      2 * (r : ℝ) * ((unitRow k : ℝ) * coords w k) := by
    unfold shift
    push_cast
    ring
  simp only [dot_sum, h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← dot_sum, ← dot_sum, dot_H hw, dot_unit]
  ring

lemma dot_diff {w : Table} (hw : Moments w) (i j s t : Vertex) :
    dot (coords w) (diff i j s t) = 2 * (scale : ℝ) * (w i j - w s t) := by
  have h (k : Var) : ((diff i j s t k : ℤ) : ℝ) * coords w k =
      (scale : ℝ) * (((H i j k : ℝ) * coords w k) -
        ((H s t k : ℝ) * coords w k)) := by
    unfold diff
    push_cast
    ring
  simp only [dot_sum, h, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← dot_sum, ← dot_sum, dot_H hw, dot_H hw]
  ring

abbrev Gates := Fin 25 → Row
abbrev Squares := List (Fin 25 × Row)
abbrev Multipliers := List (Vertex × Vertex × Row)

def sqBlock (g : Gates) (s : Squares) : Cubic :=
  s.map fun d => ⟨6, g d.1, d.2, d.2⟩

def momentBlock (i j : Vertex) (v : Row) : Cubic :=
  (if i = j then [⟨16 * scale^2, v, unitRow, unitRow⟩]
    else [⟨-2 * scale^2, v, H i j, unitRow⟩]) ++
  (List.finRange 7).map fun k => ⟨-3 * scale^2, v, H i k, H j k⟩

def program (o : Cubic) (g : Gates) (s : Squares) (m : Multipliers) : Cubic :=
  o ++ sqBlock g s ++ m.flatMap fun d => momentBlock d.1 d.2.1 d.2.2

lemma val_append (x : Var → ℝ) (p q : Cubic) :
    Cubic.val x (p ++ q) = Cubic.val x p + Cubic.val x q := by simp [Cubic.val]

private lemma squares_nonneg (x : Var → ℝ) (g : Gates) (s : Squares)
    (hg : ∀ i, 0 ≤ dot x (g i)) : 0 ≤ Cubic.val x (sqBlock g s) := by
  induction s with
  | nil => simp [Cubic.val, sqBlock]
  | cons d l ih =>
    simp only [Cubic.val, sqBlock, List.map_cons, List.sum_cons] at ih ⊢
    apply add_nonneg _ ih
    rw [Term.val, mul_assoc _ (dot x d.2), ← sq]
    exact mul_nonneg (mul_nonneg (by norm_num) (hg _)) (sq_nonneg _)

private lemma moment_zero {w : Table} (hw : Moments w) (i j : Vertex) (v : Row) :
    Cubic.val (coords w) (momentBlock i j v) = 0 := by
  let c := (scale : ℝ)^2 * dot (coords w) v
  have hs : Cubic.val (coords w)
      ((List.finRange 7).map fun k => ⟨-3 * scale^2, v, H i k, H j k⟩) =
      -12 * c * ∑ k, w i k * w j k := by
    rw [Cubic.val, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _),
      List.toFinset_finRange, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Function.comp_apply, Term.val, dot_H hw, c]
    push_cast
    ring
  rw [momentBlock, val_append, hs]
  have hp := hw.proj i j
  by_cases hij : i = j
  · subst j
    simp only [hw.diag, ↓reduceIte] at hp
    simp only [↓reduceIte, Cubic.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Term.val, dot_unit, c]
    push_cast
    linear_combination -4 * (scale : ℝ)^2 * dot (coords w) v * hp
  · simp only [hij, ite_false] at hp
    simp only [hij, ite_false, Cubic.val, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Term.val, dot_unit, dot_H hw, c]
    push_cast
    linear_combination -4 * (scale : ℝ)^2 * dot (coords w) v * hp

theorem objective_le {w : Table} (hw : Moments w) (o : Cubic) (g : Gates)
    (s : Squares) (m : Multipliers) (hg : ∀ i, 0 ≤ dot (coords w) (g i)) :
    Cubic.val (coords w) o ≤ Cubic.val (coords w) (program o g s m) := by
  have h0 : Cubic.val (coords w)
      (m.flatMap fun d => momentBlock d.1 d.2.1 d.2.2) = 0 := by
    induction m with
    | nil => simp [Cubic.val]
    | cons d l ih => rw [List.flatMap_cons, val_append, moment_zero hw, ih, add_zero]
  rw [program, val_append, val_append, h0, add_zero]
  exact le_add_of_nonneg_right (squares_nonneg _ g s hg)

def tolerance : ℕ := 12 * (10 ^ 15) ^ 3 / 10 ^ 6

end Sphere.Proofs.M324Work
