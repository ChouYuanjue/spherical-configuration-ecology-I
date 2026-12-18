import SphereWork.M324.Domains

noncomputable section
namespace Sphere.Proofs.M324Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

private lemma square_value {w : Table} (hw : Moments w) (i j : Vertex) (r : ℤ) :
    Term.val (coords w) (squareTerm (i,j,r)) =
    12 * (scale : ℝ) ^ 3 * (w i j - (r : ℝ) / scale)^2 := by
  simp only [squareTerm, Term.val, dot_unit, dot_shift hw, scale]
  push_cast
  ring

private lemma member_le_sum {A : Type} (f : A → ℝ) (hf : ∀ a, 0 ≤ f a)
    (l : List A) (b : A) (hb : b ∈ l) : f b ≤ (l.map f).sum := by
  have hs (m : List A) : 0 ≤ (m.map f).sum := by
    induction m with
    | nil => simp
    | cons a m ih => simpa only [List.map_cons, List.sum_cons] using add_nonneg (hf a) ih
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hb with rfl | h
    · exact le_add_of_nonneg_right (hs _)
    · exact (ih h).trans (le_add_of_nonneg_left (hf _))

lemma near_target {w : Table} (hw : Moments w)
    (hc : Cubic.val (coords w) pairObjective ≤ (tolerance : ℝ))
    (i j : Vertex) (r : ℤ) (hd : (i,j,r) ∈ targets) :
    |w i j - (r : ℝ) / scale| ≤ 1/1000 := by
  let f := fun d => Term.val (coords w) (squareTerm d)
  have hf (a : Vertex × Vertex × ℤ) : 0 ≤ f a := by
    obtain ⟨i,j,r⟩ := a
    dsimp [f]
    rw [square_value hw]
    exact mul_nonneg (by norm_num [scale]) (sq_nonneg _)
  have h : Term.val (coords w) (squareTerm (i,j,r)) ≤ (tolerance : ℝ) := by
    apply (member_le_sum f hf targets _ hd).trans
    simpa only [Cubic.val, pairObjective, List.map_map, Function.comp_def] using hc
  rw [square_value hw] at h
  have h1 : (w i j - (r : ℝ) / scale)^2 ≤ (1/1000 : ℝ)^2 := by
    generalize w i j - (r : ℝ) / scale = d at h ⊢
    norm_num [scale, tolerance] at h
    linarith
  exact (sq_le_sq.mp h1).trans (le_of_eq (abs_of_nonneg (by norm_num)))

end Sphere.Proofs.M324Work
