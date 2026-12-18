import SphereTasks.Part3

noncomputable section
namespace Sphere.Proofs.M324Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/- The fifteen coordinates are 1 and fourteen free entries of the matrix.
The following short list separates unordered triples, including repetitions.
The check below proves separation by marking previously used exponents. -/

abbrev Var := Fin 15
abbrev Triple := Var × Var × Var

def wt (i : Var) : ℕ := ![0, 1, 8, 13, 35, 66, 121, 204, 357, 524, 805, 1223, 1772, 2246, 2666] i

def degree3 (t : Triple) : ℕ := wt t.1 + wt t.2.1 + wt t.2.2

def triples : List Triple :=
  (List.finRange 15).flatMap fun i =>
    ((List.finRange 15).filter (fun j => i ≤ j)).flatMap fun j =>
      ((List.finRange 15).filter (fun k => j ≤ k)).map fun k => (i,j,k)

private def mark : List ℕ → ℕ → Bool
  | [], _ => true
  | i :: l, m => !m.testBit i && mark l (m ||| 2 ^ i)

private theorem mark_spec (l : List ℕ) (m : ℕ) (h : mark l m = true) :
    l.Nodup ∧ ∀ i ∈ l, m.testBit i = false := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    simp only [mark, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hn, hb⟩ := ih _ h.2
    refine ⟨List.nodup_cons.mpr ⟨?_, hn⟩, ?_⟩
    · intro hi
      simpa [Nat.testBit_or, Nat.testBit_two_pow] using hb i hi
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h.1
      · have a := hb j hj
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at a
        exact a.1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem mark_triples : mark (triples.map degree3) 0 = true := by
  decide +kernel

private theorem triples_ok {i j k : Var} (h : i ≤ j) (g : j ≤ k) : (i,j,k) ∈ triples := by
  simp [triples, h, g]

def value3 (x : Var → ℝ) (t : Triple) : ℝ := x t.1 * x t.2.1 * x t.2.2

def lookup (x : Var → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ t ∈ triples, degree3 t = n then value3 x h.choose else 0

lemma lookup_bound (x : Var → ℝ) (hx : ∀ i, |x i| ≤ 1) (n : ℕ) :
    |lookup x n| ≤ 1 := by
  unfold lookup
  split
  · unfold value3
    rw [abs_mul, abs_mul]
    have mul_aux {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) (hv0 : 0 ≤ v) : u * v ≤ 1 :=
      (mul_le_of_le_one_left hv0 hu).trans hv
    exact mul_aux (mul_aux (hx _) (hx _) (abs_nonneg _)) (hx _) (abs_nonneg _)
  · norm_num

private lemma lookup_sorted (x : Var → ℝ) (i j k : Var) (h : i ≤ j) (g : j ≤ k) :
    lookup x (wt i + wt j + wt k) = x i * x j * x k := by
  have hm := triples_ok h g
  have he : ∃ t ∈ triples, degree3 t = wt i + wt j + wt k := ⟨_, hm, rfl⟩
  unfold lookup
  rw [dite_eq_left he]
  have eq := List.inj_on_of_nodup_map (mark_spec _ _ mark_triples).1
    he.choose_spec.1 hm he.choose_spec.2
  rw [eq]
  rfl

lemma lookup_triple (x : Var → ℝ) (i j k : Var) :
    lookup x (wt i + wt j + wt k) = x i * x j * x k := by
  rcases le_total i j with a | a
  · rcases le_total j k with b | b
    · exact lookup_sorted x i j k a b
    · rcases le_total i k with c | c
      · simpa only [add_assoc, add_comm, add_left_comm, mul_assoc, mul_comm, mul_left_comm]
          using lookup_sorted x i k j c b
      · simpa only [add_assoc, add_comm, add_left_comm, mul_assoc, mul_comm, mul_left_comm]
          using lookup_sorted x k i j c a
  · rcases le_total i k with b | b
    · simpa only [add_assoc, add_comm, add_left_comm, mul_assoc, mul_comm, mul_left_comm]
        using lookup_sorted x j i k a b
    · rcases le_total j k with c | c
      · simpa only [add_assoc, add_comm, add_left_comm, mul_assoc, mul_comm, mul_left_comm]
          using lookup_sorted x j k i c b
      · simpa only [add_assoc, add_comm, add_left_comm, mul_assoc, mul_comm, mul_left_comm]
          using lookup_sorted x k j i c a

end Sphere.Proofs.M324Work
