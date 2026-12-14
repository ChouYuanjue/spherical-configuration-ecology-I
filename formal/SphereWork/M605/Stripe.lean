import SphereWork.M605.PolyOps
namespace Sphere.Work.M605
open Sphere.Tasks

theorem rowJoin {W : Int} {B : List (List Int)} {d : List Int} {i : Nat}
    {a b c e : List (List Int)}
    (h : rowBatchOK W B d i a b = true)
    (j : rowBatchOK W B d (i + a.length) c e = true) :
    rowBatchOK W B d i (a ++ c) (b ++ e) = true := by
  induction a generalizing i b with
  | nil =>
    cases b with
    | nil => simpa only [List.length_nil, Nat.add_zero, List.nil_append] using j
    | cons => simp [rowBatchOK] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [rowBatchOK] at h
    | cons y ys =>
      rw [rowBatchOK, Bool.and_eq_true] at h
      rw [List.cons_append, List.cons_append, rowBatchOK, Bool.and_eq_true]
      refine ⟨h.1, ih h.2 ?_⟩
      rw [List.length_cons] at j
      rwa [show i + 1 + xs.length = i + (xs.length + 1) by omega]

def stripe (cs : List (List Mon4)) (rs : List (List Int)) (i : Nat) :=
  rowCongrTree i (cs.getD i []) cs (rs.getD i [])

theorem stripeValid (cs : List (List Mon4)) (rs : List (List Int)) (ix : List Nat) :
    ∀ tr ∈ ix.map (stripe cs rs), ValidS 12 tr := by
  intro tr ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact valid_rowCongrTree _ _ _ _

def Piece (cs : List (List Mon4)) (rs : List (List Int)) (ix : List Nat)
    (ts : List (STree Int)) : Prop :=
  (∀ tr ∈ ts, ValidS 12 tr) ∧ ∀ u v t : ℝ,
    ((ix.map (stripe cs rs)).map (polyEval u v t)).sum = (ts.map (polyEval u v t)).sum

variable {C : List (List Mon4)} {R : List (List Int)} {I J : List Nat}
  {T U : List (STree Int)}

theorem pieceOne (q : List (List Mon4)) (len : I.length ≤ 128)
    (h : eqS (sumTreesS 7 (I.map (stripe C R))) (toSTreeM q) = true) :
    Piece C R I [toSTreeM q] := by
  refine ⟨?_, ?_⟩
  · intro tr ht
    rw [List.mem_singleton] at ht
    subst tr
    exact valid_toSTreeM q
  · intro u v t
    have vld := stripeValid C R I
    have e := polyEval_eqS u v t (valid_sumTreesS 7 vld) (valid_toSTreeM q) h
    rw [polyEval_sumTreesS u v t 7 vld (by rw [List.length_map]; exact len)] at e
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
      (show ((I.map (stripe C R)).map (polyEval u v t)).sum = polyEval u v t (toSTreeM q) from e)

theorem pieceJoin (a : Piece C R I T) (b : Piece C R J U) :
    Piece C R (I ++ J) (T ++ U) := by
  refine ⟨?_, ?_⟩
  · intro tr ht
    exact (List.mem_append.mp ht).elim (a.1 tr) (b.1 tr)
  · intro u v t
    simp only [List.map_append, List.sum_append, a.2 u v t, b.2 u v t]

theorem pieceFinish {r : Nat} {q : List (List Mon4)}
    (a : Piece C R (List.range r) T) (hr : r ≤ 128) (ht : T.length ≤ 128)
    (h : eqS (sumTreesS 7 T) (toSTreeM q) = true) (u v t : ℝ) :
    polyEval u v t (congrUpperTree r C R) = polyEval u v t (toSTreeM q) := by
  have e := polyEval_eqS u v t (valid_sumTreesS 7 a.1) (valid_toSTreeM q) h
  rw [polyEval_sumTreesS u v t 7 a.1 ht] at e
  change polyEval u v t (sumTreesS 7 ((List.range r).map (stripe C R))) = _
  rw [polyEval_sumTreesS u v t 7 (stripeValid C R (List.range r))
    (by rw [List.length_map, List.length_range]; exact hr), a.2 u v t, e]

lemma striped_nonneg {r : Nat} {den W : ℤ} {dk : List ℤ}
    {cs : List (List Mon4)} {Rs Bs : List (List ℤ)} {qs : List (List Mon4)}
    (hr128 : r ≤ 128)
    (hmeta : (decide (0 < den) && decide (0 < W) &&
      (dk.all fun x => decide (x ≥ 0)) &&
      decide (Rs.length = r) && decide (Bs.length = r) &&
      decide (cs.length = r) &&
      sqMatOK r Rs && symMat r Rs &&
      (cs.all fun c => c.all fun m => decide (m.i < 7 && m.j < 7 && m.k < 7)) &&
      (qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide (qs.length ≤ 1024)) = true)
    (hrows : rowBatchOK W Bs dk 0 Rs Bs = true)
    (hpoly : ∀ u v t : ℝ, polyEval u v t (congrUpperTree r cs Rs) = polyEval u v t (toSTreeM qs))
    (u v t : ℝ) : 0 ≤ evalMM u v t qs := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hden, hW⟩, hdk⟩, hmL⟩, hbL⟩, hcL⟩, hsq⟩, hsym⟩, hcB⟩, hqB⟩, hqL⟩
  have hpsd := diagDom_psd_parts hden hW hdk hmL hbL hsq hsym
    (fun i => by simpa [Nat.zero_add] using rowBatchOK_sound W Bs dk 0 Rs Bs hrows i.val (by rw [hmL]; exact i.isLt))
    (fun i : Fin r => evalM u v t (cs.getD i.val []))
  have hcB' : ∀ c ∈ cs, ∀ m ∈ c, m.i < 7 ∧ m.j < 7 ∧ m.k < 7 := by
    intro c hc m hm
    have hc' := (List.all_eq_true.mp hcB) c hc
    have h := (List.all_eq_true.mp hc') m hm
    simp only [decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hqB' : ∀ ch ∈ qs, ∀ m ∈ ch, m.i < 13 ∧ m.j < 13 ∧ m.k < 13 := by
    intro ch hch m hm'
    have hc' := (List.all_eq_true.mp hqB) ch hch
    have h := (List.all_eq_true.mp hc') m hm'
    simp only [decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hcongrT := polyEval_congrUpperTree u v t cs Rs hcB' hcL hr128 hmL hsq hsym
  have htoT := polyEval_toSTreeM u v t qs hqB' hqL
  have heqT := hpoly u v t
  have heval_eq : evalMM u v t qs =
      ∑ a : Fin r, ∑ b : Fin r, (((Rs.getD a.val []).getD b.val 0 : ℤ) : ℝ) *
        evalM u v t (cs.getD a.val []) * evalM u v t (cs.getD b.val []) := by
    rw [← htoT, ← heqT, hcongrT]
  have hden_pos : (0 : ℝ) < den := by exact_mod_cast hden
  rw [heval_eq]
  have hscaled : 0 ≤ (den : ℝ) *
      ∑ a : Fin r, ∑ b : Fin r, (((Rs.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
        evalM u v t (cs.getD a.val []) * evalM u v t (cs.getD b.val []) :=
    mul_nonneg hden_pos.le hpsd
  have hsim : (den : ℝ) *
      ∑ a : Fin r, ∑ b : Fin r, (((Rs.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
        evalM u v t (cs.getD a.val []) * evalM u v t (cs.getD b.val []) =
      ∑ a : Fin r, ∑ b : Fin r, (((Rs.getD a.val []).getD b.val 0 : ℤ) : ℝ) *
        evalM u v t (cs.getD a.val []) * evalM u v t (cs.getD b.val []) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    field_simp [hden_pos.ne']
  linarith

end Sphere.Work.M605
