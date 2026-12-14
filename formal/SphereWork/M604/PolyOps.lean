import SphereWork.M604.Base

namespace Sphere.Work.M604

open scoped BigOperators
open Sphere.Tasks

noncomputable def evalM (u v t : ℝ) (ms : List Mon4) : ℝ :=
  (ms.map fun m => (m.c : ℝ) * u ^ m.i * v ^ m.j * t ^ m.k).sum

lemma evalM_nil (u v t : ℝ) : evalM u v t [] = 0 := by simp [evalM]

lemma evalM_cons (u v t : ℝ) (m : Mon4) (ms : List Mon4) :
    evalM u v t (m :: ms) = (m.c : ℝ) * u ^ m.i * v ^ m.j * t ^ m.k + evalM u v t ms := by
  simp [evalM]

lemma evalM_append (u v t : ℝ) (xs ys : List Mon4) :
    evalM u v t (xs ++ ys) = evalM u v t xs + evalM u v t ys := by
  simp [evalM]

lemma evalM_map_mon (u v t u' v' t' : ℝ) (f : Mon4 → Mon4)
    (hf : ∀ m : Mon4, ((f m).c : ℝ) * u' ^ (f m).i * v' ^ (f m).j * t' ^ (f m).k =
      (m.c : ℝ) * u ^ m.i * v ^ m.j * t ^ m.k) (ms : List Mon4) :
    evalM u' v' t' (ms.map f) = evalM u v t ms := by
  induction ms with
  | nil => simp [evalM]
  | cons m ms ih =>
    simp only [List.map_cons, evalM_cons, ih, hf m]

def scaleM (c : ℤ) (ms : List Mon4) : List Mon4 :=
  ms.map fun m => ⟨m.i, m.j, m.k, c * m.c⟩

lemma evalM_scaleM (u v t : ℝ) (c : ℤ) (ms : List Mon4) :
    evalM u v t (scaleM c ms) = (c : ℝ) * evalM u v t ms := by
  induction ms with
  | nil => simp [scaleM, evalM]
  | cons m ms ih =>
    simp only [scaleM, List.map_cons, evalM_cons] at ih ⊢
    rw [ih]; push_cast; ring

def mulMonM (c : ℤ) (a b c0 : Nat) (ms : List Mon4) : List Mon4 :=
  ms.map fun m => ⟨m.i + a, m.j + b, m.k + c0, c * m.c⟩

lemma evalM_mulMonM (u v t : ℝ) (c : ℤ) (a b c0 : Nat) (ms : List Mon4) :
    evalM u v t (mulMonM c a b c0 ms) = (c : ℝ) * u ^ a * v ^ b * t ^ c0 * evalM u v t ms := by
  induction ms with
  | nil => simp [mulMonM, evalM]
  | cons m ms ih =>
    simp only [mulMonM, List.map_cons, evalM_cons] at ih ⊢
    rw [ih, pow_add, pow_add, pow_add]; push_cast; ring

def mulListM : List Mon4 → List Mon4 → List Mon4
  | [], _ => []
  | m :: ms, ys => mulMonM m.c m.i m.j m.k ys ++ mulListM ms ys

lemma evalM_mulListM (u v t : ℝ) (xs ys : List Mon4) :
    evalM u v t (mulListM xs ys) = evalM u v t xs * evalM u v t ys := by
  induction xs with
  | nil => simp [mulListM, evalM]
  | cons m xs ih =>
    simp only [mulListM, evalM_append, evalM_mulMonM, ih, evalM_cons]
    ring

def sumCoeffM (ms : List Mon4) : ℤ :=
  (ms.map (·.c)).sum

lemma sumCoeffM_eq (ms : List Mon4) : (sumCoeffM ms : ℝ) = evalM 1 1 1 ms := by
  induction ms with
  | nil => simp [sumCoeffM, evalM]
  | cons m ms ih =>
    simp only [sumCoeffM, List.map_cons, List.sum_cons, Int.cast_add, evalM_cons, one_pow, mul_one] at ih ⊢
    rw [ih]

def swapUVM (ms : List Mon4) : List Mon4 := ms.map fun m => ⟨m.j, m.i, m.k, m.c⟩
def swapVTM (ms : List Mon4) : List Mon4 := ms.map fun m => ⟨m.i, m.k, m.j, m.c⟩
def rotLeftM (ms : List Mon4) : List Mon4 := ms.map fun m => ⟨m.k, m.i, m.j, m.c⟩
def evalXX1M (ms : List Mon4) : List Mon4 := ms.map fun m => ⟨m.i + m.j, 0, 0, m.c⟩

lemma evalM_swapUVM (u v t : ℝ) (ms : List Mon4) :
    evalM u v t (swapUVM ms) = evalM v u t ms :=
  evalM_map_mon v u t u v t _ (fun m => by ring) ms

lemma evalM_swapVTM (u v t : ℝ) (ms : List Mon4) :
    evalM u v t (swapVTM ms) = evalM u t v ms :=
  evalM_map_mon u t v u v t _ (fun m => by ring) ms

lemma evalM_rotLeftM (u v t : ℝ) (ms : List Mon4) :
    evalM u v t (rotLeftM ms) = evalM v t u ms :=
  evalM_map_mon v t u u v t _ (fun m => by ring) ms

lemma evalM_evalXX1M (u v t : ℝ) (ms : List Mon4) :
    evalM u v t (evalXX1M ms) = evalM u u 1 ms :=
  evalM_map_mon u u 1 u v t _ (fun m => by simp [pow_add]; ring) ms

def chunk8 {α : Type} : Nat → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, xs => xs.take 8 :: chunk8 f (xs.drop 8)

lemma evalM_chunk8_sum (u v t : ℝ) : ∀ (f : Nat) (xs : List Mon4),
    xs.length ≤ f →
    ((chunk8 f xs).map (evalM u v t)).sum = evalM u v t xs
  | 0, [], _ => by simp [chunk8, evalM]
  | 0, _ :: _, h => by simp at h
  | f + 1, [], _ => by simp [chunk8, evalM]
  | f + 1, x :: xs', h => by
    have hdrop : ((x :: xs').drop 8).length ≤ f := by
      rw [List.length_cons] at h
      rw [List.length_drop, List.length_cons]
      omega
    have ih := evalM_chunk8_sum u v t f ((x :: xs').drop 8) hdrop
    change (evalM u v t ((x :: xs').take 8) + ((chunk8 f ((x :: xs').drop 8)).map (evalM u v t)).sum) = evalM u v t (x :: xs')
    rw [ih]
    unfold evalM
    have hsp : (x :: xs') = (x :: xs').take 8 ++ (x :: xs').drop 8 := (List.take_append_drop 8 (x :: xs')).symm
    conv_rhs => rw [hsp, List.map_append, List.sum_append]

lemma chunk8_len {α : Type} : ∀ (f : Nat) (xs : List α), (chunk8 f xs).length ≤ f
  | 0, _ => by simp [chunk8]
  | _ + 1, [] => by simp [chunk8]
  | f + 1, _ :: _ => by simp only [chunk8, List.length_cons]; exact Nat.succ_le_succ (chunk8_len f _)

lemma chunk8_mem_mem {α : Type} : ∀ (f : Nat) (xs : List α) {c : List α} {x : α},
    c ∈ chunk8 f xs → x ∈ c → x ∈ xs
  | 0, _, _, _, hc, _ => by simp [chunk8] at hc
  | _ + 1, [], _, _, hc, _ => by simp [chunk8] at hc
  | f + 1, y :: ys, c, x, hc, hx => by
    simp only [chunk8, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · exact List.mem_of_mem_take hx
    · exact List.mem_of_mem_drop (chunk8_mem_mem f ((y :: ys).drop 8) hc' hx)

def toSTree (ms : List Mon4) : STree Int :=
  sumTreesS 12 ((chunk8 ms.length ms).map (addTermsS .empty))

lemma valid_toSTree (ms : List Mon4) : ValidS 12 (toSTree ms) := by
  unfold toSTree
  refine valid_sumTreesS 12 fun tr htr => ?_
  simp only [List.mem_map] at htr
  rcases htr with ⟨ch, _, rfl⟩
  exact valid_addTermsS valid_empty ch

lemma polyEval_toSTree (u v t : ℝ) (ms : List Mon4)
    (hms : ∀ m ∈ ms, m.i < 13 ∧ m.j < 13 ∧ m.k < 13) (hlen : ms.length ≤ 4096) :
    polyEval u v t (toSTree ms) = evalM u v t ms := by
  unfold toSTree
  have hvalid : ∀ tr ∈ (chunk8 ms.length ms).map (addTermsS .empty), ValidS 12 tr := by
    intro tr htr; simp only [List.mem_map] at htr; rcases htr with ⟨ch, _, rfl⟩
    exact valid_addTermsS valid_empty ch
  have hcl : ((chunk8 ms.length ms).map (addTermsS .empty)).length ≤ 2 ^ 12 := by
    rw [List.length_map]; have := chunk8_len ms.length ms; omega
  rw [polyEval_sumTreesS u v t 12 hvalid hcl, List.map_map]
  have hcong : ((chunk8 ms.length ms).map (polyEval u v t ∘ addTermsS .empty)) =
      (chunk8 ms.length ms).map (evalM u v t) := by
    refine List.map_congr_left fun ch hch => ?_
    simp only [Function.comp_apply]
    rw [polyEval_addTermsS u v t valid_empty (fun m hm => hms m (chunk8_mem_mem ms.length ms hch hm)),
      polyEval_empty, zero_add]
    rfl
  rw [hcong]
  exact evalM_chunk8_sum u v t ms.length ms le_rfl

-- Matrix (a, b) -> List Mon4 for ∑ a, ∑ b, M[a][b] * u^a * v^b
def rowToMAux (a b0 : Nat) : List Int → List Mon4
  | [] => []
  | c :: cs => if c == 0 then rowToMAux a (b0 + 1) cs else ⟨a, b0, 0, c⟩ :: rowToMAux a (b0 + 1) cs

def matToMAux (a0 : Nat) : List (List Int) → List Mon4
  | [] => []
  | r :: rs => rowToMAux a0 0 r ++ matToMAux (a0 + 1) rs

def matToM (ms : List (List Int)) : List Mon4 := matToMAux 0 ms

lemma evalM_rowToMAux (u v t : ℝ) (a : Nat) : ∀ (b0 : Nat) (cs : List Int),
    evalM u v t (rowToMAux a b0 cs) =
      ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * u ^ a * v ^ (b0 + k)
  | _, [] => by simp [rowToMAux, evalM]
  | b0, c :: cs => by
    simp only [rowToMAux, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, Nat.add_zero]
    rw [add_comm (∑ k ∈ Finset.range cs.length, _)]
    have ih := evalM_rowToMAux u v t a (b0 + 1) cs
    have hr : (∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * u ^ a * v ^ (b0 + (k + 1))) =
        ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * u ^ a * v ^ (b0 + 1 + k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show b0 + (k + 1) = b0 + 1 + k from by omega]
    rw [hr, ← ih]
    by_cases hc : (c == 0) = true
    · have hc0 : c = 0 := by simpa using hc
      simp [hc0, evalM]
    · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, evalM_cons, pow_zero, mul_one]

lemma evalM_matToMAux (u v t : ℝ) : ∀ (a0 : Nat) (ms : List (List Int)),
    evalM u v t (matToMAux a0 ms) =
      ∑ a ∈ Finset.range ms.length, ∑ b ∈ Finset.range (ms.getD a []).length,
        (((ms.getD a []).getD b 0 : ℤ) : ℝ) * u ^ (a0 + a) * v ^ b
  | _, [] => by simp [matToMAux, evalM]
  | a0, r :: rs => by
    simp only [matToMAux, evalM_append, evalM_rowToMAux, Nat.zero_add,
      List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    have ih := evalM_matToMAux u v t (a0 + 1) rs
    have hr : (∑ a ∈ Finset.range rs.length, ∑ b ∈ Finset.range (rs.getD a []).length,
          (((rs.getD a []).getD b 0 : ℤ) : ℝ) * u ^ (a0 + (a + 1)) * v ^ b) =
        ∑ a ∈ Finset.range rs.length, ∑ b ∈ Finset.range (rs.getD a []).length,
          (((rs.getD a []).getD b 0 : ℤ) : ℝ) * u ^ (a0 + 1 + a) * v ^ b := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [show a0 + (a + 1) = a0 + 1 + a from by omega]
    rw [hr, ← ih, add_comm]

lemma evalM_matToM (u v t : ℝ) {n : Nat} (ms : List (List Int)) (hlen : ms.length = n)
    (hsq : sqMatOK n ms = true) :
    evalM u v t (matToM ms) =
      ∑ a : Fin n, ∑ b : Fin n, (((ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) * u ^ a.val * v ^ b.val := by
  unfold matToM
  rw [evalM_matToMAux]
  subst hlen
  have hrow : ∀ a ∈ Finset.range ms.length, (ms.getD a []).length = ms.length := by
    intro a ha; rw [Finset.mem_range] at ha
    have hmem : ms.getD a [] ∈ ms := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; exact List.getElem_mem ha
    exact sqMatOK_sound ms hsq _ hmem
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [zero_add, hrow a.val (Finset.mem_range.mpr a.isLt), ← Fin.sum_univ_eq_sum_range]

def poly1DToMAux (k : Nat) : List Int → List Mon4
  | [] => []
  | c :: cs => if c == 0 then poly1DToMAux (k + 1) cs else ⟨k, 0, 0, c⟩ :: poly1DToMAux (k + 1) cs

def poly1DToM (cs : List Int) : List Mon4 := poly1DToMAux 0 cs

lemma evalM_poly1DToMAux (u v t : ℝ) : ∀ (k : Nat) (cs : List Int),
    evalM u v t (poly1DToMAux k cs) =
      ∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℝ) * u ^ (k + i)
  | _, [] => by simp [poly1DToMAux, evalM]
  | k, c :: cs => by
    simp only [poly1DToMAux, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, Nat.add_zero]
    rw [add_comm (∑ i ∈ Finset.range cs.length, _)]
    have ih := evalM_poly1DToMAux u v t (k + 1) cs
    have hr : (∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℝ) * u ^ (k + (i + 1))) =
        ∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℝ) * u ^ (k + 1 + i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show k + (i + 1) = k + 1 + i from by omega]
    rw [hr, ← ih]
    by_cases hc : (c == 0) = true
    · have hc0 : c = 0 := by simpa using hc
      simp [hc0, evalM]
    · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, evalM_cons, pow_zero, mul_one]

lemma evalM_poly1DToM (u v t : ℝ) (cs : List Int) :
    evalM u v t (poly1DToM cs) = poly1D cs u := by
  unfold poly1DToM poly1D
  rw [evalM_poly1DToMAux]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zero_add]

lemma list_map_range_sum (f : Nat → ℝ) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]

def symUpperTree (n : Nat) (zs : List Mon3) (ms : List (List Int)) : STree Int :=
  sumTreesS 7 ((List.range n).map fun i => rowUpperTree i (zs.getD i ⟨0, 0, 0⟩) zs (ms.getD i []))

lemma valid_symUpperTree (n : Nat) (zs : List Mon3) (ms : List (List Int)) :
    ValidS 12 (symUpperTree n zs ms) := by
  unfold symUpperTree
  refine valid_sumTreesS 7 fun tr htr => ?_
  simp only [List.mem_map] at htr
  rcases htr with ⟨i, _, rfl⟩
  exact valid_rowUpperTree _ _ _ _

lemma polyEval_symUpperTree (u v t : ℝ) {n : Nat} (zs : List Mon3) (ms : List (List Int))
    (hzs : ∀ z ∈ zs, z.i < 7 ∧ z.j < 7 ∧ z.k < 7)
    (hlenZ : zs.length = n) (h128 : n ≤ 128)
    (hlenM : ms.length = n) (hsq : sqMatOK n ms = true) (hsym : symMat n ms = true) :
    polyEval u v t (symUpperTree n zs ms) =
      ∑ a : Fin n, ∑ b : Fin n, (((ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) *
        monVal u v t (zs.getD a.val ⟨0, 0, 0⟩) * monVal u v t (zs.getD b.val ⟨0, 0, 0⟩) := by
  unfold symUpperTree
  have hvalid : ∀ tr ∈ (List.range n).map (fun i => rowUpperTree i (zs.getD i ⟨0, 0, 0⟩) zs (ms.getD i [])),
      ValidS 12 tr := by
    intro tr htr; simp only [List.mem_map] at htr; rcases htr with ⟨i, _, rfl⟩
    exact valid_rowUpperTree _ _ _ _
  have hlenR : ((List.range n).map fun i => rowUpperTree i (zs.getD i ⟨0, 0, 0⟩) zs (ms.getD i [])).length ≤ 2 ^ 7 := by
    rw [List.length_map, List.length_range]; omega
  rw [polyEval_sumTreesS u v t 7 hvalid hlenR, List.map_map, list_map_range_sum]
  have hz_get : ∀ i : Nat, (zs.getD i ⟨0, 0, 0⟩).i < 7 ∧ (zs.getD i ⟨0, 0, 0⟩).j < 7 ∧ (zs.getD i ⟨0, 0, 0⟩).k < 7 := by
    intro i
    by_cases hi : i < zs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hzs _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  have hterm : ∀ i ∈ Finset.range n,
      polyEval u v t (rowUpperTree i (zs.getD i ⟨0, 0, 0⟩) zs (ms.getD i [])) =
        ∑ k ∈ Finset.range n,
          (if k < i then (0 : ℝ) else if k = i then ((ms.getD i []).getD k 0 : ℝ) else 2 * ((ms.getD i []).getD k 0 : ℝ)) *
            monVal u v t (zs.getD i ⟨0, 0, 0⟩) * monVal u v t (zs.getD k ⟨0, 0, 0⟩) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hmi_mem : ms.getD i [] ∈ ms := by
      have hiM : i < ms.length := hlenM ▸ hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiM]; exact List.getElem_mem hiM
    have hcl : zs.length = (ms.getD i []).length := by
      rw [hlenZ, sqMatOK_sound ms hsq _ hmi_mem]
    have hp := polyEval_rowUpperTree u v t i (zs.getD i ⟨0, 0, 0⟩) (hz_get i) zs hzs (ms.getD i []) hcl (by omega)
    rw [hlenZ] at hp
    exact hp
  rw [Finset.sum_congr rfl fun i hi => by simp only [Function.comp_apply]; exact hterm i hi, ← Fin.sum_univ_eq_sum_range]
  have hsum2 : (∑ i : Fin n, ∑ k ∈ Finset.range n,
      (if k < i.val then (0 : ℝ) else if k = i.val then ((ms.getD i.val []).getD k 0 : ℝ) else 2 * ((ms.getD i.val []).getD k 0 : ℝ)) *
        monVal u v t (zs.getD i.val ⟨0, 0, 0⟩) * monVal u v t (zs.getD k ⟨0, 0, 0⟩)) =
      ∑ i : Fin n, ∑ j : Fin n,
        (if (j : ℕ) < i.val then (0 : ℝ) else if (j : ℕ) = i.val then ((ms.getD i.val []).getD j.val 0 : ℝ) else 2 * ((ms.getD i.val []).getD j.val 0 : ℝ)) *
          monVal u v t (zs.getD i.val ⟨0, 0, 0⟩) * monVal u v t (zs.getD j.val ⟨0, 0, 0⟩) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hsum2]
  have hsymR : ∀ i j : Fin n, (((ms.getD i.val []).getD j.val 0 : ℤ) : ℝ) = ((ms.getD j.val []).getD i.val 0 : ℤ) := by
    intro i j
    have hs := symMat_sound n ms hlenM.le (hlenM ▸ hsq) hsym i.val j.val (hlenM ▸ i.isLt) (hlenM ▸ j.isLt)
    exact congrArg Int.cast hs
  exact upper_sum_eq_full (fun i j : Fin n => (((ms.getD i.val []).getD j.val 0 : ℤ) : ℝ)) hsymR
    (fun i : Fin n => monVal u v t (zs.getD i.val ⟨0, 0, 0⟩))

noncomputable def evalMM (u v t : ℝ) (qs : List (List Mon4)) : ℝ :=
  (qs.map (evalM u v t)).sum

lemma evalMM_nil (u v t : ℝ) : evalMM u v t [] = 0 := by simp [evalMM]

lemma evalMM_cons (u v t : ℝ) (c : List Mon4) (qs : List (List Mon4)) :
    evalMM u v t (c :: qs) = evalM u v t c + evalMM u v t qs := by simp [evalMM]

lemma evalMM_append (u v t : ℝ) (q1 q2 : List (List Mon4)) :
    evalMM u v t (q1 ++ q2) = evalMM u v t q1 + evalMM u v t q2 := by simp [evalMM]

lemma evalMM_map_mulList (u v t : ℝ) (g : List Mon4) (qs : List (List Mon4)) :
    evalMM u v t (qs.map (mulListM g)) = evalM u v t g * evalMM u v t qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih =>
    simp only [List.map_cons, evalMM_cons, evalM_mulListM, ih]; ring

def toSTreeM (qs : List (List Mon4)) : STree Int :=
  sumTreesS 10 (qs.map (addTermsS .empty))

lemma valid_toSTreeM (qs : List (List Mon4)) : ValidS 12 (toSTreeM qs) := by
  unfold toSTreeM
  refine valid_sumTreesS 10 fun tr htr => ?_
  simp only [List.mem_map] at htr
  rcases htr with ⟨ch, _, rfl⟩
  exact valid_addTermsS valid_empty ch

lemma polyEval_toSTreeM (u v t : ℝ) (qs : List (List Mon4))
    (hqs : ∀ ch ∈ qs, ∀ m ∈ ch, m.i < 13 ∧ m.j < 13 ∧ m.k < 13) (hlen : qs.length ≤ 1024) :
    polyEval u v t (toSTreeM qs) = evalMM u v t qs := by
  unfold toSTreeM evalMM
  have hvalid : ∀ tr ∈ qs.map (addTermsS .empty), ValidS 12 tr := by
    intro tr htr; simp only [List.mem_map] at htr; rcases htr with ⟨ch, _, rfl⟩
    exact valid_addTermsS valid_empty ch
  have hcl : (qs.map (addTermsS .empty)).length ≤ 2 ^ 10 := by rw [List.length_map]; omega
  rw [polyEval_sumTreesS u v t 10 hvalid hcl, List.map_map]
  congr 1
  refine List.map_congr_left fun ch hch => ?_
  simp only [Function.comp_apply]
  rw [polyEval_addTermsS u v t valid_empty (hqs ch hch), polyEval_empty, zero_add]
  rfl



lemma evalMM_map_swapUVM (u v t : ℝ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map swapUVM) = evalMM v u t qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_swapUVM, ih]

lemma evalMM_map_swapVTM (u v t : ℝ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map swapVTM) = evalMM u t v qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_swapVTM, ih]

lemma evalMM_map_rotLeftM (u v t : ℝ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map rotLeftM) = evalMM v t u qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_rotLeftM, ih]

lemma evalMM_map_evalXX1M (u v t : ℝ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map evalXX1M) = evalMM u u 1 qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_evalXX1M, ih]

lemma evalMM_map_scaleM (u v t : ℝ) (c : ℤ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map (scaleM c)) = (c : ℝ) * evalMM u v t qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_scaleM, ih]; ring

lemma evalMM_of_eqS {xs ys : List (List Mon4)}
    (hx : (xs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true)
    (hy : (ys.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true)
    (hxL : xs.length ≤ 1024) (hyL : ys.length ≤ 1024)
    (heq : eqS (toSTreeM xs) (toSTreeM ys) = true) (u v t : ℝ) :
    evalMM u v t xs = evalMM u v t ys := by
  have hx' : ∀ ch ∈ xs, ∀ m ∈ ch, m.i < 13 ∧ m.j < 13 ∧ m.k < 13 := by
    intro ch hch m hm
    have hc := (List.all_eq_true.mp hx) ch hch
    have h := (List.all_eq_true.mp hc) m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hy' : ∀ ch ∈ ys, ∀ m ∈ ch, m.i < 13 ∧ m.j < 13 ∧ m.k < 13 := by
    intro ch hch m hm
    have hc := (List.all_eq_true.mp hy) ch hch
    have h := (List.all_eq_true.mp hc) m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  rw [← polyEval_toSTreeM u v t xs hx' hxL, ← polyEval_toSTreeM u v t ys hy' hyL]
  exact polyEval_eqS u v t (valid_toSTreeM xs) (valid_toSTreeM ys) heq

def q0_M : List Mon4 := [⟨0, 0, 0, 1⟩]
def q1_M : List Mon4 := [⟨0, 0, 1, 1⟩, ⟨1, 1, 0, -1⟩]
def w_M : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨2, 0, 0, -1⟩, ⟨0, 2, 0, -1⟩, ⟨2, 2, 0, 1⟩]
def q2_M : List Mon4 := mulListM [⟨0, 0, 0, 2⟩] (mulListM q1_M q1_M) ++ scaleM (-1) w_M
def q3_M : List Mon4 := mulListM (scaleM 2 q1_M) q2_M ++ scaleM (-1) (mulListM w_M q1_M)
def q4_M : List Mon4 := mulListM (scaleM 2 q1_M) q3_M ++ scaleM (-1) (mulListM w_M q2_M)
def q5_M : List Mon4 := mulListM (scaleM 2 q1_M) q4_M ++ scaleM (-1) (mulListM w_M q3_M)
def q6_M : List Mon4 := mulListM (scaleM 2 q1_M) q5_M ++ scaleM (-1) (mulListM w_M q4_M)

lemma evalM_q0 (u v t : ℝ) : evalM u v t q0_M = projectedPower u v t 0 := by simp [q0_M, projectedPower, evalM]
lemma evalM_q1 (u v t : ℝ) : evalM u v t q1_M = projectedPower u v t 1 := by simp [q1_M, projectedPower, evalM]; ring
lemma evalM_w (u v t : ℝ) : evalM u v t w_M = (1 - u ^ 2) * (1 - v ^ 2) := by simp [w_M, evalM]; ring
lemma evalM_q2 (u v t : ℝ) : evalM u v t q2_M = projectedPower u v t 2 := by
  simp only [q2_M, projectedPower, evalM_append, evalM_mulListM, evalM_scaleM, evalM_q1, evalM_w]; simp [evalM]; ring
lemma evalM_q3 (u v t : ℝ) : evalM u v t q3_M = projectedPower u v t 3 := by
  simp only [q3_M, projectedPower, evalM_append, evalM_mulListM, evalM_scaleM, evalM_q1, evalM_q2, evalM_w]; ring
lemma evalM_q4 (u v t : ℝ) : evalM u v t q4_M = projectedPower u v t 4 := by
  simp only [q4_M, projectedPower, evalM_append, evalM_mulListM, evalM_scaleM, evalM_q1, evalM_q2, evalM_q3, evalM_w]; ring
lemma evalM_q5 (u v t : ℝ) : evalM u v t q5_M = projectedPower u v t 5 := by
  simp only [q5_M, projectedPower, evalM_append, evalM_mulListM, evalM_scaleM, evalM_q1, evalM_q3, evalM_q4, evalM_w]; ring
lemma evalM_q6 (u v t : ℝ) : evalM u v t q6_M = projectedPower u v t 6 := by
  simp only [q6_M, projectedPower, evalM_append, evalM_mulListM, evalM_scaleM, evalM_q1, evalM_q4, evalM_q5, evalM_w]; ring

def mulTermsByM (ys : List Mon4) (xs : List Mon4) : List (List Mon4) :=
  xs.map fun m => mulMonM m.c m.i m.j m.k ys

lemma evalMM_mulTermsByM (u v t : ℝ) (ys xs : List Mon4) :
    evalMM u v t (mulTermsByM ys xs) = evalM u v t xs * evalM u v t ys := by
  induction xs with
  | nil => simp [mulTermsByM, evalMM, evalM]
  | cons m ms ih => simp only [mulTermsByM] at ih ⊢; simp only [List.map_cons, evalMM_cons, evalM_mulMonM, evalM_cons]; rw [ih]; ring

lemma evalMM_sumCoeff (qs : List (List Mon4)) : ((qs.map sumCoeffM).sum : ℝ) = evalMM 1 1 1 qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, evalMM_cons, sumCoeffM_eq, ih]

def eval1XXM (ms : List Mon4) : List Mon4 := ms.map fun m => ⟨m.j + m.k, 0, 0, m.c⟩
def evalX1XM (ms : List Mon4) : List Mon4 := ms.map fun m => ⟨m.i + m.k, 0, 0, m.c⟩

lemma evalM_eval1XXM (u v t : ℝ) (ms : List Mon4) :
    evalM u v t (eval1XXM ms) = evalM 1 u u ms :=
  evalM_map_mon 1 u u u v t _ (fun m => by simp [pow_add]; ring) ms

lemma evalM_evalX1XM (u v t : ℝ) (ms : List Mon4) :
    evalM u v t (evalX1XM ms) = evalM u 1 u ms :=
  evalM_map_mon u 1 u u v t _ (fun m => by simp [pow_add]; ring) ms

lemma evalMM_map_eval1XXM (u v t : ℝ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map eval1XXM) = evalMM 1 u u qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_eval1XXM, ih]

lemma evalMM_map_evalX1XM (u v t : ℝ) (qs : List (List Mon4)) :
    evalMM u v t (qs.map evalX1XM) = evalMM u 1 u qs := by
  induction qs with
  | nil => simp [evalMM]
  | cons ch qs ih => simp only [List.map_cons, evalMM_cons, evalM_evalX1XM, ih]

lemma fBlock_psd {n : Nat} {den W : ℤ} {dk : List ℤ} {Ms Bs : List (List ℤ)}
    (hmeta : (decide (0 < den) && decide (0 < W) &&
      (dk.all fun x => decide (x ≥ 0)) &&
      decide (Ms.length = n) && decide (Bs.length = n) &&
      sqMatOK n Ms && symMat n Ms &&
      rowBatchOK W Bs dk 0 Ms Bs) = true)
    (w : Fin n → ℝ) :
    0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) * w a * w b := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨⟨⟨hden, hW⟩, hdk⟩, hmL⟩, hbL⟩, hsq⟩, hsym⟩, hbatch⟩
  exact diagDom_psd_parts hden hW hdk hmL hbL hsq hsym
    (fun i => by simpa [Nat.zero_add] using rowBatchOK_sound W Bs dk 0 Ms Bs hbatch i.val (by rw [hmL]; exact i.isLt)) w

lemma sosBlock_nonneg {n : Nat} {den W : ℤ} {dk : List ℤ} {Z : List Mon3}
    {Ms Bs : List (List ℤ)} {qs : List (List Mon4)}
    (hn128 : n ≤ 128)
    (hmeta : (decide (0 < den) && decide (0 < W) &&
      (dk.all fun x => decide (x ≥ 0)) &&
      decide (Ms.length = n) && decide (Bs.length = n) &&
      decide (Z.length = n) &&
      sqMatOK n Ms && symMat n Ms &&
      (Z.all fun z => decide (z.i < 7 && z.j < 7 && z.k < 7)) &&
      (qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide (qs.length ≤ 1024)) = true)
    (hrows : rowBatchOK W Bs dk 0 Ms Bs = true)
    (hpoly : eqS (symUpperTree n Z Ms) (toSTreeM qs) = true)
    (u v t : ℝ) : 0 ≤ evalMM u v t qs := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hden, hW⟩, hdk⟩, hmL⟩, hbL⟩, hzL⟩, hsq⟩, hsym⟩, hzB⟩, hqB⟩, hqL⟩
  have hpsd := diagDom_psd_parts hden hW hdk hmL hbL hsq hsym
    (fun i => by simpa [Nat.zero_add] using rowBatchOK_sound W Bs dk 0 Ms Bs hrows i.val (by rw [hmL]; exact i.isLt))
    (fun i : Fin n => monVal u v t (Z.getD i.val ⟨0, 0, 0⟩))
  have hzB' : ∀ z ∈ Z, z.i < 7 ∧ z.j < 7 ∧ z.k < 7 := by
    intro z hz
    have h := (List.all_eq_true.mp hzB) z hz
    simp only [decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hqB' : ∀ ch ∈ qs, ∀ m ∈ ch, m.i < 13 ∧ m.j < 13 ∧ m.k < 13 := by
    intro ch hch m hm'
    have hc := (List.all_eq_true.mp hqB) ch hch
    have h := (List.all_eq_true.mp hc) m hm'
    simp only [decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hsymT := polyEval_symUpperTree u v t Z Ms hzB' hzL hn128 hmL hsq hsym
  have htoT := polyEval_toSTreeM u v t qs hqB' hqL
  have heqT := polyEval_eqS u v t (valid_symUpperTree n Z Ms) (valid_toSTreeM qs) hpoly
  have heval_eq : evalMM u v t qs =
      ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) *
        monVal u v t (Z.getD a.val ⟨0, 0, 0⟩) * monVal u v t (Z.getD b.val ⟨0, 0, 0⟩) := by
    rw [← htoT, ← heqT, hsymT]
  have hden_pos : (0 : ℝ) < den := by exact_mod_cast hden
  rw [heval_eq]
  have hscaled : 0 ≤ (den : ℝ) *
      ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
        monVal u v t (Z.getD a.val ⟨0, 0, 0⟩) * monVal u v t (Z.getD b.val ⟨0, 0, 0⟩) :=
    mul_nonneg hden_pos.le hpsd
  have hsim : (den : ℝ) *
      ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
        monVal u v t (Z.getD a.val ⟨0, 0, 0⟩) * monVal u v t (Z.getD b.val ⟨0, 0, 0⟩) =
      ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) *
        monVal u v t (Z.getD a.val ⟨0, 0, 0⟩) * monVal u v t (Z.getD b.val ⟨0, 0, 0⟩) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    field_simp [hden_pos.ne']
  linarith

end Sphere.Work.M604
