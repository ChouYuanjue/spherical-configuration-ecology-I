import SphereWork.M605.Base

namespace Sphere.Work.M605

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

lemma fBlockCongr_psd {n r : Nat} {denR denN W : ℤ} {dk : List ℤ}
    {Ns Rs Bs Ms : List (List ℤ)}
    (hmeta : (decide (0 < denR) && decide (0 < denN) && decide (0 < W) &&
      (dk.all fun x => decide (x ≥ 0)) &&
      decide (Rs.length = r) && decide (Bs.length = r) &&
      decide (Ns.length = n) && decide (Ms.length = n) &&
      sqMatOK r Rs && symMat r Rs &&
      sqMatOK r Ns && sqMatOK n Ms &&
      rowBatchOK W Bs dk 0 Rs Bs &&
      matNRNT_ok Ns Rs Ms) = true)
    (w : Fin n → ℝ) :
    0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / ((denR * denN ^ 2 : ℤ) : ℝ) * w a * w b := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdenR, hdenN⟩, hW⟩, hdk⟩, hrL⟩, hbL⟩, hnL⟩, hmL⟩, hrSq⟩, hrSym⟩, hnSq⟩, hmSq⟩, hbatch⟩, hnrnt⟩
  have hR_psd : ∀ z : Fin r → ℝ,
      0 ≤ ∑ p : Fin r, ∑ q : Fin r, (((Rs.getD p.val []).getD q.val 0 : ℤ) : ℝ) / (denR : ℝ) * z p * z q :=
    diagDom_psd_parts hdenR hW hdk hrL hbL hrSq hrSym
      (fun i => by simpa [Nat.zero_add] using rowBatchOK_sound W Bs dk 0 Rs Bs hbatch i.val (by rw [hrL]; exact i.isLt))
  have hM_eq := matNRNT_ok_sound Ns Rs Ms hnL hnSq hrL hrSq hmL hmSq hnrnt
  set z : Fin r → ℝ := fun p => ∑ a : Fin n, ((Ns.getD a.val []).getD p.val 0 : ℝ) * w a
  have hz_nn := hR_psd z
  have hdenN_pos : (0 : ℝ) < denN := by exact_mod_cast hdenN
  have hsum_eq : ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / ((denR * denN ^ 2 : ℤ) : ℝ) * w a * w b =
      (∑ p : Fin r, ∑ q : Fin r, (((Rs.getD p.val []).getD q.val 0 : ℤ) : ℝ) / (denR : ℝ) * z p * z q) / ((denN : ℝ) ^ 2) := by
    have hs1 : ∀ a b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / ((denR * denN ^ 2 : ℤ) : ℝ) * w a * w b =
        ∑ p : Fin r, ∑ q : Fin r,
          ((((Rs.getD p.val []).getD q.val 0 : ℤ) : ℝ) / (denR : ℝ) *
            (((Ns.getD a.val []).getD p.val 0 : ℝ) * w a) * (((Ns.getD b.val []).getD q.val 0 : ℝ) * w b)) / ((denN : ℝ) ^ 2) := by
      intro a b
      rw [hM_eq a b]
      simp only [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      push_cast; ring
    simp_rw [hs1, ← Finset.sum_div]
    congr 1
    symm
    dsimp only [z]
    have hrhs : ∀ p q : Fin r,
        (((Rs.getD p.val []).getD q.val 0 : ℤ) : ℝ) / (denR : ℝ) *
          (∑ a : Fin n, ((Ns.getD a.val []).getD p.val 0 : ℝ) * w a) *
          (∑ b : Fin n, ((Ns.getD b.val []).getD q.val 0 : ℝ) * w b) =
        ∑ a : Fin n, ∑ b : Fin n,
          (((Rs.getD p.val []).getD q.val 0 : ℤ) : ℝ) / (denR : ℝ) *
            (((Ns.getD a.val []).getD p.val 0 : ℝ) * w a) * (((Ns.getD b.val []).getD q.val 0 : ℝ) * w b) := by
      intro p q
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hrhs]
    have hswap1 : ∀ p : Fin r,
        (∑ q : Fin r, ∑ a : Fin n, ∑ b : Fin n,
          (((Rs.getD p.val []).getD q.val 0 : ℤ) : ℝ) / (denR : ℝ) *
            (((Ns.getD a.val []).getD p.val 0 : ℝ) * w a) * (((Ns.getD b.val []).getD q.val 0 : ℝ) * w b)) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ q : Fin r,
          (((Rs.getD p.val []).getD q.val 0 : ℤ) : ℝ) / (denR : ℝ) *
            (((Ns.getD a.val []).getD p.val 0 : ℝ) * w a) * (((Ns.getD b.val []).getD q.val 0 : ℝ) * w b) := fun p => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  rw [hsum_eq]
  exact div_nonneg hz_nn (sq_nonneg _)

-- Sparse column congruence SOS tree for M605 (singular SOS blocks)
lemma mon_bounds_mulListM : ∀ {xs ys : List Mon4},
    (∀ m ∈ xs, m.i < 7 ∧ m.j < 7 ∧ m.k < 7) →
    (∀ m ∈ ys, m.i < 7 ∧ m.j < 7 ∧ m.k < 7) →
    ∀ m ∈ mulListM xs ys, m.i < 13 ∧ m.j < 13 ∧ m.k < 13
  | [], _, _, _, m, hm => by simp [mulListM] at hm
  | a :: as, ys, hxs, hys, m, hm => by
    have ha := hxs a (by simp)
    have has : ∀ x ∈ as, x.i < 7 ∧ x.j < 7 ∧ x.k < 7 := fun x hx => hxs x (by simp [hx])
    simp only [mulListM, List.mem_append] at hm
    rcases hm with hm1 | hm2
    · unfold mulMonM at hm1
      rcases List.mem_map.mp hm1 with ⟨m0, hm0, rfl⟩
      have hb := hys m0 hm0
      exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · exact mon_bounds_mulListM has hys m hm2

lemma mon_bounds_mulListM_scaleM {w : ℤ} {ci cj : List Mon4}
    (hci : ∀ m ∈ ci, m.i < 7 ∧ m.j < 7 ∧ m.k < 7)
    (hcj : ∀ m ∈ cj, m.i < 7 ∧ m.j < 7 ∧ m.k < 7) :
    ∀ m ∈ mulListM (scaleM w ci) cj, m.i < 13 ∧ m.j < 13 ∧ m.k < 13 := by
  have hsc : ∀ m ∈ scaleM w ci, m.i < 7 ∧ m.j < 7 ∧ m.k < 7 := by
    intro m hm
    rcases List.mem_map.mp hm with ⟨m0, hm0, rfl⟩
    exact hci m0 hm0
  exact mon_bounds_mulListM hsc hcj

def addCongrChunk4 (i j0 : Nat) (ci : List Mon4) (tr : STree Int) :
    List (List Mon4) → List ℤ → STree Int
  | [], _ => tr
  | _, [] => tr
  | cj :: cs, r :: rs =>
    let w := if j0 < i then 0 else if j0 == i then r else 2 * r
    let tr' := if w == 0 then tr else addTermsS tr (mulListM (scaleM w ci) cj)
    addCongrChunk4 i (j0 + 1) ci tr' cs rs

def rowCongrChunks (i j0 : Nat) (ci : List Mon4) :
    Nat → List (List Mon4) → List ℤ → List (STree Int)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, _, [] => []
  | f + 1, cs, rs =>
    addCongrChunk4 i j0 ci .empty (cs.take 4) (rs.take 4) ::
      rowCongrChunks i (j0 + 4) ci f (cs.drop 4) (rs.drop 4)

def rowCongrTree (i : Nat) (ci : List Mon4) (cs : List (List Mon4)) (rs : List ℤ) : STree Int :=
  sumTreesS 6 (rowCongrChunks i 0 ci 32 cs rs)

def congrUpperTree (r : Nat) (cs : List (List Mon4)) (Rs : List (List ℤ)) : STree Int :=
  sumTreesS 7 ((List.range r).map fun i => rowCongrTree i (cs.getD i []) cs (Rs.getD i []))

lemma valid_addCongrChunk4 (i j0 : Nat) (ci : List Mon4) {tr : STree Int} (ht : ValidS 12 tr)
    (cs : List (List Mon4)) (rs : List ℤ) :
    ValidS 12 (addCongrChunk4 i j0 ci tr cs rs) := by
  induction cs generalizing j0 tr rs with
  | nil => simpa [addCongrChunk4] using ht
  | cons cj cs ih =>
    cases rs with
    | nil => simpa [addCongrChunk4] using ht
    | cons r rs =>
      dsimp only [addCongrChunk4]
      by_cases hw : ((if j0 < i then 0 else if j0 == i then r else 2 * r) == 0) = true
      · simp only [hw, ↓reduceIte]; exact ih (j0 + 1) ht rs
      · have hwf : ((if j0 < i then 0 else if j0 == i then r else 2 * r) == 0) = false := Bool.eq_false_iff.mpr hw
        simp only [hwf, Bool.false_eq_true, ↓reduceIte]; exact ih (j0 + 1) (valid_addTermsS ht _) rs

lemma valid_rowCongrChunks (i j0 : Nat) (ci : List Mon4) (f : Nat) (cs : List (List Mon4)) (rs : List ℤ) :
    ∀ tr ∈ rowCongrChunks i j0 ci f cs rs, ValidS 12 tr := by
  induction f generalizing j0 cs rs with
  | zero => intro tr h; simp [rowCongrChunks] at h
  | succ f ih =>
    cases cs with
    | nil => intro tr h; simp [rowCongrChunks] at h
    | cons cj cs' =>
      cases rs with
      | nil => intro tr h; simp [rowCongrChunks] at h
      | cons r rs' =>
        intro tr h
        simp only [rowCongrChunks, List.mem_cons] at h
        rcases h with rfl | h'
        · exact valid_addCongrChunk4 i j0 ci valid_empty _ _
        · exact ih (j0 + 4) _ _ tr h'

lemma valid_rowCongrTree (i : Nat) (ci : List Mon4) (cs : List (List Mon4)) (rs : List ℤ) :
    ValidS 12 (rowCongrTree i ci cs rs) :=
  valid_sumTreesS 6 (valid_rowCongrChunks i 0 ci 32 cs rs)

lemma valid_congrUpperTree (r : Nat) (cs : List (List Mon4)) (Rs : List (List ℤ)) :
    ValidS 12 (congrUpperTree r cs Rs) := by
  unfold congrUpperTree
  refine valid_sumTreesS 7 fun tr htr => ?_
  simp only [List.mem_map] at htr
  rcases htr with ⟨i, _, rfl⟩
  exact valid_rowCongrTree _ _ _ _

lemma rowCongrChunks_len (i j0 : Nat) (ci : List Mon4) (f : Nat) (cs : List (List Mon4)) (rs : List ℤ) :
    (rowCongrChunks i j0 ci f cs rs).length ≤ f := by
  induction f generalizing j0 cs rs with
  | zero => simp [rowCongrChunks]
  | succ f ih =>
    cases cs with
    | nil => simp [rowCongrChunks]
    | cons _ _ =>
      cases rs with
      | nil => simp [rowCongrChunks]
      | cons _ _ => simp only [rowCongrChunks, List.length_cons]; exact Nat.succ_le_succ (ih (j0 + 4) _ _)

lemma polyEval_addCongrChunk4 (u v t : ℝ) (i j0 : Nat) (ci : List Mon4) {tr : STree Int} (ht : ValidS 12 tr)
    (hci : ∀ m ∈ ci, m.i < 7 ∧ m.j < 7 ∧ m.k < 7)
    (cs : List (List Mon4)) (hcs : ∀ c ∈ cs, ∀ m ∈ c, m.i < 7 ∧ m.j < 7 ∧ m.k < 7)
    (rs : List ℤ) (hlen : cs.length = rs.length) :
    polyEval u v t (addCongrChunk4 i j0 ci tr cs rs) =
      polyEval u v t tr + ∑ k ∈ Finset.range cs.length,
        (if j0 + k < i then (0 : ℝ) else if j0 + k = i then (rs.getD k 0 : ℝ) else 2 * (rs.getD k 0 : ℝ)) *
          evalM u v t ci * evalM u v t (cs.getD k []) := by
  induction cs generalizing j0 tr rs with
  | nil => simp [addCongrChunk4]
  | cons cj cs ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      have hlen' : cs.length = rs.length := by simpa using hlen
      have hcj := hcs cj (by simp)
      have hcs' : ∀ c ∈ cs, ∀ m ∈ c, m.i < 7 ∧ m.j < 7 ∧ m.k < 7 := fun c hc => hcs c (by simp [hc])
      simp only [addCongrChunk4, List.length_cons, Finset.sum_range_succ']
      set wZ : ℤ := if j0 < i then 0 else if j0 == i then r else 2 * r
      have hwR : (wZ : ℝ) = if j0 < i then (0 : ℝ) else if j0 = i then (r : ℝ) else 2 * (r : ℝ) := by
        simp only [wZ]; split_ifs <;> simp_all
      have hstep : polyEval u v t (if wZ == 0 then tr else addTermsS tr (mulListM (scaleM wZ ci) cj)) =
          polyEval u v t tr + (wZ : ℝ) * evalM u v t ci * evalM u v t cj := by
        by_cases hw0 : wZ = 0
        · simp [hw0]
        · have hne : (wZ == 0) = false := by simp [hw0]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [polyEval_addTermsS u v t ht (mon_bounds_mulListM_scaleM hci hcj)]
          change polyEval u v t tr + evalM u v t (mulListM (scaleM wZ ci) cj) = _
          rw [evalM_mulListM, evalM_scaleM]
      have htr' : ValidS 12 (if wZ == 0 then tr else addTermsS tr (mulListM (scaleM wZ ci) cj)) := by
        split_ifs
        · exact ht
        · exact valid_addTermsS ht _
      rw [ih (j0 + 1) htr' hcs' rs hlen', hstep, hwR]
      have hs_eq : ∑ k ∈ Finset.range cs.length,
          (if j0 + 1 + k < i then (0 : ℝ) else if j0 + 1 + k = i then (rs.getD k 0 : ℝ) else 2 * (rs.getD k 0 : ℝ)) *
            evalM u v t ci * evalM u v t (cs.getD k []) =
          ∑ k ∈ Finset.range cs.length,
          (if j0 + (k + 1) < i then (0 : ℝ) else if j0 + (k + 1) = i then ((r :: rs).getD (k + 1) 0 : ℝ) else 2 * ((r :: rs).getD (k + 1) 0 : ℝ)) *
            evalM u v t ci * evalM u v t ((cj :: cs).getD (k + 1) []) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have ha1 : j0 + 1 + k = j0 + (k + 1) := by omega
        rw [ha1]; rfl
      rw [hs_eq]
      simp only [Nat.add_zero, List.getD_cons_zero]
      ring

lemma polyEval_rowCongrChunks (u v t : ℝ) (i j0 : Nat) (ci : List Mon4) (f : Nat)
    (hci : ∀ m ∈ ci, m.i < 7 ∧ m.j < 7 ∧ m.k < 7)
    (cs : List (List Mon4)) (hcs : ∀ c ∈ cs, ∀ m ∈ c, m.i < 7 ∧ m.j < 7 ∧ m.k < 7)
    (rs : List ℤ) (hlen : cs.length = rs.length) (hf : cs.length ≤ 4 * f) :
    ((rowCongrChunks i j0 ci f cs rs).map (polyEval u v t)).sum =
      ∑ k ∈ Finset.range cs.length,
        (if j0 + k < i then (0 : ℝ) else if j0 + k = i then (rs.getD k 0 : ℝ) else 2 * (rs.getD k 0 : ℝ)) *
          evalM u v t ci * evalM u v t (cs.getD k []) := by
  induction f generalizing j0 cs rs with
  | zero =>
    have : cs.length = 0 := by omega
    rw [List.length_eq_zero_iff] at this; subst this
    simp [rowCongrChunks]
  | succ f ih =>
    cases cs with
    | nil => simp [rowCongrChunks]
    | cons cj cs' =>
      cases rs with
      | nil => simp at hlen
      | cons r rs' =>
        set cs0 := cj :: cs'
        set rs0 := r :: rs'
        have hcst : (cs0.take 4).length = (rs0.take 4).length := by rw [List.length_take, List.length_take, hlen]
        have hcsd : (cs0.drop 4).length = (rs0.drop 4).length := by rw [List.length_drop, List.length_drop, hlen]
        have hcd4 : (cs0.drop 4).length ≤ 4 * f := by rw [List.length_drop]; simp only [cs0] at hf ⊢; omega
        simp only [cs0, rs0, rowCongrChunks, List.map_cons, List.sum_cons]
        rw [polyEval_addCongrChunk4 u v t i j0 ci valid_empty hci (cs0.take 4) (fun c hc => hcs c (List.mem_of_mem_take hc)) (rs0.take 4) hcst]
        rw [polyEval_empty, zero_add]
        rw [ih (j0 + 4) (cs0.drop 4) (fun c hc => hcs c (List.mem_of_mem_drop hc)) (rs0.drop 4) hcsd hcd4]
        have hlen_split : cs0.length = (cs0.take 4).length + (cs0.drop 4).length := by rw [List.length_take, List.length_drop]; omega
        rw [hlen_split, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hkt : k < 4 := by rw [List.length_take] at hk; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkt, cs0, rs0]
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [List.length_drop] at hk
          simp only [cs0, List.length_cons] at hk
          have htlen : (cs0.take 4).length = 4 := by
            rw [List.length_take]; simp only [cs0, List.length_cons]; omega
          rw [htlen, show j0 + 4 + k = j0 + (4 + k) from by omega]
          simp only [cs0, rs0, List.getD_eq_getElem?_getD, List.getElem?_drop]

lemma polyEval_rowCongrTree (u v t : ℝ) (i : Nat) (ci : List Mon4)
    (hci : ∀ m ∈ ci, m.i < 7 ∧ m.j < 7 ∧ m.k < 7)
    (cs : List (List Mon4)) (hcs : ∀ c ∈ cs, ∀ m ∈ c, m.i < 7 ∧ m.j < 7 ∧ m.k < 7)
    (rs : List ℤ) (hlen : cs.length = rs.length) (h128 : cs.length ≤ 128) :
    polyEval u v t (rowCongrTree i ci cs rs) =
      ∑ k ∈ Finset.range cs.length,
        (if k < i then (0 : ℝ) else if k = i then (rs.getD k 0 : ℝ) else 2 * (rs.getD k 0 : ℝ)) *
          evalM u v t ci * evalM u v t (cs.getD k []) := by
  unfold rowCongrTree
  have hcl : (rowCongrChunks i 0 ci 32 cs rs).length ≤ 2 ^ 6 := by
    have := rowCongrChunks_len i 0 ci 32 cs rs; omega
  rw [polyEval_sumTreesS u v t 6 (valid_rowCongrChunks i 0 ci 32 cs rs) hcl]
  simpa using polyEval_rowCongrChunks u v t i 0 ci 32 hci cs hcs rs hlen (by omega)

lemma polyEval_congrUpperTree (u v t : ℝ) {r : Nat} (cs : List (List Mon4)) (Rs : List (List ℤ))
    (hcs : ∀ c ∈ cs, ∀ m ∈ c, m.i < 7 ∧ m.j < 7 ∧ m.k < 7)
    (hlenC : cs.length = r) (h128 : r ≤ 128)
    (hlenR : Rs.length = r) (hsq : sqMatOK r Rs = true) (hsym : symMat r Rs = true) :
    polyEval u v t (congrUpperTree r cs Rs) =
      ∑ a : Fin r, ∑ b : Fin r, (((Rs.getD a.val []).getD b.val 0 : ℤ) : ℝ) *
        evalM u v t (cs.getD a.val []) * evalM u v t (cs.getD b.val []) := by
  unfold congrUpperTree
  have hvalid : ∀ tr ∈ (List.range r).map (fun i => rowCongrTree i (cs.getD i []) cs (Rs.getD i [])),
      ValidS 12 tr := by
    intro tr htr; simp only [List.mem_map] at htr; rcases htr with ⟨i, _, rfl⟩
    exact valid_rowCongrTree _ _ _ _
  have hlenRc : ((List.range r).map fun i => rowCongrTree i (cs.getD i []) cs (Rs.getD i [])).length ≤ 2 ^ 7 := by
    rw [List.length_map, List.length_range]; omega
  rw [polyEval_sumTreesS u v t 7 hvalid hlenRc, List.map_map, list_map_range_sum]
  have hc_get : ∀ i : Nat, ∀ m ∈ cs.getD i [], m.i < 7 ∧ m.j < 7 ∧ m.k < 7 := by
    intro i m hm
    by_cases hi : i < cs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hm
      exact hcs _ (List.getElem_mem hi) m hm
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hm
      simp at hm
  have hterm : ∀ i ∈ Finset.range r,
      polyEval u v t (rowCongrTree i (cs.getD i []) cs (Rs.getD i [])) =
        ∑ k ∈ Finset.range r,
          (if k < i then (0 : ℝ) else if k = i then ((Rs.getD i []).getD k 0 : ℝ) else 2 * ((Rs.getD i []).getD k 0 : ℝ)) *
            evalM u v t (cs.getD i []) * evalM u v t (cs.getD k []) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hri_mem : Rs.getD i [] ∈ Rs := by
      have hiR : i < Rs.length := hlenR ▸ hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiR]; exact List.getElem_mem hiR
    have hcl : cs.length = (Rs.getD i []).length := by
      rw [hlenC, sqMatOK_sound Rs hsq _ hri_mem]
    have hp := polyEval_rowCongrTree u v t i (cs.getD i []) (hc_get i) cs hcs (Rs.getD i []) hcl (by omega)
    rw [hlenC] at hp
    exact hp
  rw [Finset.sum_congr rfl fun i hi => by simp only [Function.comp_apply]; exact hterm i hi, ← Fin.sum_univ_eq_sum_range]
  have hsum2 : (∑ i : Fin r, ∑ k ∈ Finset.range r,
      (if k < i.val then (0 : ℝ) else if k = i.val then ((Rs.getD i.val []).getD k 0 : ℝ) else 2 * ((Rs.getD i.val []).getD k 0 : ℝ)) *
        evalM u v t (cs.getD i.val []) * evalM u v t (cs.getD k [])) =
      ∑ i : Fin r, ∑ j : Fin r,
        (if (j : ℕ) < i.val then (0 : ℝ) else if (j : ℕ) = i.val then ((Rs.getD i.val []).getD j.val 0 : ℝ) else 2 * ((Rs.getD i.val []).getD j.val 0 : ℝ)) *
          evalM u v t (cs.getD i.val []) * evalM u v t (cs.getD j.val []) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hsum2]
  have hsymR : ∀ i j : Fin r, (((Rs.getD i.val []).getD j.val 0 : ℤ) : ℝ) = ((Rs.getD j.val []).getD i.val 0 : ℤ) := by
    intro i j
    have hs := symMat_sound r Rs hlenR.le (hlenR ▸ hsq) hsym i.val j.val (hlenR ▸ i.isLt) (hlenR ▸ j.isLt)
    exact congrArg Int.cast hs
  exact upper_sum_eq_full (fun i j : Fin r => (((Rs.getD i.val []).getD j.val 0 : ℤ) : ℝ)) hsymR
    (fun i : Fin r => evalM u v t (cs.getD i.val []))

lemma sosCongrBlock_nonneg {r : Nat} {den W : ℤ} {dk : List ℤ}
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
    (hpoly : eqS (congrUpperTree r cs Rs) (toSTreeM qs) = true)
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
  have heqT := polyEval_eqS u v t (valid_congrUpperTree r cs Rs) (valid_toSTreeM qs) hpoly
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
