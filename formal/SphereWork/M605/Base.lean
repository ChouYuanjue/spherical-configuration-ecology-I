import SphereTasks.Part6

open scoped BigOperators

set_option autoImplicit false

namespace Sphere.Work.M605

-- =========================================================================
-- Interval arithmetic helpers for Minorant (p vs H, Mobius chains)
-- =========================================================================

abbrev IV := Int × Int

def InIV (iv : IV) (x : ℝ) (den : ℤ) : Prop :=
  (iv.1 : ℝ) ≤ (den : ℝ) * x ∧ (den : ℝ) * x ≤ (iv.2 : ℝ)

def idivDn (a b : ℤ) : ℤ :=
  if a ≥ 0 then a / b else -((-a + b - 1) / b)

def idivUp (a b : ℤ) : ℤ :=
  if a ≥ 0 then (a + b - 1) / b else -((-a) / b)

lemma idivDn_mul_le (a b : ℤ) (hb : 0 < b) : idivDn a b * b ≤ a := by
  unfold idivDn
  split_ifs with ha
  · have hdiv := Int.ediv_mul_add_emod a b
    have hmod := Int.emod_nonneg a hb.ne'
    nlinarith
  · have hdiv := Int.ediv_mul_add_emod (-a + b - 1) b
    have hmod2 : (-a + b - 1) % b < b := Int.emod_lt_of_pos (-a + b - 1) hb
    nlinarith

lemma le_idivUp_mul (a b : ℤ) (hb : 0 < b) : a ≤ idivUp a b * b := by
  unfold idivUp
  split_ifs with ha
  · have hdiv := Int.ediv_mul_add_emod (a + b - 1) b
    have hmod2 : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
    nlinarith
  · rw [neg_mul, le_neg]
    have hdiv := Int.ediv_mul_add_emod (-a) b
    have hmod := Int.emod_nonneg (-a) hb.ne'
    nlinarith

def ivRat (p q den : ℤ) : IV :=
  (idivDn (p * den) q, idivUp (p * den) q)

lemma inIV_ivRat (p q den : ℤ) (hq : 0 < q) (_hd : 0 < den) :
    InIV (ivRat p q den) ((p : ℝ) / q) den := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((idivDn (p * den) q * q : ℤ) : ℝ) ≤ ((p * den : ℤ) : ℝ) := by
    exact_mod_cast idivDn_mul_le (p * den) q hq
  have h2 : ((p * den : ℤ) : ℝ) ≤ ((idivUp (p * den) q * q : ℤ) : ℝ) := by
    exact_mod_cast le_idivUp_mul (p * den) q hq
  push_cast at h1 h2
  constructor <;> simp only [ivRat]
  · rw [mul_div_assoc', le_div_iff₀ hqR]; linarith
  · rw [mul_div_assoc', div_le_iff₀ hqR]; linarith

-- =========================================================================
-- Sparse Binary Trie STree for 3-variable polynomials (deg <= 10)
-- =========================================================================

structure Mon3 where
  i : Nat
  j : Nat
  k : Nat
  deriving Repr, DecidableEq

structure Mon4 where
  i : Nat
  j : Nat
  k : Nat
  c : Int
  deriving Repr, DecidableEq

inductive STree (α : Type) where
  | empty : STree α
  | leaf : α → STree α
  | node : STree α → STree α → STree α

def mIdx (i j k : Nat) : Nat := (i * 13 + j) * 13 + k

def addAtS : Nat → STree Int → Nat → Int → STree Int
  | 0, .empty, _, c => .leaf c
  | 0, .leaf v, _, c => .leaf (v + c)
  | n + 1, .empty, idx, c =>
    if idx % 2 == 0 then .node (addAtS n .empty (idx / 2) c) .empty
    else .node .empty (addAtS n .empty (idx / 2) c)
  | n + 1, .node l r, idx, c =>
    if idx % 2 == 0 then .node (addAtS n l (idx / 2) c) r
    else .node l (addAtS n r (idx / 2) c)
  | _, t, _, _ => t

def mergeS : STree Int → STree Int → STree Int
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (a + b)
  | .node l1 r1, .node l2 r2 => .node (mergeS l1 l2) (mergeS r1 r2)
  | t, _ => t

def isZeroS : STree Int → Bool
  | .empty => true
  | .leaf v => v == 0
  | .node l r => isZeroS l && isZeroS r

def eqS : STree Int → STree Int → Bool
  | .empty, t => isZeroS t
  | t, .empty => isZeroS t
  | .leaf a, .leaf b => a == b
  | .node l1 r1, .node l2 r2 => eqS l1 l2 && eqS r1 r2
  | _, _ => false

def addTermsS (t : STree Int) : List Mon4 → STree Int
  | [] => t
  | m :: ms => addTermsS (addAtS 12 t (mIdx m.i m.j m.k) m.c) ms

def pairMergeS : List (STree Int) → List (STree Int)
  | x :: y :: rest => mergeS x y :: pairMergeS rest
  | xs => xs

def sumTreesS : Nat → List (STree Int) → STree Int
  | _, [] => .empty
  | _, [x] => x
  | f + 1, xs => sumTreesS f (pairMergeS xs)
  | 0, x :: _ => x

def addUpperChunk4 (i j0 : Nat) (zi : Mon3) (t : STree Int) : List Mon3 → List Int → STree Int
  | [], _ => t
  | _, [] => t
  | zj :: zs, c :: cs =>
    let w := if j0 < i then 0 else if j0 == i then c else 2 * c
    let t' := if w == 0 then t else addAtS 12 t (mIdx (zi.i + zj.i) (zi.j + zj.j) (zi.k + zj.k)) w
    addUpperChunk4 i (j0 + 1) zi t' zs cs

def rowUpperChunks (i j0 : Nat) (zi : Mon3) : Nat → List Mon3 → List Int → List (STree Int)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, _, [] => []
  | f + 1, zs, cs =>
    addUpperChunk4 i j0 zi .empty (zs.take 4) (cs.take 4) :: rowUpperChunks i (j0 + 4) zi f (zs.drop 4) (cs.drop 4)

def rowUpperTree (i : Nat) (zi : Mon3) (zs : List Mon3) (cs : List Int) : STree Int :=
  sumTreesS 6 (rowUpperChunks i 0 zi 32 zs cs)

-- =========================================================================
-- Matrix diagonal dominance & symmetry helpers
-- =========================================================================

def dot3 (acc : Int) : List Int → List Int → List Int → Int
  | x :: xs, y :: ys, d :: ds => dot3 (acc + d * x * y) xs ys ds
  | _, _, _ => acc

def rowOKGo (W : Int) (bi : List Int) (dk : List Int) (i : Nat) :
    Nat → Int → Int → List Int → List (List Int) → Bool
  | j, diag, absSum, m :: ms, bj :: bjs =>
    let e := W * m - dot3 0 bi bj dk
    let diag' := if j == i then e else diag
    rowOKGo W bi dk i (j + 1) diag' (absSum + (Int.natAbs e : Int)) ms bjs
  | _, diag, absSum, _, _ => decide (2 * diag ≥ absSum)

def rowOK (W : Int) (mRow bi : List Int) (Bs : List (List Int)) (dk : List Int) (i : Nat) : Bool :=
  rowOKGo W bi dk i 0 0 0 mRow Bs

def sqMatOK (n : Nat) : List (List Int) → Bool
  | [] => true
  | r :: rs => decide (r.length = n) && sqMatOK n rs

def symMat : Nat → List (List Int) → Bool
  | 0, _ => true
  | _, [] => true
  | _ + 1, ([] :: _) => false
  | f + 1, ((_ :: xs) :: rs) =>
    xs == rs.map (fun r => r.headD 0) && symMat f (rs.map (fun r => r.drop 1))

def rowBatchOK (W : Int) (BsAll : List (List Int)) (dk : List Int) :
    Nat → List (List Int) → List (List Int) → Bool
  | _, [], [] => true
  | i, m :: ms, b :: bs => rowOK W m b BsAll dk i && rowBatchOK W BsAll dk (i + 1) ms bs
  | _, _, _ => false

-- =========================================================================
-- Soundness proofs
-- =========================================================================

section Soundness

private lemma ite_t {α : Type*} (a b : α) {P : Prop} [Decidable P] (h : P) :
    (if P then a else b) = a := by split_ifs; rfl

private lemma ite_f {α : Type*} (a b : α) {P : Prop} [Decidable P] (h : ¬ P) :
    (if P then a else b) = b := by split_ifs; rfl

def ValidS : Nat → STree Int → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | n + 1, .node l r => ValidS n l ∧ ValidS n r
  | _, _ => False

lemma valid_empty {n : Nat} : ValidS n .empty := by cases n <;> trivial

lemma valid_addAtS {n : Nat} {t : STree Int} (ht : ValidS n t) (idx : Nat) (c : Int) :
    ValidS n (addAtS n t idx c) := by
  induction n generalizing t idx with
  | zero =>
    cases t with
    | empty => trivial
    | leaf _ => trivial
    | node _ _ => exact ht
  | succ n ih =>
    cases t with
    | empty =>
      by_cases h : idx % 2 == 0
      · simp only [addAtS, h, ↓reduceIte]; exact ⟨ih valid_empty _, valid_empty⟩
      · simp only [addAtS, h, ↓reduceIte, Bool.false_eq_true]; exact ⟨valid_empty, ih valid_empty _⟩
    | leaf _ => exact ht
    | node l r =>
      by_cases h : idx % 2 == 0
      · simp only [addAtS, h, ↓reduceIte]; exact ⟨ih ht.1 _, ht.2⟩
      · simp only [addAtS, h, ↓reduceIte, Bool.false_eq_true]; exact ⟨ht.1, ih ht.2 _⟩

lemma valid_mergeS {n : Nat} {t1 t2 : STree Int} (h1 : ValidS n t1) (h2 : ValidS n t2) :
    ValidS n (mergeS t1 t2) := by
  induction n generalizing t1 t2 with
  | zero =>
    cases t1 <;> cases t2 <;> simp only [ValidS, mergeS] at h1 h2 ⊢
  | succ n ih =>
    cases t1 <;> cases t2 <;> simp only [ValidS, mergeS] at h1 h2 ⊢ <;>
      first | exact h1 | exact h2 | exact ⟨ih h1.1 h2.1, ih h1.2 h2.2⟩

lemma valid_addTermsS {t : STree Int} (ht : ValidS 12 t) (ms : List Mon4) :
    ValidS 12 (addTermsS t ms) := by
  induction ms generalizing t with
  | nil => exact ht
  | cons _ _ ih => exact ih (valid_addAtS ht _ _)

lemma valid_pairMergeS : ∀ {xs : List (STree Int)}, (∀ t ∈ xs, ValidS 12 t) →
    ∀ t ∈ pairMergeS xs, ValidS 12 t
  | [], _, t, ht => by simp [pairMergeS] at ht
  | [x], hxs, t, ht => by simp [pairMergeS] at ht; rw [ht]; exact hxs x (by simp)
  | x :: y :: rest, hxs, t, ht => by
    simp only [pairMergeS, List.mem_cons] at ht
    rcases ht with rfl | ht'
    · exact valid_mergeS (hxs x (by simp)) (hxs y (by simp))
    · exact valid_pairMergeS (fun z hz => hxs z (by simp [hz])) t ht'

lemma valid_sumTreesS (f : Nat) {xs : List (STree Int)} (hxs : ∀ t ∈ xs, ValidS 12 t) :
    ValidS 12 (sumTreesS f xs) := by
  induction f generalizing xs with
  | zero =>
    cases xs with
    | nil => exact valid_empty
    | cons x xs' =>
      cases xs' with
      | nil => simp only [sumTreesS]; exact hxs x (by simp)
      | cons _ _ => simp only [sumTreesS]; exact hxs x (by simp)
  | succ f ih =>
    cases xs with
    | nil => exact valid_empty
    | cons x xs' =>
      cases xs' with
      | nil => simp only [sumTreesS]; exact hxs x (by simp)
      | cons y rest => exact ih (valid_pairMergeS hxs)

noncomputable def evalS (f : Nat → ℝ) : Nat → Nat → Nat → STree Int → ℝ
  | _, _, _, .empty => 0
  | base, _, 0, .leaf v => (v : ℝ) * f base
  | base, step, n + 1, .node l r =>
    evalS f base (2 * step) n l + evalS f (base + step) (2 * step) n r
  | _, _, _, _ => 0

lemma evalS_addAtS (f : Nat → ℝ) {base step n idx : Nat} {t : STree Int}
    (ht : ValidS n t) (hidx : idx < 2 ^ n) (c : Int) :
    evalS f base step n (addAtS n t idx c) =
      evalS f base step n t + (c : ℝ) * f (base + step * idx) := by
  induction n generalizing base step idx t with
  | zero =>
    have hi : idx = 0 := by omega
    subst hi
    cases t with
    | empty => simp [addAtS, evalS]
    | leaf v => simp [addAtS, evalS]; ring
    | node _ _ => cases ht
  | succ n ih =>
    have hidx2 : idx / 2 < 2 ^ n := by rw [Nat.pow_succ] at hidx; omega
    by_cases he : idx % 2 = 0
    · have hbe : (idx % 2 == 0) = true := by simp [he]
      have hm : idx = 2 * (idx / 2) := by omega
      have harg : base + step * idx = base + (2 * step) * (idx / 2) := by
        calc base + step * idx = base + step * (2 * (idx / 2)) := by rw [← hm]
          _ = base + (2 * step) * (idx / 2) := by ring
      cases t with
      | empty =>
        simp only [addAtS, hbe, ↓reduceIte, evalS]
        rw [ih valid_empty hidx2]
        simp only [evalS, zero_add, add_zero, harg]
      | leaf _ => cases ht
      | node l r =>
        simp only [addAtS, hbe, ↓reduceIte, evalS]
        rw [ih ht.1 hidx2, harg]; ring
    · have hne : ¬ ((idx % 2 == 0) = true) := by simp [he]
      have hm : idx = 2 * (idx / 2) + 1 := by omega
      have harg : base + step * idx = (base + step) + (2 * step) * (idx / 2) := by
        calc base + step * idx = base + step * (2 * (idx / 2) + 1) := by rw [← hm]
          _ = (base + step) + (2 * step) * (idx / 2) := by ring
      cases t with
      | empty =>
        unfold addAtS
        rw [ite_f _ _ hne]
        simp only [evalS]
        rw [ih valid_empty hidx2]
        simp only [evalS, zero_add, harg]
      | leaf _ => cases ht
      | node l r =>
        unfold addAtS
        rw [ite_f _ _ hne]
        simp only [evalS]
        rw [ih ht.2 hidx2, harg]; ring

lemma evalS_mergeS (f : Nat → ℝ) {base step n : Nat} {t1 t2 : STree Int}
    (h1 : ValidS n t1) (h2 : ValidS n t2) :
    evalS f base step n (mergeS t1 t2) = evalS f base step n t1 + evalS f base step n t2 := by
  induction n generalizing base step t1 t2 with
  | zero =>
    cases t1 <;> cases t2 <;> simp only [ValidS, mergeS, evalS] at h1 h2 ⊢ <;>
      push_cast <;> ring
  | succ n ih =>
    cases t1 <;> cases t2 <;> simp only [ValidS, mergeS, evalS] at h1 h2 ⊢ <;>
      first | (rw [ih h1.1 h2.1, ih h1.2 h2.2]; ring) | rw [add_zero] | rw [zero_add]

lemma evalS_isZeroS (f : Nat → ℝ) {base step n : Nat} {t : STree Int}
    (ht : ValidS n t) (hz : isZeroS t = true) :
    evalS f base step n t = 0 := by
  induction n generalizing base step t with
  | zero =>
    cases t with
    | empty => rfl
    | leaf v => simp [isZeroS] at hz; simp [evalS, hz]
    | node _ _ => cases ht
  | succ n ih =>
    cases t with
    | empty => rfl
    | leaf _ => cases ht
    | node l r =>
      simp [isZeroS, Bool.and_eq_true] at hz
      simp [evalS, ih ht.1 hz.1, ih ht.2 hz.2]

lemma evalS_eqS (f : Nat → ℝ) {base step n : Nat} {t1 t2 : STree Int}
    (h1 : ValidS n t1) (h2 : ValidS n t2) (heq : eqS t1 t2 = true) :
    evalS f base step n t1 = evalS f base step n t2 := by
  induction n generalizing base step t1 t2 with
  | zero =>
    cases t1 with
    | empty =>
      cases t2 with
      | empty => rfl
      | leaf v => simp [eqS, isZeroS] at heq; simp [evalS, heq]
      | node _ _ => cases h2
    | leaf v1 =>
      cases t2 with
      | empty => simp [eqS, isZeroS] at heq; simp [evalS, heq]
      | leaf v2 => simp [eqS] at heq; simp [evalS, heq]
      | node _ _ => cases h2
    | node _ _ => cases h1
  | succ n ih =>
    cases t1 with
    | empty =>
      simp only [eqS] at heq
      rw [evalS, evalS_isZeroS f h2 heq]
    | leaf _ => cases h1
    | node l1 r1 =>
      cases t2 with
      | empty =>
        simp only [eqS] at heq
        rw [evalS_isZeroS f h1 heq, evalS]
      | leaf _ => cases h2
      | node l2 r2 =>
        simp only [eqS, Bool.and_eq_true] at heq
        simp only [evalS]
        exact congrArg₂ (· + ·) (ih h1.1 h2.1 heq.1) (ih h1.2 h2.2 heq.2)

noncomputable def monBasis (u v t : ℝ) (idx : Nat) : ℝ :=
  u ^ (idx / 169) * v ^ ((idx / 13) % 13) * t ^ (idx % 13)

noncomputable def polyEval (u v t : ℝ) (tr : STree Int) : ℝ :=
  evalS (monBasis u v t) 0 1 12 tr

lemma monBasis_mIdx (u v t : ℝ) {i j k : Nat} (_hi : i < 13) (hj : j < 13) (hk : k < 13) :
    monBasis u v t (mIdx i j k) = u ^ i * v ^ j * t ^ k := by
  simp only [monBasis, mIdx]
  have h1 : ((i * 13 + j) * 13 + k) / 169 = i := by omega
  have h2 : (((i * 13 + j) * 13 + k) / 13) % 13 = j := by omega
  have h3 : ((i * 13 + j) * 13 + k) % 13 = k := by omega
  rw [h1, h2, h3]

lemma mIdx_lt {i j k : Nat} (hi : i < 13) (hj : j < 13) (hk : k < 13) :
    mIdx i j k < 2 ^ 12 := by
  simp only [mIdx]; omega

lemma polyEval_empty (u v t : ℝ) : polyEval u v t .empty = 0 := by simp [polyEval, evalS]

lemma polyEval_addTermsS (u v t : ℝ) {tr : STree Int} (htr : ValidS 12 tr)
    {ms : List Mon4} (hms : ∀ m ∈ ms, m.i < 13 ∧ m.j < 13 ∧ m.k < 13) :
    polyEval u v t (addTermsS tr ms) =
      polyEval u v t tr + (ms.map fun m => (m.c : ℝ) * u ^ m.i * v ^ m.j * t ^ m.k).sum := by
  induction ms generalizing tr with
  | nil => simp [addTermsS]
  | cons m ms ih =>
    have hm := hms m (by simp)
    have hms' : ∀ m' ∈ ms, m'.i < 13 ∧ m'.j < 13 ∧ m'.k < 13 := fun m' h' => hms m' (by simp [h'])
    simp only [addTermsS, List.map_cons, List.sum_cons]
    rw [ih (valid_addAtS htr _ _) hms']
    unfold polyEval
    rw [evalS_addAtS _ htr (mIdx_lt hm.1 hm.2.1 hm.2.2) m.c]
    simp only [zero_add, one_mul, monBasis_mIdx u v t hm.1 hm.2.1 hm.2.2]
    ring

lemma polyEval_mergeS (u v t : ℝ) {t1 t2 : STree Int} (h1 : ValidS 12 t1) (h2 : ValidS 12 t2) :
    polyEval u v t (mergeS t1 t2) = polyEval u v t t1 + polyEval u v t t2 :=
  evalS_mergeS _ h1 h2

lemma polyEval_pairMergeS (u v t : ℝ) {xs : List (STree Int)} (hxs : ∀ tr ∈ xs, ValidS 12 tr) :
    ((pairMergeS xs).map (polyEval u v t)).sum = (xs.map (polyEval u v t)).sum := by
  match xs with
  | [] => simp [pairMergeS]
  | [x] => simp [pairMergeS]
  | x :: y :: rest =>
    simp only [pairMergeS, List.map_cons, List.sum_cons]
    rw [polyEval_mergeS u v t (hxs x (by simp)) (hxs y (by simp))]
    rw [polyEval_pairMergeS u v t (fun z hz => hxs z (by simp [hz]))]
    ring

lemma pairMergeS_len : ∀ l : List (STree Int), (pairMergeS l).length * 2 ≤ l.length + 1
  | [] => by simp [pairMergeS]
  | [_] => by simp [pairMergeS]
  | _ :: _ :: r => by simp [pairMergeS]; have := pairMergeS_len r; omega

lemma polyEval_sumTreesS (u v t : ℝ) (f : Nat) {xs : List (STree Int)}
    (hxs : ∀ tr ∈ xs, ValidS 12 tr) (hlen : xs.length ≤ 2 ^ f) :
    polyEval u v t (sumTreesS f xs) = (xs.map (polyEval u v t)).sum := by
  induction f generalizing xs with
  | zero =>
    have h1 : xs.length ≤ 1 := by simpa using hlen
    cases xs with
    | nil => simp [sumTreesS, polyEval_empty]
    | cons x xs' =>
      cases xs' with
      | nil => simp [sumTreesS]
      | cons _ _ => simp at h1
  | succ f ih =>
    cases xs with
    | nil => simp [sumTreesS, polyEval_empty]
    | cons x xs' =>
      cases xs' with
      | nil => simp [sumTreesS]
      | cons y rest =>
        have hlen' : (pairMergeS (x :: y :: rest)).length ≤ 2 ^ f := by
          have := pairMergeS_len (x :: y :: rest)
          rw [pow_succ] at hlen; omega
        simp only [sumTreesS]
        rw [ih (valid_pairMergeS hxs) hlen', polyEval_pairMergeS u v t hxs]

lemma polyEval_eqS (u v t : ℝ) {t1 t2 : STree Int} (h1 : ValidS 12 t1) (h2 : ValidS 12 t2)
    (heq : eqS t1 t2 = true) :
    polyEval u v t t1 = polyEval u v t t2 :=
  evalS_eqS _ h1 h2 heq

noncomputable def monVal (u v t : ℝ) (m : Mon3) : ℝ := u ^ m.i * v ^ m.j * t ^ m.k

lemma valid_addUpperChunk4 (i j0 : Nat) (zi : Mon3) {tr : STree Int} (ht : ValidS 12 tr)
    (zs : List Mon3) (cs : List Int) :
    ValidS 12 (addUpperChunk4 i j0 zi tr zs cs) := by
  induction zs generalizing j0 tr cs with
  | nil => simpa [addUpperChunk4] using ht
  | cons zj zs ih =>
    cases cs with
    | nil => simpa [addUpperChunk4] using ht
    | cons c cs =>
      dsimp only [addUpperChunk4]
      by_cases hw : ((if j0 < i then 0 else if j0 == i then c else 2 * c) == 0) = true
      · simp only [hw, ↓reduceIte]; exact ih (j0 + 1) ht cs
      · have hwf : ((if j0 < i then 0 else if j0 == i then c else 2 * c) == 0) = false := Bool.eq_false_iff.mpr hw
        simp only [hwf, Bool.false_eq_true, ↓reduceIte]; exact ih (j0 + 1) (valid_addAtS ht _ _) cs

lemma valid_rowUpperChunks (i j0 : Nat) (zi : Mon3) (f : Nat) (zs : List Mon3) (cs : List Int) :
    ∀ tr ∈ rowUpperChunks i j0 zi f zs cs, ValidS 12 tr := by
  induction f generalizing j0 zs cs with
  | zero => intro tr h; simp [rowUpperChunks] at h
  | succ f ih =>
    cases zs with
    | nil => intro tr h; simp [rowUpperChunks] at h
    | cons zj zs' =>
      cases cs with
      | nil => intro tr h; simp [rowUpperChunks] at h
      | cons c cs' =>
        intro tr h
        simp only [rowUpperChunks, List.mem_cons] at h
        rcases h with rfl | h'
        · exact valid_addUpperChunk4 i j0 zi valid_empty _ _
        · exact ih (j0 + 4) (List.drop 4 (zj :: zs')) (List.drop 4 (c :: cs')) tr h'

lemma valid_rowUpperTree (i : Nat) (zi : Mon3) (zs : List Mon3) (cs : List Int) :
    ValidS 12 (rowUpperTree i zi zs cs) :=
  valid_sumTreesS 6 (valid_rowUpperChunks i 0 zi 32 zs cs)

lemma polyEval_addUpperChunk4 (u v t : ℝ) (i j0 : Nat) (zi : Mon3) {tr : STree Int} (ht : ValidS 12 tr)
    (hzi : zi.i < 7 ∧ zi.j < 7 ∧ zi.k < 7)
    (zs : List Mon3) (hzs : ∀ z ∈ zs, z.i < 7 ∧ z.j < 7 ∧ z.k < 7)
    (cs : List Int) (hlen : zs.length = cs.length) :
    polyEval u v t (addUpperChunk4 i j0 zi tr zs cs) =
      polyEval u v t tr + ∑ k ∈ Finset.range zs.length,
        (if j0 + k < i then (0 : ℝ) else if j0 + k = i then (cs.getD k 0 : ℝ) else 2 * (cs.getD k 0 : ℝ)) *
          monVal u v t zi * monVal u v t (zs.getD k ⟨0, 0, 0⟩) := by
  induction zs generalizing j0 tr cs with
  | nil => simp [addUpperChunk4]
  | cons zj zs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have hlen' : zs.length = cs.length := by simpa using hlen
      have hzj := hzs zj (by simp)
      have hzs' : ∀ z ∈ zs, z.i < 7 ∧ z.j < 7 ∧ z.k < 7 := fun z hz => hzs z (by simp [hz])
      simp only [addUpperChunk4, List.length_cons, Finset.sum_range_succ']
      set wZ : ℤ := if j0 < i then 0 else if j0 == i then c else 2 * c
      have hwR : (wZ : ℝ) = if j0 < i then (0 : ℝ) else if j0 = i then (c : ℝ) else 2 * (c : ℝ) := by
        simp only [wZ]; split_ifs <;> simp_all
      have hstep : polyEval u v t (if wZ == 0 then tr else addAtS 12 tr (mIdx (zi.i + zj.i) (zi.j + zj.j) (zi.k + zj.k)) wZ) =
          polyEval u v t tr + (wZ : ℝ) * monVal u v t zi * monVal u v t zj := by
        by_cases hw0 : wZ = 0
        · have hbe : (wZ == 0) = true := by simp [hw0]
          rw [ite_t _ _ hbe]
          simp [hw0]
        · have hne : ¬ ((wZ == 0) = true) := by simp [hw0]
          rw [ite_f _ _ hne]
          unfold polyEval
          rw [evalS_addAtS _ ht (mIdx_lt (by omega) (by omega) (by omega)) wZ]
          simp only [zero_add, one_mul, monBasis_mIdx u v t (by omega : zi.i + zj.i < 13) (by omega : zi.j + zj.j < 13) (by omega : zi.k + zj.k < 13), monVal, pow_add]
          ring
      have htr' : ValidS 12 (if wZ == 0 then tr else addAtS 12 tr (mIdx (zi.i + zj.i) (zi.j + zj.j) (zi.k + zj.k)) wZ) := by
        split_ifs
        · exact ht
        · exact valid_addAtS ht _ _
      rw [ih (j0 + 1) htr' hzs' cs hlen', hstep, hwR]
      have hs_eq : ∑ k ∈ Finset.range zs.length,
          (if j0 + 1 + k < i then (0 : ℝ) else if j0 + 1 + k = i then (cs.getD k 0 : ℝ) else 2 * (cs.getD k 0 : ℝ)) *
            monVal u v t zi * monVal u v t (zs.getD k ⟨0, 0, 0⟩) =
          ∑ k ∈ Finset.range zs.length,
          (if j0 + (k + 1) < i then (0 : ℝ) else if j0 + (k + 1) = i then ((c :: cs).getD (k + 1) 0 : ℝ) else 2 * ((c :: cs).getD (k + 1) 0 : ℝ)) *
            monVal u v t zi * monVal u v t ((zj :: zs).getD (k + 1) ⟨0, 0, 0⟩) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have ha1 : j0 + 1 + k = j0 + (k + 1) := by omega
        rw [ha1]; rfl
      rw [hs_eq]
      simp only [Nat.add_zero, List.getD_cons_zero]
      ring

lemma polyEval_rowUpperChunks (u v t : ℝ) (i j0 : Nat) (zi : Mon3) (f : Nat)
    (hzi : zi.i < 7 ∧ zi.j < 7 ∧ zi.k < 7)
    (zs : List Mon3) (hzs : ∀ z ∈ zs, z.i < 7 ∧ z.j < 7 ∧ z.k < 7)
    (cs : List Int) (hlen : zs.length = cs.length) (hf : zs.length ≤ 4 * f) :
    ((rowUpperChunks i j0 zi f zs cs).map (polyEval u v t)).sum =
      ∑ k ∈ Finset.range zs.length,
        (if j0 + k < i then (0 : ℝ) else if j0 + k = i then (cs.getD k 0 : ℝ) else 2 * (cs.getD k 0 : ℝ)) *
          monVal u v t zi * monVal u v t (zs.getD k ⟨0, 0, 0⟩) := by
  induction f generalizing j0 zs cs with
  | zero =>
    have : zs.length = 0 := by omega
    rw [List.length_eq_zero_iff] at this; subst this
    simp [rowUpperChunks]
  | succ f ih =>
    cases zs with
    | nil => simp [rowUpperChunks]
    | cons zj zs' =>
      cases cs with
      | nil => simp at hlen
      | cons c cs' =>
        set zs0 := zj :: zs'
        set cs0 := c :: cs'
        have hzst : (zs0.take 4).length = (cs0.take 4).length := by rw [List.length_take, List.length_take, hlen]
        have hzsd : (zs0.drop 4).length = (cs0.drop 4).length := by rw [List.length_drop, List.length_drop, hlen]
        have hzd4 : (zs0.drop 4).length ≤ 4 * f := by rw [List.length_drop]; simp only [zs0] at hf ⊢; omega
        simp only [zs0, cs0, rowUpperChunks, List.map_cons, List.sum_cons]
        rw [polyEval_addUpperChunk4 u v t i j0 zi valid_empty hzi (zs0.take 4) (fun z hz => hzs z (List.mem_of_mem_take hz)) (cs0.take 4) hzst]
        rw [polyEval_empty, zero_add]
        rw [ih (j0 + 4) (zs0.drop 4) (fun z hz => hzs z (List.mem_of_mem_drop hz)) (cs0.drop 4) hzsd hzd4]
        have hlen_split : zs0.length = (zs0.take 4).length + (zs0.drop 4).length := by rw [List.length_take, List.length_drop]; omega
        rw [hlen_split, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hkt : k < 4 := by rw [List.length_take] at hk; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkt, zs0, cs0]
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [List.length_drop] at hk
          simp only [zs0, List.length_cons] at hk
          have htlen : (zs0.take 4).length = 4 := by
            rw [List.length_take]; simp only [zs0, List.length_cons]; omega
          rw [htlen, show j0 + 4 + k = j0 + (4 + k) from by omega]
          simp only [zs0, cs0, List.getD_eq_getElem?_getD, List.getElem?_drop]

lemma rowUpperChunks_len (i j0 : Nat) (zi : Mon3) (f : Nat) (zs : List Mon3) (cs : List Int) :
    (rowUpperChunks i j0 zi f zs cs).length ≤ f := by
  induction f generalizing j0 zs cs with
  | zero => simp [rowUpperChunks]
  | succ f ih =>
    cases zs with
    | nil => simp [rowUpperChunks]
    | cons _ _ =>
      cases cs with
      | nil => simp [rowUpperChunks]
      | cons _ _ => simp only [rowUpperChunks, List.length_cons]; exact Nat.succ_le_succ (ih (j0 + 4) _ _)

lemma polyEval_rowUpperTree (u v t : ℝ) (i : Nat) (zi : Mon3)
    (hzi : zi.i < 7 ∧ zi.j < 7 ∧ zi.k < 7)
    (zs : List Mon3) (hzs : ∀ z ∈ zs, z.i < 7 ∧ z.j < 7 ∧ z.k < 7)
    (cs : List Int) (hlen : zs.length = cs.length) (h128 : zs.length ≤ 128) :
    polyEval u v t (rowUpperTree i zi zs cs) =
      ∑ k ∈ Finset.range zs.length,
        (if k < i then (0 : ℝ) else if k = i then (cs.getD k 0 : ℝ) else 2 * (cs.getD k 0 : ℝ)) *
          monVal u v t zi * monVal u v t (zs.getD k ⟨0, 0, 0⟩) := by
  unfold rowUpperTree
  have hcl : (rowUpperChunks i 0 zi 32 zs cs).length ≤ 2 ^ 6 := by
    have := rowUpperChunks_len i 0 zi 32 zs cs; omega
  rw [polyEval_sumTreesS u v t 6 (valid_rowUpperChunks i 0 zi 32 zs cs) hcl]
  simpa using polyEval_rowUpperChunks u v t i 0 zi 32 hzi zs hzs cs hlen (by omega)

lemma upper_sum_eq_full {n : ℕ} (M : Fin n → Fin n → ℝ) (hsym : ∀ i j, M i j = M j i)
    (w : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n,
        (if (j : ℕ) < i then (0 : ℝ) else if (j : ℕ) = i then M i j else 2 * M i j) * w i * w j =
      ∑ i : Fin n, ∑ j : Fin n, M i j * w i * w j := by
  set U : Fin n → Fin n → ℝ := fun i j =>
    (if (j : ℕ) < i then (0 : ℝ) else if (j : ℕ) = i then M i j else 2 * M i j) * w i * w j
  have hpair : ∀ i j : Fin n, U i j + U j i = 2 * (M i j * w i * w j) := by
    intro i j
    simp only [U]
    rcases lt_trichotomy (i : ℕ) j with hij | heq | hji
    · have h1 : ¬ ((j : ℕ) < i) := by omega
      have h2 : (j : ℕ) ≠ i := by omega
      have h3 : (i : ℕ) < j := hij
      rw [ite_f _ _ h1, ite_f _ _ h2, ite_t _ _ h3]; ring
    · have hi : j = i := Fin.ext heq.symm
      subst hi
      have h1 : ¬ ((j : ℕ) < j) := by omega
      rw [ite_f _ _ h1, ite_t _ _ rfl]; ring
    · have h1 : (j : ℕ) < i := hji
      have h2 : ¬ ((i : ℕ) < j) := by omega
      have h3 : (i : ℕ) ≠ j := by omega
      rw [ite_t _ _ h1, ite_f _ _ h2, ite_f _ _ h3, hsym i j]; ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n, U i j) + (∑ i : Fin n, ∑ j : Fin n, U j i) =
      2 * ∑ i : Fin n, ∑ j : Fin n, M i j * w i * w j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => hpair i j
  have hswap : (∑ i : Fin n, ∑ j : Fin n, U j i) = ∑ i : Fin n, ∑ j : Fin n, U i j := Finset.sum_comm
  linarith

-- Soundness of sqMatOK & symMat & rowBatchOK & dot3 & rowOKGo
lemma sqMatOK_sound {n : Nat} : ∀ (Ms : List (List Int)),
    sqMatOK n Ms = true → ∀ r ∈ Ms, r.length = n
  | [], _, _, h => by simp at h
  | r :: rs, hok, r', hr => by
    simp [sqMatOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hok.1
    · exact sqMatOK_sound rs hok.2 r' hr'

private lemma map_headD_getD (rs : List (List Int)) (k : Nat) (hk : k < rs.length) :
    (rs.map (fun r => r.headD 0)).getD k 0 = (rs.getD k []).getD 0 0 := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => cases a <;> rfl
    | succ k => exact ih k (by simpa using Nat.lt_of_succ_lt_succ hk)

private lemma map_drop1_getD (rs : List (List Int)) (i j : Nat) (hi : i < rs.length) :
    ((rs.map (fun r => r.drop 1)).getD i []).getD j 0 = (rs.getD i []).getD (j + 1) 0 := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => cases a <;> rfl
    | succ i => exact ih i (by simpa using Nat.lt_of_succ_lt_succ hi)

lemma symMat_sound : ∀ (f : Nat) (Ms : List (List Int)),
    Ms.length ≤ f → sqMatOK Ms.length Ms = true → symMat f Ms = true →
    ∀ i j, i < Ms.length → j < Ms.length → (Ms.getD i []).getD j 0 = (Ms.getD j []).getD i 0
  | 0, Ms, hle, _, _ => by
    have : Ms.length = 0 := by omega
    intro i _ hi; omega
  | f + 1, [], _, _, _ => by intro i _ hi; simp at hi
  | f + 1, [] :: rs, _, hsq, _ => by
    have h0 : ([] : List Int).length = ([] :: rs).length := sqMatOK_sound _ hsq [] (by simp)
    simp at h0
  | f + 1, (x :: xs) :: rs, hle, hsq, hsym => by
    simp only [symMat, Bool.and_eq_true, beq_iff_eq] at hsym
    have hsq_tail : ∀ r ∈ rs.map (fun r => r.drop 1), r.length = rs.length := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
      have hlen_r0 := sqMatOK_sound _ hsq r0 (by simp [hr0])
      simp only [List.length_cons] at hlen_r0
      simp only [List.length_drop, hlen_r0]; omega
    have hsq_tl : sqMatOK rs.length (rs.map (fun r => r.drop 1)) = true := by
      clear hsym hle
      have hsq_aux : ∀ l : List (List Int), (∀ r ∈ l, r.length = rs.length) → sqMatOK rs.length l = true := by
        intro l hl
        induction l with
        | nil => simp [sqMatOK]
        | cons a as iha =>
          simp only [sqMatOK, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hl a (by simp), iha (fun z hz => hl z (by simp [hz]))⟩
      exact hsq_aux _ hsq_tail
    have htl_len : (rs.map (fun r => r.drop 1)).length = rs.length := List.length_map _
    have hrec := symMat_sound f (rs.map (fun r => r.drop 1)) (by simp at hle ⊢; omega) (htl_len ▸ hsq_tl) hsym.2
    have hrow0 : ∀ k, k < rs.length → xs.getD k 0 = (rs.getD k []).getD 0 0 := by
      intro k hk
      have := congrArg (fun l : List Int => l.getD k 0) hsym.1
      rw [this, map_headD_getD rs k hk]
    intro i j hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ k => exact hrow0 k (by simpa using hj)
    | succ i' =>
      cases j with
      | zero => exact (hrow0 i' (by simpa using hi)).symm
      | succ j' =>
        have hi' : i' < rs.length := by simpa using hi
        have hj' : j' < rs.length := by simpa using hj
        have h := hrec i' j' (by rw [htl_len]; exact hi') (by rw [htl_len]; exact hj')
        rw [map_drop1_getD rs i' j' hi', map_drop1_getD rs j' i' hj'] at h
        exact h

lemma dot3_eq (acc : Int) (xs ys ds : List Int) :
    (dot3 acc xs ys ds : ℝ) = (acc : ℝ) + ∑ k ∈ Finset.range ds.length,
      (ds.getD k 0 : ℝ) * (xs.getD k 0 : ℝ) * (ys.getD k 0 : ℝ) := by
  induction ds generalizing acc xs ys with
  | nil => simp [dot3]
  | cons d ds ih =>
    cases xs with
    | nil =>
      simp only [dot3, List.length_cons]
      have hz : ∑ k ∈ Finset.range (ds.length + 1),
          ((d :: ds).getD k 0 : ℝ) * (([] : List Int).getD k 0 : ℝ) * (ys.getD k 0 : ℝ) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp
      linarith
    | cons x xs' =>
      cases ys with
      | nil =>
        simp only [dot3, List.length_cons]
        have hz : ∑ k ∈ Finset.range (ds.length + 1),
            ((d :: ds).getD k 0 : ℝ) * ((x :: xs').getD k 0 : ℝ) * (([] : List Int).getD k 0 : ℝ) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp
        linarith
      | cons y ys' =>
        simp only [dot3, List.length_cons, Finset.sum_range_succ']
        rw [ih]
        push_cast
        have hget : ∑ k ∈ Finset.range ds.length,
            ((d :: ds).getD (k + 1) 0 : ℝ) * ((x :: xs').getD (k + 1) 0 : ℝ) * ((y :: ys').getD (k + 1) 0 : ℝ) =
            ∑ k ∈ Finset.range ds.length,
            (ds.getD k 0 : ℝ) * (xs'.getD k 0 : ℝ) * (ys'.getD k 0 : ℝ) := by rfl
        rw [hget]; simp only [List.getD_cons_zero]; ring

private lemma cast_natAbs_eq (e : ℤ) : ((Int.natAbs e : ℤ) : ℝ) = |(e : ℝ)| := by
  by_cases h0 : 0 ≤ e
  · have heR : (0 : ℝ) ≤ e := by exact_mod_cast h0
    rw [Int.ofNat_natAbs_of_nonneg h0, abs_of_nonneg heR]
  · have h1 : e ≤ 0 := by omega
    have heR : (e : ℝ) ≤ 0 := by exact_mod_cast h1
    rw [Int.ofNat_natAbs_of_nonpos h1, abs_of_nonpos heR]
    simp

lemma rowOKGo_sound (W : Int) (bi dk : List Int) (i : Nat) :
    ∀ (j : Nat) (diag absSum : Int) (ms : List Int) (bjs : List (List Int)),
    ms.length = bjs.length →
    rowOKGo W bi dk i j diag absSum ms bjs = true →
    (∑ k ∈ Finset.range ms.length,
      |(W : ℝ) * (ms.getD k 0 : ℝ) - (dot3 0 bi (bjs.getD k []) dk : ℝ)|) ≤
    2 * (if j ≤ i ∧ i < j + ms.length then
      ((W : ℝ) * (ms.getD (i - j) 0 : ℝ) - (dot3 0 bi (bjs.getD (i - j) []) dk : ℝ))
      else (diag : ℝ)) - (absSum : ℝ) := by
  intro j diag absSum ms bjs hlen hok
  induction ms generalizing j diag absSum bjs with
  | nil =>
    cases bjs with
    | nil =>
      simp only [rowOKGo, decide_eq_true_eq] at hok
      have hokR : ((absSum : ℤ) : ℝ) ≤ ((2 * diag : ℤ) : ℝ) := by exact_mod_cast hok
      push_cast at hokR
      have hfalse : ¬ (j ≤ i ∧ i < j + ([] : List Int).length) := by simp
      rw [ite_f _ _ hfalse]; simp; linarith
    | cons _ _ => simp at hlen
  | cons m ms' ih =>
    cases bjs with
    | nil => simp at hlen
    | cons bj bjs' =>
      have hlen' : ms'.length = bjs'.length := by simpa using hlen
      simp only [rowOKGo] at hok
      set e : ℤ := W * m - dot3 0 bi bj dk
      set diag' : ℤ := if j == i then e else diag
      have hrec := ih (j + 1) diag' (absSum + (Int.natAbs e : ℤ)) bjs' hlen' hok
      have he_eq : (e : ℝ) = (W : ℝ) * (m : ℝ) - (dot3 0 bi bj dk : ℝ) := by simp only [e]; push_cast; ring
      have he_abs : (Int.natAbs e : ℝ) = |(e : ℝ)| := by rw [← Int.cast_natCast, cast_natAbs_eq e]
      have hs_eq : ∑ k ∈ Finset.range (m :: ms').length,
          |(W : ℝ) * ((m :: ms').getD k 0 : ℝ) - (dot3 0 bi ((bj :: bjs').getD k []) dk : ℝ)| =
          |(e : ℝ)| + ∑ k ∈ Finset.range ms'.length,
          |(W : ℝ) * (ms'.getD k 0 : ℝ) - (dot3 0 bi (bjs'.getD k []) dk : ℝ)| := by
        rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_zero, ← he_eq, add_comm]
        congr 1
      rw [hs_eq]
      by_cases hij : j = i
      · subst hij
        have hd_eq : diag' = e := by simp only [diag', beq_self_eq_true, ↓reduceIte]
        have hnot : ¬ (j + 1 ≤ j ∧ j < j + 1 + ms'.length) := by omega
        have hyes : j ≤ j ∧ j < j + (m :: ms').length := by simp
        rw [hd_eq] at hrec
        rw [ite_f _ _ hnot] at hrec
        rw [ite_t _ _ hyes, show j - j = 0 from Nat.sub_self j, List.getD_cons_zero, List.getD_cons_zero]
        push_cast at hrec
        rw [he_eq] at hrec
        rw [he_eq]
        linarith only [hrec]
      · have hne : (j == i) = false := by simp [hij]
        have hd_eq : diag' = diag := by simp only [diag', hne, Bool.false_eq_true, ↓reduceIte]
        rw [hd_eq] at hrec
        push_cast at hrec
        by_cases hrange : j ≤ i ∧ i < j + (m :: ms').length
        · have hrange' : j + 1 ≤ i ∧ i < j + 1 + ms'.length := by simp at hrange; omega
          rw [ite_t _ _ hrange'] at hrec
          rw [ite_t _ _ hrange]
          have him : i - j = (i - (j + 1)) + 1 := by omega
          rw [him, show (m :: ms').getD ((i - (j + 1)) + 1) 0 = ms'.getD (i - (j + 1)) 0 from rfl,
            show (bj :: bjs').getD ((i - (j + 1)) + 1) [] = bjs'.getD (i - (j + 1)) [] from rfl]
          linarith only [hrec]
        · have hrange' : ¬ (j + 1 ≤ i ∧ i < j + 1 + ms'.length) := by simp at hrange; omega
          rw [ite_f _ _ hrange'] at hrec
          rw [ite_f _ _ hrange]
          linarith only [hrec]

lemma rowBatchOK_sound (W : Int) (BsAll : List (List Int)) (dk : List Int) :
    ∀ i0 ms bs, rowBatchOK W BsAll dk i0 ms bs = true →
    ∀ k, k < ms.length → rowOK W (ms.getD k []) (bs.getD k []) BsAll dk (i0 + k) = true
  | _, [], [], _, k, hk => by simp at hk
  | i0, m :: ms, b :: bs, hok, k, hk => by
    simp [rowBatchOK, Bool.and_eq_true] at hok
    cases k with
    | zero => simpa using hok.1
    | succ k =>
      have := rowBatchOK_sound W BsAll dk (i0 + 1) ms bs hok.2 k (by simpa using Nat.lt_of_succ_lt_succ hk)
      rwa [show i0 + 1 + k = i0 + (k + 1) from by omega] at this
  | _, [], _ :: _, hok, _, _ => by simp [rowBatchOK] at hok
  | _, _ :: _, [], hok, _, _ => by simp [rowBatchOK] at hok

lemma diagDom_psd_parts {n : ℕ} {den W : ℤ} {Ms Bs : List (List Int)} {dk : List Int}
    (hden : 0 < den) (hW : 0 < W) (hdk : dk.all (· ≥ 0) = true)
    (hMlen : Ms.length = n) (hBlen : Bs.length = n)
    (hsq : sqMatOK n Ms = true) (hsym : symMat n Ms = true)
    (hrows : ∀ i : Fin n, rowOK W (Ms.getD i.val []) (Bs.getD i.val []) Bs dk i.val = true)
    (w : Fin n → ℝ) :
    0 ≤ ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℝ) / den) * w a * w b := by
  have hW_R : (0 : ℝ) < W := by exact_mod_cast hW
  have hden_R : (0 : ℝ) < den := by exact_mod_cast hden
  set Δ : Fin n → Fin n → ℝ := fun a b =>
    (W : ℝ) * ((Ms.getD a.val []).getD b.val 0 : ℝ) -
      (dot3 0 (Bs.getD a.val []) (Bs.getD b.val []) dk : ℝ)
  have hsymM := symMat_sound n Ms (by omega) (hMlen ▸ hsq) hsym
  have hsym_Δ : ∀ a b : Fin n, Δ a b = Δ b a := by
    intro a b
    have hM_R : ((Ms.getD a.val []).getD b.val 0 : ℝ) = ((Ms.getD b.val []).getD a.val 0 : ℝ) := by
      exact_mod_cast hsymM a.val b.val (hMlen ▸ a.isLt) (hMlen ▸ b.isLt)
    have hd1 := dot3_eq 0 (Bs.getD a.val []) (Bs.getD b.val []) dk
    have hd2 := dot3_eq 0 (Bs.getD b.val []) (Bs.getD a.val []) dk
    have hdsym : (dot3 0 (Bs.getD a.val []) (Bs.getD b.val []) dk : ℝ) =
        (dot3 0 (Bs.getD b.val []) (Bs.getD a.val []) dk : ℝ) := by
      rw [hd1, hd2]; congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    simp only [Δ, hM_R, hdsym]
  have hrow_dom : ∀ a : Fin n, (∑ b : Fin n, |Δ a b|) ≤ 2 * Δ a a := by
    intro a
    have hm_len : (Ms.getD a.val []).length = n := by
      have ha_mem : Ms.getD a.val [] ∈ Ms := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hMlen ▸ a.isLt)]
        exact List.getElem_mem _
      exact sqMatOK_sound Ms hsq _ ha_mem
    have hgo := rowOKGo_sound W (Bs.getD a.val []) dk a.val 0 0 0 (Ms.getD a.val []) Bs
      (by rw [hm_len, hBlen]) (hrows a)
    have ha_in : 0 ≤ a.val ∧ a.val < 0 + (Ms.getD a.val []).length := by
      rw [hm_len, Nat.zero_add]; exact ⟨Nat.zero_le _, a.isLt⟩
    rw [ite_t _ _ ha_in] at hgo
    simp only [Nat.sub_zero, Int.cast_zero, sub_zero] at hgo
    rw [hm_len, ← Fin.sum_univ_eq_sum_range] at hgo
    simpa [Δ] using hgo
  have h_Δ_nonneg : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, Δ a b * w a * w b := by
    have hdom_off : ∀ a : Fin n, (∑ b : Fin n, if a = b then (0 : ℝ) else |Δ a b|) ≤ Δ a a := by
      intro a
      have hsplit : ∑ b : Fin n, |Δ a b| =
          |Δ a a| + ∑ b : Fin n, if a = b then (0 : ℝ) else |Δ a b| := by
        have : ∀ b : Fin n, |Δ a b| =
            (if a = b then |Δ a b| else 0) + (if a = b then 0 else |Δ a b|) := fun b => by
          split_ifs <;> ring
        rw [show (∑ b : Fin n, |Δ a b|) =
            ∑ b : Fin n, ((if a = b then |Δ a b| else 0) + (if a = b then 0 else |Δ a b|)) from
          Finset.sum_congr rfl (fun b _ => this b), Finset.sum_add_distrib]
        congr 1; simp [Finset.sum_ite_eq]
      linarith [hrow_dom a, hsplit, le_abs_self (Δ a a)]
    have h_sym_off : ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else |Δ a b| * (w a ^ 2 + w b ^ 2)) =
        2 * ∑ a : Fin n, (∑ b : Fin n, if a = b then (0 : ℝ) else |Δ a b|) * w a ^ 2 := by
      have h1 : ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else |Δ a b| * w a ^ 2) =
          ∑ a : Fin n, (∑ b : Fin n, if a = b then (0 : ℝ) else |Δ a b|) * w a ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      have h2 : ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else |Δ a b| * w b ^ 2) =
          ∑ a : Fin n, (∑ b : Fin n, if a = b then (0 : ℝ) else |Δ a b|) * w a ^ 2 := by
        rw [Finset.sum_comm, ← h1]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        by_cases hab : a = b
        · simp [hab]
        · have hba : b ≠ a := Ne.symm hab
          simp [hab, hba, hsym_Δ a b]
      have hsplit2 : ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else |Δ a b| * (w a ^ 2 + w b ^ 2)) =
          (∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else |Δ a b| * w a ^ 2)) +
          (∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else |Δ a b| * w b ^ 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [hsplit2, h1, h2, two_mul]
    have hdiag_le : ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else |Δ a b| * (w a ^ 2 + w b ^ 2)) ≤
        2 * ∑ a : Fin n, Δ a a * w a ^ 2 := by
      rw [h_sym_off]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_right (hdom_off a) (sq_nonneg _)
    have h2_eq : 2 * ∑ a : Fin n, ∑ b : Fin n, Δ a b * w a * w b =
        2 * ∑ a : Fin n, Δ a a * w a ^ 2 +
          ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else 2 * Δ a b * w a * w b) := by
      rw [Finset.mul_sum, Finset.mul_sum (a := (2 : ℝ)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsplit : ∑ b : Fin n, (if a = b then 2 * (Δ a a * w a ^ 2) else 0) = 2 * (Δ a a * w a ^ 2) := by
        simp [Finset.sum_ite_eq]
      rw [Finset.mul_sum, ← hsplit, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by
        by_cases hab : a = b
        · subst hab; simp; ring
        · simp [hab]; ring
    have h_abs_bnd : ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else -(|Δ a b| * (w a ^ 2 + w b ^ 2))) ≤
        ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else 2 * Δ a b * w a * w b) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ↓reduceIte]
        have hwa2 : -|2 * w a * w b| ≤ 2 * w a * w b := neg_abs_le _
        have hsq1 : -(w a ^ 2 + w b ^ 2) ≤ 2 * w a * w b := by linarith [sq_nonneg (w a + w b)]
        have hsq2 : 2 * w a * w b ≤ w a ^ 2 + w b ^ 2 := by linarith [sq_nonneg (w a - w b)]
        have habs_w : |2 * w a * w b| ≤ w a ^ 2 + w b ^ 2 := abs_le.mpr ⟨hsq1, hsq2⟩
        have h1 : |Δ a b * (2 * w a * w b)| ≤ |Δ a b| * (w a ^ 2 + w b ^ 2) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs_w (abs_nonneg _)
        have h2 : -(|Δ a b| * (w a ^ 2 + w b ^ 2)) ≤ Δ a b * (2 * w a * w b) :=
          le_trans (neg_le_neg h1) (neg_abs_le _)
        linarith
    have h_neg_sum : ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else -(|Δ a b| * (w a ^ 2 + w b ^ 2))) =
        - ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else |Δ a b| * (w a ^ 2 + w b ^ 2)) := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [h_neg_sum] at h_abs_bnd
    linarith
  have h_sos_nonneg : 0 ≤ ∑ k ∈ Finset.range dk.length,
      (dk.getD k 0 : ℝ) * (∑ a : Fin n, (Bs.getD a.val [] |>.getD k 0 : ℝ) * w a) ^ 2 := by
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _)
    by_cases hk : k < dk.length
    · rw [List.all_eq_true] at hdk
      have hmem : dk.getD k 0 ∈ dk := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
      have := hdk (dk.getD k 0) hmem
      simp only [decide_eq_true_eq] at this
      exact_mod_cast this
    · have hk0 : dk.getD k 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hk0]; norm_num
  have h_expand_sos : ∑ a : Fin n, ∑ b : Fin n, (dot3 0 (Bs.getD a.val []) (Bs.getD b.val []) dk : ℝ) * w a * w b =
      ∑ k ∈ Finset.range dk.length,
        (dk.getD k 0 : ℝ) * (∑ a : Fin n, (Bs.getD a.val [] |>.getD k 0 : ℝ) * w a) ^ 2 := by
    have hs1 : ∀ a b : Fin n, (dot3 0 (Bs.getD a.val []) (Bs.getD b.val []) dk : ℝ) * w a * w b =
        ∑ k ∈ Finset.range dk.length, (dk.getD k 0 : ℝ) * (((Bs.getD a.val []).getD k 0 : ℝ) * w a *
          (((Bs.getD b.val []).getD k 0 : ℝ) * w b)) := by
      intro a b
      rw [dot3_eq 0 (Bs.getD a.val []) (Bs.getD b.val []) dk, Int.cast_zero, zero_add]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hs1]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    ring
  have h_W_sum : (W : ℝ) * ∑ a : Fin n, ∑ b : Fin n, ((Ms.getD a.val []).getD b.val 0 : ℝ) * w a * w b =
      (∑ a : Fin n, ∑ b : Fin n, Δ a b * w a * w b) +
      (∑ a : Fin n, ∑ b : Fin n, (dot3 0 (Bs.getD a.val []) (Bs.getD b.val []) dk : ℝ) * w a * w b) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by simp only [Δ]; ring
  have h_Ms_nonneg : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, ((Ms.getD a.val []).getD b.val 0 : ℝ) * w a * w b := by
    have hmul : 0 ≤ (W : ℝ) * ∑ a : Fin n, ∑ b : Fin n, ((Ms.getD a.val []).getD b.val 0 : ℝ) * w a * w b := by
      rw [h_W_sum, h_expand_sos]; exact add_nonneg h_Δ_nonneg h_sos_nonneg
    exact (mul_nonneg_iff_of_pos_left hW_R).mp hmul
  have h_div : ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℝ) / den) * w a * w b =
      (∑ a : Fin n, ∑ b : Fin n, ((Ms.getD a.val []).getD b.val 0 : ℝ) * w a * w b) / den := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h_div]
  exact div_nonneg h_Ms_nonneg hden_R.le

end Soundness



-- =========================================================================
-- Univariate polynomial & strict Bernstein minorant / factor helpers
-- =========================================================================

noncomputable def poly1D (cs : List ℤ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * t ^ k

lemma poly1D_nil (t : ℝ) : poly1D [] t = 0 := by simp [poly1D]

lemma poly1D_cons (c : ℤ) (cs : List ℤ) (t : ℝ) :
    poly1D (c :: cs) t = (c : ℝ) + t * poly1D cs t := by
  unfold poly1D
  rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, List.getD_cons_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ']
  simp only [List.getD_cons_succ]; ring

def minDiffAux : ℤ → List ℤ → List ℤ
  | acc, [] => [acc]
  | acc, c :: cs => (acc - 2 * c) :: minDiffAux (2 * c) cs

def minDiff (denH : ℤ) (H : List ℤ) : List ℤ := minDiffAux denH H

lemma minDiffAux_ne_nil (acc : ℤ) (H : List ℤ) : minDiffAux acc H ≠ [] := by
  cases H <;> simp [minDiffAux]

lemma poly1D_minDiffAux (acc : ℤ) (H : List ℤ) (t : ℝ) :
    poly1D (minDiffAux acc H) t = (acc : ℝ) - 2 * (1 - t) * poly1D H t := by
  induction H generalizing acc with
  | nil => simp only [minDiffAux, poly1D_cons, poly1D_nil]; ring
  | cons c cs ih => simp only [minDiffAux, poly1D_cons, ih (2 * c)]; push_cast; ring

def polyAdd1D : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd1D xs ys

def polyScale1D (c : ℤ) (xs : List ℤ) : List ℤ := xs.map (c * ·)

def polyMul1D : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => polyAdd1D (polyScale1D x ys) (0 :: polyMul1D xs ys)

def polyEq1DAux (n : ℕ) (xs ys : List ℤ) : Bool :=
  (List.range n).all fun k => decide (xs.getD k 0 = ys.getD k 0)

def polyEq1D (xs ys : List ℤ) : Bool :=
  polyEq1DAux (max xs.length ys.length) xs ys

lemma poly1D_polyScale1D (c : ℤ) (xs : List ℤ) (t : ℝ) :
    poly1D (polyScale1D c xs) t = (c : ℝ) * poly1D xs t := by
  induction xs with
  | nil => simp [polyScale1D, poly1D_nil]
  | cons x xs ih =>
    simp only [polyScale1D, List.map_cons, poly1D_cons] at ih ⊢
    rw [ih]; push_cast; ring

lemma poly1D_polyAdd1D (xs ys : List ℤ) (t : ℝ) :
    poly1D (polyAdd1D xs ys) t = poly1D xs t + poly1D ys t := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [polyAdd1D, poly1D_nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp [polyAdd1D, poly1D_nil]
    | cons y ys =>
      simp only [polyAdd1D, poly1D_cons, ih]
      push_cast; ring

lemma poly1D_polyMul1D (xs ys : List ℤ) (t : ℝ) :
    poly1D (polyMul1D xs ys) t = poly1D xs t * poly1D ys t := by
  induction xs with
  | nil => simp [polyMul1D, poly1D_nil]
  | cons x xs ih =>
    simp only [polyMul1D, poly1D_polyAdd1D, poly1D_polyScale1D, poly1D_cons, ih]
    push_cast; ring

lemma poly1D_eq_range (xs : List ℤ) (t : ℝ) {N : ℕ} (hN : xs.length ≤ N) :
    poly1D xs t = ∑ k ∈ Finset.range N, (xs.getD k 0 : ℝ) * t ^ k := by
  unfold poly1D
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hN
  rw [hd, Finset.sum_range_add]
  have hzero : ∑ k ∈ Finset.range d, (xs.getD (xs.length + k) 0 : ℝ) * t ^ (xs.length + k) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnone : xs.getD (xs.length + k) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hnone]; simp
  rw [hzero, add_zero]

lemma poly1D_of_polyEq1D {xs ys : List ℤ} (h : polyEq1D xs ys = true) (t : ℝ) :
    poly1D xs t = poly1D ys t := by
  unfold polyEq1D polyEq1DAux at h
  rw [List.all_eq_true] at h
  rw [poly1D_eq_range xs t (le_max_left _ _), poly1D_eq_range ys t (le_max_right _ _)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk_mem : k ∈ List.range (max xs.length ys.length) := List.mem_range.mpr hk
  have heq := h k hk_mem
  simp only [decide_eq_true_eq] at heq
  rw [heq]

def mulStep (a b : ℤ) (xs : List ℤ) : List ℤ :=
  List.zipWith (· + ·) (xs.map (a * ·) ++ [0]) (0 :: xs.map (b * ·))

def repMulStep (a b : ℤ) : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | k + 1, xs => mulStep a b (repMulStep a b k xs)

def bernPolyAux (denI : ℕ) (la lb : ℤ) (deg : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => List.replicate (deg + 1) 0
  | i, c :: cs =>
    let cur := repMulStep (denI : ℤ) (denI : ℤ) (deg - i) (repMulStep la lb i [c])
    List.zipWith (· + ·) cur (bernPolyAux denI la lb deg (i + 1) cs)

def bernPoly (p : List ℤ) (denI la lb : ℤ) : List ℤ :=
  bernPolyAux denI.toNat la lb (p.length - 1) 0 p

def strictIntervalOK (p : List ℤ) (denI la lb : ℤ) : Bool :=
  decide (la < lb) && decide (p.length ≥ 1) && (bernPoly p denI la lb).all (fun c => decide (0 < c))

def allStrictIntervalsOK (p : List ℤ) (denI : ℤ) : List (ℤ × ℤ) → Bool
  | [] => true
  | (la, lb) :: rest => strictIntervalOK p denI la lb && allStrictIntervalsOK p denI rest

noncomputable def homEval (u v : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) * v ^ cs.length + u * homEval u v cs

lemma homEval_singleton (u v : ℝ) (c : ℤ) : homEval u v [c] = (c : ℝ) := by simp [homEval]
lemma homEval_zero_cons (u v : ℝ) (xs : List ℤ) : homEval u v (0 :: xs) = u * homEval u v xs := by simp [homEval]

lemma homEval_append_zero (u v : ℝ) : ∀ xs : List ℤ, homEval u v (xs ++ [0]) = v * homEval u v xs
  | [] => by simp [homEval]
  | x :: xs => by
    simp only [List.cons_append, homEval, List.length_append, List.length_cons, List.length_nil]
    rw [homEval_append_zero u v xs, pow_succ]; ring

lemma homEval_map_mul (u v : ℝ) (k : ℤ) : ∀ xs : List ℤ, homEval u v (xs.map (k * ·)) = (k : ℝ) * homEval u v xs
  | [] => by simp [homEval]
  | x :: xs => by
    simp only [List.map_cons, homEval, List.length_map]
    rw [homEval_map_mul u v k xs]; push_cast; ring

lemma homEval_zipAdd (u v : ℝ) : ∀ xs ys : List ℤ, xs.length = ys.length →
    homEval u v (List.zipWith (· + ·) xs ys) = homEval u v xs + homEval u v ys
  | [], [], _ => by simp [homEval]
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    have hzl : (List.zipWith (· + ·) xs ys).length = xs.length := by simp [h]
    simp only [List.zipWith_cons_cons, homEval, hzl, h]
    rw [homEval_zipAdd u v xs ys h]; push_cast; ring

lemma mulStep_len (a b : ℤ) (xs : List ℤ) : (mulStep a b xs).length = xs.length + 1 := by simp [mulStep]

lemma repMulStep_len (a b : ℤ) : ∀ k xs, (repMulStep a b k xs).length = xs.length + k
  | 0, xs => rfl
  | k + 1, xs => by simp only [repMulStep, mulStep_len, repMulStep_len]; omega

lemma bernPolyAux_len (denI : ℕ) (la lb : ℤ) (deg : ℕ) : ∀ i cs,
    i + cs.length = deg + 1 → (bernPolyAux denI la lb deg i cs).length = deg + 1
  | _, [], _ => by simp [bernPolyAux]
  | i, c :: cs, h => by
    simp only [List.length_cons] at h
    have ih := bernPolyAux_len denI la lb deg (i + 1) cs (by omega)
    have hl : (repMulStep (denI : ℤ) (denI : ℤ) (deg - i) (repMulStep la lb i [c])).length = deg + 1 := by
      simp only [repMulStep_len, List.length_singleton]; omega
    simp only [bernPolyAux, List.length_zipWith, ih, hl, min_self]

lemma homEval_mulStep (u v : ℝ) (a b : ℤ) (xs : List ℤ) :
    homEval u v (mulStep a b xs) = ((a : ℝ) * v + (b : ℝ) * u) * homEval u v xs := by
  unfold mulStep
  have hl : (xs.map (a * ·) ++ [0]).length = (0 :: xs.map (b * ·)).length := by simp
  rw [homEval_zipAdd u v _ _ hl, homEval_append_zero, homEval_zero_cons, homEval_map_mul, homEval_map_mul]; ring

lemma homEval_repMulStep (u v : ℝ) (a b : ℤ) : ∀ k xs,
    homEval u v (repMulStep a b k xs) = ((a : ℝ) * v + (b : ℝ) * u) ^ k * homEval u v xs
  | 0, xs => by simp [repMulStep]
  | k + 1, xs => by simp only [repMulStep, homEval_mulStep, homEval_repMulStep u v a b k xs, pow_succ]; ring

lemma homEval_rep_replicate (u v : ℝ) : ∀ n, homEval u v (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, homEval, homEval_rep_replicate u v n]

lemma homEval_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : 0 < u + v) : ∀ xs : List ℤ,
    xs ≠ [] → xs.all (fun c => decide (0 < c)) = true → 0 < homEval u v xs
  | [], hne, _ => absurd rfl hne
  | [x], _, h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at h
    simp only [homEval, List.length_nil, pow_zero, mul_one, mul_zero, add_zero]
    exact_mod_cast h
  | x :: y :: xs, _, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [homEval]
    have hx : (0 : ℝ) < x := by exact_mod_cast h.1
    have hrec : 0 < homEval u v (y :: xs) :=
      homEval_pos hu hv hsum (y :: xs) (List.cons_ne_nil _ _) (by
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]; exact h.2)
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv_pos : 0 < v := by linarith
      have ht1 : 0 < (x : ℝ) * v ^ (y :: xs).length := mul_pos hx (pow_pos hv_pos _)
      exact add_pos_of_pos_of_nonneg ht1 (mul_nonneg (le_refl (0 : ℝ)) hrec.le)
    · have ht1 : 0 ≤ (x : ℝ) * v ^ (y :: xs).length := mul_nonneg hx.le (pow_nonneg hv _)
      have ht2 : 0 < u * homEval u v (y :: xs) := mul_pos hu_pos hrec
      change 0 < (x : ℝ) * v ^ (y :: xs).length + u * homEval u v (y :: xs)
      exact add_pos_of_nonneg_of_pos ht1 ht2

lemma homEval_bernPolyAux (u v : ℝ) (denI : ℕ) (la lb : ℤ) (deg : ℕ) : ∀ i (cs : List ℤ),
    i + cs.length = deg + 1 →
    homEval u v (bernPolyAux denI la lb deg i cs) =
      ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) *
        ((la : ℝ) * v + (lb : ℝ) * u) ^ (i + k) * ((denI : ℝ) * (v + u)) ^ (deg - (i + k))
  | i, [], _ => by simp [bernPolyAux, homEval_rep_replicate]
  | i, c :: cs, h => by
    simp only [List.length_cons] at h
    have ih := homEval_bernPolyAux u v denI la lb deg (i + 1) cs (by omega)
    have hl1 : (repMulStep (denI : ℤ) (denI : ℤ) (deg - i) (repMulStep la lb i [c])).length = deg + 1 := by
      simp only [repMulStep_len, List.length_singleton]; omega
    have hl2 := bernPolyAux_len denI la lb deg (i + 1) cs (by omega)
    simp only [bernPolyAux]
    rw [homEval_zipAdd u v _ _ (hl1.trans hl2.symm), ih]
    rw [homEval_repMulStep, homEval_repMulStep, homEval_singleton]
    rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hi1 : i + 1 + k = i + (k + 1) := by omega
      rw [hi1]; rfl
    · rw [Nat.add_zero]; push_cast; ring

lemma poly1D_pos_of_strictIntervalOK {p : List ℤ} {denI la lb : ℤ}
    (hden : 0 < denI) (hok : strictIntervalOK p denI la lb = true) {t : ℝ}
    (ht_lo : (la : ℝ) ≤ (denI : ℝ) * t) (ht_hi : (denI : ℝ) * t ≤ (lb : ℝ)) :
    0 < poly1D p t := by
  simp only [strictIntervalOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  set v : ℝ := (lb : ℝ) - (denI : ℝ) * t
  set u : ℝ := (denI : ℝ) * t - (la : ℝ)
  have hv0 : 0 ≤ v := sub_nonneg.mpr ht_hi
  have hu0 : 0 ≤ u := sub_nonneg.mpr ht_lo
  have hsum_pos : 0 < u + v := by
    have : (0 : ℝ) < (lb : ℝ) - la := by exact_mod_cast (by omega : 0 < lb - la)
    have huv : u + v = (lb : ℝ) - la := by simp only [u, v]; ring
    linarith
  have hdeg : 0 + p.length = (p.length - 1) + 1 := by omega
  have hbp_len : (bernPoly p denI la lb).length = (p.length - 1) + 1 := by
    unfold bernPoly; exact bernPolyAux_len denI.toNat la lb (p.length - 1) 0 p hdeg
  have hbp_ne : bernPoly p denI la lb ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpos : 0 < homEval u v (bernPoly p denI la lb) := homEval_pos hu0 hv0 hsum_pos _ hbp_ne hok.2
  have heq := homEval_bernPolyAux u v denI.toNat la lb (p.length - 1) 0 p hdeg
  unfold bernPoly at hpos
  have hnatN : (denI.toNat : ℝ) = (denI : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hden.le
  have h_lin1 : (la : ℝ) * v + (lb : ℝ) * u = ((lb : ℝ) - la) * (denI : ℝ) * t := by simp only [u, v]; ring
  have h_lin2 : (denI.toNat : ℝ) * (v + u) = ((lb : ℝ) - la) * (denI : ℝ) := by rw [hnatN]; simp only [u, v]; ring
  rw [heq, h_lin1, h_lin2] at hpos
  have h_sum_eq : ∑ k ∈ Finset.range p.length, (p.getD k 0 : ℝ) *
        ((((lb : ℝ) - la) * (denI : ℝ) * t)) ^ (0 + k) *
        (((lb : ℝ) - la) * (denI : ℝ)) ^ ((p.length - 1) - (0 + k)) =
      (((lb : ℝ) - la) * (denI : ℝ)) ^ (p.length - 1) * poly1D p t := by
    unfold poly1D; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ p.length - 1 := by omega
    rw [Nat.zero_add]
    calc _ = (p.getD k 0 : ℝ) * t ^ k * ((((lb : ℝ) - la) * (denI : ℝ)) ^ k *
          (((lb : ℝ) - la) * (denI : ℝ)) ^ (p.length - 1 - k)) := by rw [mul_pow]; ring
      _ = (((lb : ℝ) - la) * (denI : ℝ)) ^ (p.length - 1) * ((p.getD k 0 : ℝ) * t ^ k) := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]; ring
  rw [h_sum_eq] at hpos
  have hpos_den : 0 < (((lb : ℝ) - la) * (denI : ℝ)) ^ (p.length - 1) := by
    have h1 : (0 : ℝ) < (lb : ℝ) - la := by exact_mod_cast (by omega : 0 < lb - la)
    have h2 : (0 : ℝ) < denI := by exact_mod_cast hden
    positivity
  exact (mul_pos_iff_of_pos_left hpos_den).mp hpos

lemma poly1D_pos_of_strictIntervals {p : List ℤ} {denI : ℤ} (hden : 0 < denI) :
    ∀ ivs : List (ℤ × ℤ), allStrictIntervalsOK p denI ivs = true →
      ∀ {t : ℝ}, (∃ ab ∈ ivs, (ab.1 : ℝ) ≤ (denI : ℝ) * t ∧ (denI : ℝ) * t ≤ ab.2) →
      0 < poly1D p t
  | [], _, _, ⟨_, hmem, _⟩ => by simp at hmem
  | (la, lb) :: rest, hok, t, ⟨ab, hmem, ht⟩ => by
    simp only [allStrictIntervalsOK, Bool.and_eq_true] at hok
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact poly1D_pos_of_strictIntervalOK hden hok.1 ht.1 ht.2
    · exact poly1D_pos_of_strictIntervals hden rest hok.2 ⟨ab, hmem', ht⟩

def chainOK (la lb : ℤ) : List (ℤ × ℤ) → Bool
  | [] => false
  | [(a, b)] => decide (a = la ∧ b = lb ∧ a < b)
  | (a, b) :: (c, d) :: rest => decide (a = la ∧ b = c ∧ a < b) && chainOK c lb ((c, d) :: rest)

lemma chainOK_cov (la lb : ℤ) (x : ℝ) : ∀ ivs : List (ℤ × ℤ), chainOK la lb ivs = true →
    (la : ℝ) ≤ x → x ≤ lb → ∃ ab ∈ ivs, (ab.1 : ℝ) ≤ x ∧ x ≤ ab.2
  | [], h, _, _ => by simp [chainOK] at h
  | [(a, b)], h, hx1, hx2 => by
    simp only [chainOK, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl, _⟩
    exact ⟨(a, b), by simp, hx1, hx2⟩
  | (a, b) :: (c, d) :: rest, h, hx1, hx2 => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h.1 with ⟨rfl, rfl, _⟩
    by_cases hx : x ≤ (b : ℝ)
    · exact ⟨(a, b), by simp, hx1, hx⟩
    · obtain ⟨ab, hm, h1, h2⟩ := chainOK_cov b lb x ((b, d) :: rest) h.2 (le_of_not_ge hx) hx2
      exact ⟨ab, by simp [hm], h1, h2⟩

theorem poly1D_pos_of_chain (denI la lb : ℤ) (q : List ℤ) (ivs : List (ℤ × ℤ))
    (hdenI : 0 < denI)
    (hok : allStrictIntervalsOK q denI ivs = true)
    (hchain : chainOK la lb ivs = true)
    {t : ℝ} (ht_lo : (la : ℝ) ≤ (denI : ℝ) * t) (ht_hi : (denI : ℝ) * t ≤ lb) :
    0 < poly1D q t :=
  poly1D_pos_of_strictIntervals hdenI ivs hok (chainOK_cov la lb ((denI : ℝ) * t) ivs hchain ht_lo ht_hi)

theorem H_rem_of_fac_pos (denH denQ : ℤ) (H fac q : List ℤ)
    (hdenH : 0 < denH) (hdenQ : 0 < denQ)
    (hfac_eq : polyEq1D (polyScale1D denQ (minDiff denH H)) (polyScale1D denH (polyMul1D fac q)) = true)
    {t : ℝ} (ht1 : t < 1) (hq_pos : 0 < poly1D q t) (hfac_nn : 0 ≤ poly1D fac t) :
    poly1D H t / (denH : ℝ) ≤ Sphere.Tasks.rieszTwo t ∧
      (poly1D H t / (denH : ℝ) = Sphere.Tasks.rieszTwo t → poly1D fac t = 0) := by
  have hH : (0 : ℝ) < denH := by exact_mod_cast hdenH
  have hQ : (0 : ℝ) < denQ := by exact_mod_cast hdenQ
  have h2t : 0 < 2 - 2 * t := by linarith
  have heq_p := poly1D_of_polyEq1D hfac_eq t
  unfold minDiff at heq_p
  rw [poly1D_polyScale1D, poly1D_polyScale1D, poly1D_minDiffAux, poly1D_polyMul1D] at heq_p
  have hid : (denQ : ℝ) * (denH : ℝ) * (2 - 2 * t) * (Sphere.Tasks.rieszTwo t - poly1D H t / denH) =
      (denH : ℝ) * (poly1D fac t * poly1D q t) := by
    unfold Sphere.Tasks.rieszTwo
    have hmul : (2 - 2 * t) * (1 / (2 - 2 * t) - poly1D H t / denH) =
        ((denH : ℝ) - 2 * (1 - t) * poly1D H t) / denH := by
      field_simp [h2t.ne', hH.ne']
    calc (denQ : ℝ) * (denH : ℝ) * (2 - 2 * t) * (1 / (2 - 2 * t) - poly1D H t / denH)
        = (denQ : ℝ) * (denH : ℝ) * ((2 - 2 * t) * (1 / (2 - 2 * t) - poly1D H t / denH)) := by ring
      _ = (denQ : ℝ) * (denH : ℝ) * (((denH : ℝ) - 2 * (1 - t) * poly1D H t) / denH) := by rw [hmul]
      _ = (denQ : ℝ) * ((denH : ℝ) - 2 * (1 - t) * poly1D H t) := by field_simp [hH.ne']
      _ = (denH : ℝ) * (poly1D fac t * poly1D q t) := heq_p
  have hpos_pre : 0 < (denQ : ℝ) * (denH : ℝ) * (2 - 2 * t) := by positivity
  have hrhs_nn : 0 ≤ (denH : ℝ) * (poly1D fac t * poly1D q t) :=
    mul_nonneg hH.le (mul_nonneg hfac_nn hq_pos.le)
  have hdiff_nn : 0 ≤ Sphere.Tasks.rieszTwo t - poly1D H t / denH := by
    have : 0 ≤ (denQ : ℝ) * (denH : ℝ) * (2 - 2 * t) * (Sphere.Tasks.rieszTwo t - poly1D H t / denH) := by
      rw [hid]; exact hrhs_nn
    exact nonneg_of_mul_nonneg_right this hpos_pre
  constructor
  · linarith
  · intro heq
    have h0 : (denH : ℝ) * (poly1D fac t * poly1D q t) = 0 := by
      rw [← hid, heq]; ring
    rcases mul_eq_zero.mp h0 with hH0 | hfq
    · exact absurd hH0 hH.ne'
    · rcases mul_eq_zero.mp hfq with hf | hq
      · exact hf
      · exact absurd hq hq_pos.ne'

-- =========================================================================
-- Matrix congruence helpers for N * R * N^T on small matrices (F blocks)
-- =========================================================================

def vecDot : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x * y + vecDot xs ys
  | _, _ => 0

def bilRow : List ℤ → List (List ℤ) → List ℤ → ℤ
  | a :: as, r :: rs, bs => a * vecDot r bs + bilRow as rs bs
  | _, _, _ => 0

def matNRNTRow (na : List ℤ) (R N : List (List ℤ)) (M_a : List ℤ) : Bool :=
  match N, M_a with
  | [], [] => true
  | nb :: nbs, m :: ms => decide (m = bilRow na R nb) && matNRNTRow na R nbs ms
  | _, _ => false

def matNRNT_ok_go (N0 : List (List ℤ)) : List (List ℤ) → List (List ℤ) → List (List ℤ) → Bool
  | [], _, [] => true
  | na :: nas, R, ma :: mas => matNRNTRow na R N0 ma && matNRNT_ok_go N0 nas R mas
  | _, _, _ => false

def matNRNT_ok (N R M : List (List ℤ)) : Bool :=
  matNRNT_ok_go N N R M

lemma vecDot_eq : ∀ (r bs : List ℤ), r.length = bs.length →
    (vecDot r bs : ℝ) = ∑ q ∈ Finset.range bs.length, (r.getD q 0 : ℝ) * (bs.getD q 0 : ℝ)
  | [], [], _ => by simp [vecDot]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [vecDot, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, Int.cast_add, Int.cast_mul, vecDot_eq xs ys h]
    ring

lemma bilRow_eq : ∀ (as : List ℤ) (rs : List (List ℤ)) (bs : List ℤ),
    as.length = rs.length → (∀ r ∈ rs, r.length = bs.length) →
    (bilRow as rs bs : ℝ) = ∑ p ∈ Finset.range as.length, ∑ q ∈ Finset.range bs.length,
      (as.getD p 0 : ℝ) * ((rs.getD p []).getD q 0 : ℝ) * (bs.getD q 0 : ℝ)
  | [], [], _, _, _ => by simp [bilRow]
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | a :: as, r :: rs, bs, hlen, hrlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hr0 : r.length = bs.length := hrlen r (by simp)
    have hrs : ∀ r' ∈ rs, r'.length = bs.length := fun r' hr' => hrlen r' (by simp [hr'])
    simp only [bilRow, Int.cast_add, Int.cast_mul, vecDot_eq r bs hr0,
      bilRow_eq as rs bs hlen hrs, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring

lemma matNRNT_row_sound (na : List ℤ) (R : List (List ℤ)) (r : ℕ)
    (hna : na.length = r) (hRlen : R.length = r) (hRsq : sqMatOK r R = true) :
    ∀ (N : List (List ℤ)) (M_a : List ℤ),
      (∀ nb ∈ N, nb.length = r) → matNRNTRow na R N M_a = true →
      ∀ b < M_a.length, (M_a.getD b 0 : ℝ) =
        ∑ p : Fin r, ∑ q : Fin r, (na.getD p.val 0 : ℝ) *
          ((R.getD p.val []).getD q.val 0 : ℝ) * ((N.getD b []).getD q.val 0 : ℝ)
  | [], [], _, _, b, hb => by simp at hb
  | [], _ :: _, _, hok, _, _ => by simp [matNRNTRow] at hok
  | _ :: _, [], _, hok, _, _ => by simp [matNRNTRow] at hok
  | nb :: nbs, m :: ms, hN, hok, b, hb => by
    simp only [matNRNTRow, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hnb : nb.length = r := hN nb (by simp)
    have hrlen : ∀ row ∈ R, row.length = nb.length := fun row hr => by
      rw [hnb]; exact sqMatOK_sound R hRsq row hr
    cases b with
    | zero =>
      simp only [List.getD_cons_zero]
      have hbe := bilRow_eq na R nb (hna.trans hRlen.symm) hrlen
      have hbe2 : (bilRow na R nb : ℝ) =
          ∑ p : Fin r, ∑ q : Fin r, (na.getD p.val 0 : ℝ) *
            ((R.getD p.val []).getD q.val 0 : ℝ) * (nb.getD q.val 0 : ℝ) := by
        rw [hbe, hna, hnb, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun p _ => (Fin.sum_univ_eq_sum_range _ r).symm
      rw [hok.1]
      exact hbe2
    | succ b' =>
      have hrec := matNRNT_row_sound na R r hna hRlen hRsq nbs ms
        (fun x hx => hN x (by simp [hx])) hok.2 b' (by simpa using Nat.lt_of_succ_lt_succ hb)
      simpa using hrec

lemma matNRNT_ok_sound_go {r : ℕ} (R N0 : List (List ℤ))
    (hRlen : R.length = r) (hRsq : sqMatOK r R = true) (hN0 : ∀ nb ∈ N0, nb.length = r) :
    ∀ (N M : List (List ℤ)) (a : ℕ),
      (∀ na ∈ N, na.length = r) → matNRNT_ok_go N0 N R M = true →
      a < M.length →
      ∀ b < (M.getD a []).length, ((M.getD a []).getD b 0 : ℝ) =
        ∑ p : Fin r, ∑ q : Fin r, ((N.getD a []).getD p.val 0 : ℝ) *
          ((R.getD p.val []).getD q.val 0 : ℝ) * ((N0.getD b []).getD q.val 0 : ℝ)
  | [], [], _, _, _, ha => by simp at ha
  | [], _ :: _, _, _, hok, _ => by simp [matNRNT_ok_go] at hok
  | _ :: _, [], _, _, hok, _ => by simp [matNRNT_ok_go] at hok
  | na :: nas, ma :: mas, a, hN, hok, ha => by
    simp only [matNRNT_ok_go, Bool.and_eq_true] at hok
    have hna : na.length = r := hN na (by simp)
    cases a with
    | zero =>
      intro b hb
      simpa using matNRNT_row_sound na R r hna hRlen hRsq N0 ma hN0 hok.1 b hb
    | succ a' =>
      intro b hb
      exact matNRNT_ok_sound_go R N0 hRlen hRsq hN0 nas mas a'
        (fun x hx => hN x (by simp [hx])) hok.2 (by simpa using Nat.lt_of_succ_lt_succ ha) b hb

lemma matNRNT_ok_sound {n r : ℕ} (N R M : List (List ℤ))
    (hNlen : N.length = n) (hNsq : sqMatOK r N = true)
    (hRlen : R.length = r) (hRsq : sqMatOK r R = true)
    (hMlen : M.length = n) (hMsq : sqMatOK n M = true)
    (hok : matNRNT_ok N R M = true) :
    ∀ a b : Fin n, ((M.getD a.val []).getD b.val 0 : ℝ) =
      ∑ p : Fin r, ∑ q : Fin r, ((N.getD a.val []).getD p.val 0 : ℝ) *
        ((R.getD p.val []).getD q.val 0 : ℝ) * ((N.getD b.val []).getD q.val 0 : ℝ) := by
  have hNmem : ∀ row ∈ N, row.length = r := sqMatOK_sound N hNsq
  intro a b
  have haM : a.val < M.length := hMlen ▸ a.isLt
  have hma_mem : M.getD a.val [] ∈ M := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haM]; exact List.getElem_mem haM
  have hbM : b.val < (M.getD a.val []).length := by
    rw [sqMatOK_sound M hMsq _ hma_mem]; exact b.isLt
  exact matNRNT_ok_sound_go R N hRlen hRsq hNmem N M a.val hNmem hok haM b.val hbM

end Sphere.Work.M605
