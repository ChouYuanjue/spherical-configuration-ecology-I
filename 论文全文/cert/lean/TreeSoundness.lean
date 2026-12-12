import Mathlib.Order.Basic
import Mathlib.Order.Interval.Set.Defs

/-! Soundness of replay for finite binary subdivision certificates.
No geometric implication or correctness of a leaf test is built in.
This checker takes a parsed tree, not an encoded byte stream. -/
namespace TreeSoundness

universe u v w
variable {State : Type u} {Hint : Type v} {Point : Type w}

inductive Tree (Hint : Type v) where
  | leaf (hint : Hint)
  | branch (left right : Tree Hint)

/-- Both children are mandatory. A failed split rejects the claimed branch. -/
def replay (check : State → Hint → Bool)
    (split : State → Option (State × State)) : Tree Hint → State → Bool
  | .leaf hint, s => check s hint
  | .branch left right, s =>
    match split s with
    | none => false
    | some (a, b) => replay check split left a && replay check split right b

/-- Feasibility may include the mathematical hypotheses of the problem,
not only membership of the candidate point in the current box. -/
theorem replay_sound (feasible : State → Point → Prop)
    (check : State → Hint → Bool) (split : State → Option (State × State))
    (leaf_sound : ∀ s h, check s h = true → ∀ x, ¬ feasible s x)
    (covers : ∀ s a b, split s = some (a,b) →
      ∀ x, feasible s x → feasible a x ∨ feasible b x)
    (t : Tree Hint) (s : State) (accepted : replay check split t s = true) :
    ∀ x, ¬ feasible s x := by
  induction t generalizing s with
  | leaf h => exact leaf_sound s h accepted
  | branch left right ihl ihr =>
    intro x hx
    cases hs : split s with
    | none => simp [replay, hs] at accepted
    | some pair =>
      obtain ⟨a,b⟩ := pair
      simp only [replay, hs, Bool.and_eq_true] at accepted
      rcases covers s a b hs x hx with ha | hb
      · exact ihl a accepted.1 x ha
      · exact ihr b accepted.2 x hb

/-- Composition with an optional contraction. The contraction need only
retain feasible points. A failure is never interpreted as an exclusion. -/
def contractSplit (contract : State → Option State)
    (split : State → Option (State × State)) (s : State) :=
  (contract s).bind split

theorem contractSplit_covers (feasible : State → Point → Prop)
    (contract : State → Option State) (split : State → Option (State × State))
    (retains : ∀ s c, contract s = some c → ∀ x, feasible s x → feasible c x)
    (covers : ∀ c a b, split c = some (a,b) →
      ∀ x, feasible c x → feasible a x ∨ feasible b x)
    (s a b : State) (hs : contractSplit contract split s = some (a,b)) :
    ∀ x, feasible s x → feasible a x ∨ feasible b x := by
  intro x hx
  cases hc : contract s with
  | none => simp [contractSplit, hc] at hs
  | some c =>
    simp [contractSplit, hc] at hs
    exact covers c a b hs x (retains s c hc x hx)

section Intervals
variable {α : Type u} [LinearOrder α]

/-- The common cut can be any point. Even an exterior cut preserves
coverage, though it need not yield two proper subintervals. -/
theorem closed_cover {l r x : α} (m : α) (hx : x ∈ Set.Icc l r) :
    x ∈ Set.Icc l m ∨ x ∈ Set.Icc m r := by
  rcases le_total x m with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

/-- When the cut is inside, the two closed intervals have exactly the
same union as the parent. The point of contact belongs to both. -/
theorem closed_union {l m r x : α} (hl : l ≤ m) (hr : m ≤ r) :
    x ∈ Set.Icc l r ↔ x ∈ Set.Icc l m ∨ x ∈ Set.Icc m r := by
  refine ⟨closed_cover m, ?_⟩
  rintro (h | h)
  · exact ⟨h.1, h.2.trans hr⟩
  · exact ⟨hl.trans h.1, h.2⟩

/-- Keeping feasible points in [l',r'] suffices. Inclusion of intervals
in the opposite direction alone would not justify a contraction. -/
theorem contracted_closed_cover (P : α → Prop) {l r l' r' : α}
    (retains : ∀ x, P x → x ∈ Set.Icc l r → x ∈ Set.Icc l' r')
    (m : α) {x : α} (hp : P x) (hx : x ∈ Set.Icc l r) :
    x ∈ Set.Icc l' m ∨ x ∈ Set.Icc m r' :=
  closed_cover m (retains x hp hx)

end Intervals

section Boxes
variable {ι : Type v} [DecidableEq ι] {α : Type u} [LinearOrder α]

def inside (B : ι → α × α) (x : ι → α) : Prop :=
  ∀ i, x i ∈ Set.Icc (B i).1 (B i).2

def leftBox (B : ι → α × α) (j : ι) (m : α) (i : ι) : α × α :=
  if i = j then ((B i).1, m) else B i

def rightBox (B : ι → α × α) (j : ι) (m : α) (i : ι) : α × α :=
  if i = j then (m, (B i).2) else B i

/-- Simultaneous contraction of any coordinates, then a cut in one
coordinate. The other coordinates use the contracted bounds. -/
theorem contracted_box_cover (P : (ι → α) → Prop)
    {B C : ι → α × α}
    (retains : ∀ x, P x → inside B x → inside C x)
    (j : ι) (m : α) {x : ι → α} (hp : P x) (hx : inside B x) :
    inside (leftBox C j m) x ∨ inside (rightBox C j m) x := by
  have hc := retains x hp hx
  rcases closed_cover m (hc j) with h | h
  · left
    intro i
    by_cases hi : i = j
    · subst i
      simpa [leftBox] using h
    · simpa [leftBox, hi] using hc i
  · right
    intro i
    by_cases hi : i = j
    · subst i
      simpa [rightBox] using h
    · simpa [rightBox, hi] using hc i

end Boxes

-- Small reduction tests exercise both branches, failed splits and wrong hints.
private def demoTree : Tree Nat := .branch (.leaf 1) (.leaf 2)
private def demoSplit (s : Nat) : Option (Nat × Nat) :=
  if s == 0 then some (1,2) else none
example : replay (fun s h => s == h) demoSplit demoTree 0 = true := by rfl
example : replay (fun s h => s == h) demoSplit demoTree 1 = false := by rfl
example : replay (fun s h => s == h) demoSplit (.branch (.leaf 1) (.leaf 1)) 0 = false := by rfl

#print axioms contracted_box_cover
#print axioms replay_sound
#print axioms contractSplit_covers
#print axioms closed_cover
#print axioms closed_union
#print axioms contracted_closed_cover
end TreeSoundness
