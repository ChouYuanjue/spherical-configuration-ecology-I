import SphereSpace
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
Public propositions for the seven- and eight-point classification.
Proofs of auxiliary results and conditional implications are in separate files.
-/
noncomputable section
open scoped RealInnerProductSpace BigOperators
open MeasureTheory
namespace Sphere

variable {n : ℕ}

def Configuration (X : Points n) : Prop :=
  Function.Injective X ∧ ∀ i, ‖X i‖ = 1

def Admissible (V : ℝ → ℝ) : Prop :=
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ V a ≠ V b) ∧
  ∀ k : ℕ, ∀ d : ℝ, 0 < d →
    DifferentiableAt ℝ (iteratedDeriv k V) d ∧
    0 ≤ (-1 : ℝ)^k * iteratedDeriv k V d

def Energy (K : E → E → ℝ) (X : Points n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), K (X i) (X j)

def Minimum (K : E → E → ℝ) (X : Points n) : Prop :=
  Configuration X ∧ ∀ Y : Points n, Configuration Y → Energy K X ≤ Energy K Y

def chord (V : ℝ → ℝ) (x y : E) : ℝ := V (‖x - y‖ ^ 2)
def dot (f : ℝ → ℝ) (x y : E) : ℝ := f ⟪x,y⟫

def Realizable (X : Points n) : Prop :=
  ∃ V : ℝ → ℝ, Admissible V ∧ Minimum (chord V) X

def FiniteMinimum (X : Points n) (k : ℕ) : Prop :=
  0 < k ∧ ∃ w lam : Fin k → ℝ,
    (∀ j, 0 < w j ∧ 0 < lam j) ∧ Function.Injective lam ∧
    Minimum (dot (fun t => ∑ j : Fin k, w j * Real.exp (lam j * t))) X

def FiniteRealizable (X : Points n) : Prop := ∃ k, FiniteMinimum X k

-- All symmetries act on the point set. There is no chosen labeling of the orbits.
def Preserves (X : Points n) (g : E → E) : Prop :=
  g '' Set.range X = Set.range X

def FullGroup (X : Points n) : Set (E → E) :=
  {g | (∃ U : O, (U : E → E) = g) ∧ Preserves X g}

def Trivial (X : Points n) : Prop := FullGroup X = {id}

def orbit (G : Set (E → E)) (p : E) : Set E :=
  {q | ∃ g ∈ G, g p = q}

def OrbitSizes (X : Points n) (G : Set (E → E)) (sizes : List ℕ) : Prop :=
  ∃ p : Fin sizes.length → E,
    (∀ i, p i ∈ Set.range X ∧ (orbit G (p i)).ncard = sizes.get i) ∧
    ∀ x ∈ Set.range X, ∃! i, x ∈ orbit G (p i)

-- Standard Schoenflies groups in a frame with vertical third axis.
def xyz (x y z : ℝ) : E := !₂[x, y, z]

def turn (a s h : ℝ) (p : E) : E :=
  xyz (Real.cos a * p 0 - Real.sin a * (s * p 1))
      (Real.sin a * p 0 + Real.cos a * (s * p 1)) (h * p 2)

def Sign (s : ℝ) : Prop := s = 1 ∨ s = -1

def C1 : Set (E → E) := {id}
def Cs : Set (E → E) := {g | ∃ s, Sign s ∧ g = turn 0 s 1}
def C2 : Set (E → E) := {g | ∃ j : Fin 2, g = turn (j.val * Real.pi) 1 1}
def C2v : Set (E → E) :=
  {g | ∃ j : Fin 2, ∃ s, Sign s ∧ g = turn (j.val * Real.pi) s 1}
def C3v : Set (E → E) :=
  {g | ∃ j : Fin 3, ∃ s, Sign s ∧ g = turn (j.val * (2*Real.pi/3)) s 1}
def D2 : Set (E → E) :=
  {g | ∃ j : Fin 2, ∃ s, Sign s ∧ g = turn (j.val * Real.pi) s s}
def D5h : Set (E → E) :=
  {g | ∃ j : Fin 5, ∃ s h, Sign s ∧ Sign h ∧ g = turn (j.val * (2*Real.pi/5)) s h}
def D4d : Set (E → E) :=
  {g | ∃ j : Fin 8, ∃ s, Sign s ∧ g = turn (j.val * (Real.pi/4)) s ((-1)^j.val)}
def D2d : Set (E → E) :=
  {g | ∃ j : Fin 4, ∃ s, Sign s ∧ g = turn (j.val * (Real.pi/2)) s ((-1)^j.val)}

def HasType (X : Points n) (G : Set (E → E)) (sizes : List ℕ) : Prop :=
  (∃ Q : O, FullGroup (fun i => Q (X i)) = G) ∧ OrbitSizes X (FullGroup X) sizes

def Shapes (P : Points n → Prop) : Set (ShapeSpace n) :=
  {K | ∃ X, Configuration X ∧ P X ∧ K = shape X}

def Row (n : ℕ) (G : Set (E → E)) (sizes : List ℕ) (d : ℕ) : Prop :=
  let T := Shapes (fun X : Points n => HasType X G sizes)
  dimH T ≤ d ∧
  ∃ U : Set (ShapeSpace n), IsOpen U ∧ (U ∩ T).Nonempty ∧
    dimH (U ∩ T) = d ∧
    ∀ X : Points n, Configuration X → HasType X G sizes → shape X ∈ U → FiniteRealizable X

def IsolatedD5h : Prop :=
  let T := Shapes (fun X : Points 7 => HasType X D5h [2,5])
  ∀ p ∈ T, ∃ U : Set (ShapeSpace 7), IsOpen U ∧ U ∩ T = {p}

def Theorem11 : Prop :=
  Row 7 D5h [2,5] 0 ∧
  Row 7 C3v [1,3,3] 2 ∧
  Row 7 Cs [1,1,1,2,2] 6 ∧
  Row 7 C2 [1,2,2,2] 5 ∧
  Row 7 C2v [1,2,4] 3 ∧
  Row 7 C1 [1,1,1,1,1,1,1] 11 ∧
  Row 8 D4d [8] 1 ∧
  Row 8 D2 [4,4] 4 ∧
  Row 8 C2v [4,2,2] 4 ∧
  Row 8 C2 [2,2,2,2] 7 ∧
  Row 8 D2d [4,4] 2 ∧
  IsolatedD5h

def reflection (u x : E) : E := x - (2 * ⟪x,u⟫) • u
def halfTurn (u x : E) : E := (2 * ⟪x,u⟫) • u - x

def Mirror (X : Points n) (u : E) : Prop :=
  ‖u‖ = 1 ∧ Preserves X (reflection u)

def fixed (X : Points n) (u : E) : Set E :=
  {x | x ∈ Set.range X ∧ reflection u x = x}

def Perpendicular (X : Points n) (u v : E) : Prop :=
  Mirror X v ∧ ⟪u,v⟫ = 0

def Mirror71 : Prop :=
  ∀ (V : ℝ → ℝ) (X : Points 7) (u : E), Admissible V → Minimum (chord V) X →
    Mirror X u → (fixed X u).ncard = 1 →
    ∃ v, Perpendicular X u v

def Mirror84 : Prop :=
  ∀ (V : ℝ → ℝ) (X : Points 8) (u : E), Admissible V → Minimum (chord V) X →
    Mirror X u → (fixed X u).ncard = 4 →
    ∃ v, Perpendicular X u v ∧ fixed X v = Set.range X \ fixed X u ∧
      ∀ x ∈ fixed X u, reflection v x ∈ fixed X u ∧ reflection v x ≠ x ∧
        reflection v (reflection v x) = x

def Mirror82 : Prop :=
  ∀ (V : ℝ → ℝ) (X : Points 8) (u : E), Admissible V → Minimum (chord V) X →
    Mirror X u → (fixed X u).ncard = 2 →
    ∃ v, Perpendicular X u v ∧ (fixed X v).ncard = 2 ∧
      Disjoint (fixed X u) (fixed X v) ∧
      OrbitSizes X {id, reflection u, reflection v, reflection u ∘ reflection v} [2,2,4]

def Theorem12 : Prop := Mirror71 ∧ Mirror84 ∧ Mirror82

def Seven (X : Points 7) : Prop :=
  HasType X D5h [2,5] ∨ HasType X C3v [1,3,3] ∨ HasType X Cs [1,1,1,2,2] ∨
  HasType X C2 [1,2,2,2] ∨ HasType X C2v [1,2,4] ∨ HasType X C1 [1,1,1,1,1,1,1]

def Eight (X : Points 8) : Prop :=
  HasType X D4d [8] ∨ HasType X D2 [4,4] ∨ HasType X C2v [4,2,2] ∨
  HasType X C2 [2,2,2,2] ∨ HasType X D2d [4,4]

def Occurs (n : ℕ) (G : Set (E → E)) (sizes : List ℕ) : Prop :=
  ∃ X : Points n, HasType X G sizes ∧ Realizable X

def AllOccur : Prop :=
  Occurs 7 D5h [2,5] ∧ Occurs 7 C3v [1,3,3] ∧ Occurs 7 Cs [1,1,1,2,2] ∧
  Occurs 7 C2 [1,2,2,2] ∧ Occurs 7 C2v [1,2,4] ∧ Occurs 7 C1 [1,1,1,1,1,1,1] ∧
  Occurs 8 D4d [8] ∧ Occurs 8 D2 [4,4] ∧ Occurs 8 C2v [4,2,2] ∧
  Occurs 8 C2 [2,2,2,2] ∧ Occurs 8 D2d [4,4]

def OnlyListed : Prop :=
  (∀ X : Points 7, Realizable X → Seven X) ∧
  (∀ X : Points 8, Realizable X → ¬ Trivial X → Eight X)

def NoTrivialEight : Prop := ∀ X : Points 8, Realizable X → ¬ Trivial X
def HasHalfTurn (X : Points 8) : Prop := ∃ u : E, ‖u‖ = 1 ∧ Preserves X (halfTurn u)

def R (n : ℕ) := Shapes (fun X : Points n => Realizable X)
def R8nontrivial := Shapes (fun X : Points 8 => Realizable X ∧ ¬ Trivial X)

def FullIsC2v (X : Points 8) : Prop := ∃ Q : O, FullGroup (fun i => Q (X i)) = C2v

def Theorem13 : Prop :=
  AllOccur ∧ OnlyListed ∧
  (∀ X : Points 8, Realizable X → FullIsC2v X → OrbitSizes X (FullGroup X) [4,2,2]) ∧
  dimH (R 7) = 11 ∧ 7 ≤ dimH (R 8) ∧ dimH (R 8) ≤ 13 ∧
  (NoTrivialEight ↔ ∀ X : Points 8, Realizable X → HasHalfTurn X) ∧
  (NoTrivialEight → dimH (R 8) = 7)

-- Statement of the realization consequence of 3.1, for the two sizes studied here.
def InnerValues (X : Points n) : Set ℝ :=
  {t | ∃ i j : Fin n, i < j ∧ t = ⟪X i,X j⟫}

def FiniteReduction : Prop :=
  ∀ n : ℕ, (n = 7 ∨ n = 8) → ∀ X : Points n,
    Realizable X ↔ ∃ k : ℕ, k ≤ (InnerValues X).ncard ∧ FiniteMinimum X k

def Design2 (X : Points 8) : Prop :=
  (∑ i, X i) = 0 ∧ ∀ a b : Fin 3,
    (∑ i, X i a * X i b) = if a = b then (8 : ℝ)/3 else 0

def Design3 (X : Points 8) : Prop :=
  Design2 X ∧ ∀ a b c : Fin 3, (∑ i, X i a * X i b * X i c) = 0

def Squares (X : Points 8) : Prop :=
  ∃ (Q : O) (φ : ℝ), 0 ≤ φ ∧ φ ≤ Real.pi/4 ∧
    Set.range (fun i => Q (X i)) =
      {p | ∃ j : Fin 4, ∃ h : ℝ, Sign h ∧
        let a := j.val * (Real.pi/2) + (if h = 1 then 0 else φ)
        p = xyz (Real.sqrt (2/3) * Real.cos a) (Real.sqrt (2/3) * Real.sin a)
                (h / Real.sqrt 3)}

def Theorem46 : Prop :=
  ∀ X : Points 8, Configuration X → (Design3 X ↔ Squares X)

def Theorem47 : Prop :=
  ∀ X : Points 8, Configuration X → Design2 X →
    (∃ i j : Fin 8, i < j ∧ (1 : ℝ)/3 ≤ ⟪X i,X j⟫) ∧
    (((∀ i j : Fin 8, i < j → ⟪X i,X j⟫ ≤ (1 : ℝ)/3) ∧
      (∃ i j : Fin 8, i < j ∧ ⟪X i,X j⟫ = (1 : ℝ)/3)) ↔ Squares X)

-- Candidate types from 6.8, separated from dimension bounds.
def Candidates : Prop :=
  (∀ X : Points 7, Realizable X → Seven X ∨ HasType X Cs [1,2,2,2]) ∧
  (∀ X : Points 8, Realizable X →
    Eight X ∨ HasType X C2v [2,2,2,2] ∨ HasType X Cs [1,1,1,1,2,2] ∨
    HasType X Cs [1,1,2,2,2] ∨ Trivial X)

def NoFourPairs : Prop :=
  ∀ X : Points 8, Realizable X → ¬ HasType X C2v [2,2,2,2]

def Theorem94 : Prop :=
  ∀ X : Points 7,
    Minimum (dot (fun t => 2 * Real.exp (t/2) +
      (1 / (10:ℝ)^8) * Real.exp ((10:ℝ)^8 * (t - 111/500)))) X →
    Trivial X ∧ ∀ i j : Fin 7, i < j → ⟪X i,X j⟫ < 222001/1000000

-- The hypotheses actually used in sections 9.5.1 and 10.2.
def ShiftSeries (f : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, 0 < c 1 ∧ 0 < c 2 ∧ 0 < c 3 ∧ (∀ j, 4 ≤ j → 0 ≤ c j) ∧
    ∀ t : ℝ, -1 ≤ t → t < 1 → HasSum (fun j => c j * (1+t)^j) (f t)

def Theorem104 : Prop :=
  ∀ (f : ℝ → ℝ) (X : Points 7) (u : E), ShiftSeries f → Minimum (dot f) X →
    Mirror X u → (fixed X u).ncard = 1 → ∃ v, Perpendicular X u v

def reference7 : Points 7 :=
  let a := (1 + Real.sqrt 14) / 6
  let b := (2*a - 1) / 4
  let m := Real.sqrt (7/12)
  let r := Real.sqrt (1 - a^2)
  let z := Real.sqrt (1 - b^2 - m^2)
  ![xyz 1 0 0, xyz (-a) 0 r, xyz (-a) 0 (-r),
    xyz b m z, xyz b m (-z), xyz b (-m) z, xyz b (-m) (-z)]

def Paired (X : Points 7) (u : E) (σ : Equiv.Perm (Fin 7)) : Prop :=
  ∀ i, reflection u (X i) = X (σ i)

open scoped Topology in
def PairedStationary (f : ℝ → ℝ) (X : Points 7) (u : E) (σ : Equiv.Perm (Fin 7)) : Prop :=
  ∀ γ : ℝ → Points 7, γ 0 = X → DifferentiableAt ℝ γ 0 →
    (∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ t) ∧ Paired (γ t) u σ) →
    HasDerivAt (fun t => Energy (dot f) (γ t)) 0 0

def PairedMirrorLemma : Prop :=
  ∀ (f : ℝ → ℝ) (X : Points 7) (u : E) (σ : Equiv.Perm (Fin 7)),
    ShiftSeries f → Configuration X → Mirror X u → (fixed X u).ncard = 1 →
    Paired X u σ → PairedStationary f X u σ →
    Energy (dot f) X ≤ Energy (dot f) reference7 → ∃ v, Perpendicular X u v

def FiniteSound : Prop :=
  ∀ (n k : ℕ) (X : Points n), FiniteMinimum X k → Realizable X

def SingleMirrorGeometry : Prop :=
  ∀ (n : ℕ) (X : Points n) (sizes : List ℕ), Configuration X → HasType X Cs sizes →
    ∃ u, Mirror X u ∧ (fixed X u).ncard = sizes.count 1 ∧
      ∀ v, ¬ Perpendicular X u v

def EightGeometry : Prop :=
  (∀ X : Points 8, Configuration X → Eight X → HasHalfTurn X) ∧
  (∀ X : Points 8, Configuration X → HasHalfTurn X → ¬ Trivial X) ∧
  (∀ X : Points 8, Configuration X → FullIsC2v X → ¬ Trivial X ∧
    (Eight X → OrbitSizes X (FullGroup X) [4,2,2]))

end Sphere
