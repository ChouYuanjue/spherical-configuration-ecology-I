import SphereStatements
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Shared mathematical vocabulary. No numerical certificate is imported. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators
open MeasureTheory
namespace Sphere.Tasks
variable {n : ℕ}

def UnitPoints (X : Points n) : Prop := ∀ i, ‖X i‖ = 1
def FullRank (X : Points n) : Prop := Submodule.span ℝ (Set.range X) = ⊤
def Centered (X : Points n) : Prop := (∑ i, X i) = 0
def IsDesign2 (X : Points n) : Prop :=
  Centered X ∧ ∀ a b : Fin 3, (∑ i, X i a * X i b) = if a = b then (n : ℝ)/3 else 0
def frameError (X : Points n) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ((∑ i, X i a * X i b) - (if a = b then (n : ℝ)/3 else 0))^2
def MaxLe (X : Points n) (q : ℝ) : Prop := ∀ i j, i < j → ⟪X i,X j⟫ ≤ q
def MaxLt (X : Points n) (q : ℝ) : Prop := ∀ i j, i < j → ⟪X i,X j⟫ < q
def MaxEq (X : Points n) (q : ℝ) : Prop := MaxLe X q ∧ q ∈ InnerValues X
def maxDot (X : Points n) : ℝ := sSup (InnerValues X)
def moment (X : Points n) (k : ℕ) : ℝ := Energy (dot (fun t => t^k)) X
def shiftSum (X : Points n) (k : ℕ) : ℝ := Energy (dot (fun t => (1+t)^k)) X

def expPot (s t : ℝ) : ℝ := Real.exp (s*t)
def Spectrum (f : ℝ → ℝ) : Prop :=
  ∃ V : ℝ → ℝ, Admissible V ∧ ∃ c : ℝ, ∀ t : ℝ, t < 1 → f t = V (2-2*t) + c
def FiniteSpectrum (f : ℝ → ℝ) (k : ℕ) : Prop :=
  0 < k ∧ ∃ (w lam : Fin k → ℝ) (c : ℝ),
    (∀ j, 0 < w j ∧ 0 < lam j) ∧
    ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t
def UniqueMin (f : ℝ → ℝ) (X : Points n) : Prop :=
  Minimum (dot f) X ∧ ∀ Y : Points n, Minimum (dot f) Y → shape Y = shape X

def Tangent (X v : Points n) : Prop := ∀ i, ⟪X i,v i⟫ = 0
def Rotational (X v : Points n) : Prop :=
  ∃ A : E →ₗ[ℝ] E, (∀ x y : E, ⟪A x,y⟫ + ⟪x,A y⟫ = 0) ∧ ∀ i, v i = A (X i)
def edgeD (X v : Points n) (i j : Fin n) : ℝ := ⟪v i,X j⟫ + ⟪X i,v j⟫
def firstVar (f : ℝ → ℝ) (X v : Points n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    deriv f ⟪X i,X j⟫ * edgeD X v i j
def secondVar (f : ℝ → ℝ) (X v : Points n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (iteratedDeriv 2 f ⟪X i,X j⟫ * (edgeD X v i j)^2 +
    deriv f ⟪X i,X j⟫ * (2 * ⟪v i,v j⟫ - ⟪X i,X j⟫ * (‖v i‖^2 + ‖v j‖^2)))
def Stationary (f : ℝ → ℝ) (X : Points n) : Prop :=
  ∀ v, Tangent X v → firstVar f X v = 0
def Nondegenerate (f : ℝ → ℝ) (X : Points n) : Prop :=
  ∀ v, Tangent X v → ¬ Rotational X v → 0 < secondVar f X v
open Classical in
def groupedD (X v : Points n) (t : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j ∧ ⟪X i,X j⟫ = t), edgeD X v i j
def EdgeRank (X : Points n) (r : ℕ) : Prop :=
  ∃ v : Fin r → Points n, (∀ i, Tangent X (v i)) ∧ LinearIndependent ℝ (fun i => groupedD X (v i))

def OpenPart (n : ℕ) (G : Set (E → E)) (sizes : List ℕ) (d : ℕ) : Prop :=
  let T := Shapes (fun X : Points n => HasType X G sizes)
  ∃ U : Set (ShapeSpace n), IsOpen U ∧ (U ∩ T).Nonempty ∧ dimH (U ∩ T) = d ∧
    ∀ X : Points n, Configuration X → HasType X G sizes → shape X ∈ U → FiniteRealizable X
def UpperDim (n : ℕ) (G : Set (E → E)) (sizes : List ℕ) (d : ℕ) : Prop :=
  dimH (Shapes (fun X : Points n => HasType X G sizes)) ≤ d

def polar (z a : ℝ) : E :=
  xyz (Real.sqrt (1-z^2) * Real.cos a) (Real.sqrt (1-z^2) * Real.sin a) z
def antiprism (h : ℝ) : Points 8 := fun i =>
  if i.val < 4 then polar (Real.sqrt h) (i.val * (Real.pi/2))
  else polar (-Real.sqrt h) (((i.val-4 : ℕ) : ℝ) * (Real.pi/2) + Real.pi/4)
def bipyramid : Points 7 := fun i =>
  if i.val = 0 then xyz 0 0 1 else if i.val = 1 then xyz 0 0 (-1)
  else polar 0 (((i.val-2 : ℕ) : ℝ) * (2*Real.pi/5))

end Sphere.Tasks
