import SphereWork.M549.Division
import SphereWork.M549.Equal
import SphereWork.M549.Sym
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! An exact weighted expansion. Independent divided differences in u and v
separate the quartic terms, while the linear twist coefficient vanishes
on both axes. This works for every potential, without a limiting process. -/

abbrev Field3 := ℝ → ℝ → ℝ → ℝ
def halfFn (f : ℝ → ℝ) (M : ℝ) : Field3 :=
  fun u v ψ => Energy (dot f) (inHalf M u v ψ)

namespace Jet

structure Sym (h : Field3) : Prop where
  swap : ∀ u v ψ, h v u ψ = h u v ψ
  refl : ∀ u v ψ, h u (-v) (-ψ) = h u v ψ

theorem symm (f : ℝ → ℝ) (M : ℝ) : Sym (halfFn f M) :=
  ⟨fun u v ψ => energy_shape f (shape_swap M u v ψ),
   fun u v ψ => energy_shape f (shape_refl M u v ψ)⟩

variable {h : Field3}

def G (h : Field3) (u v : ℝ) := secondSlope (fun x => h x v 0) u
def A (h : Field3) := G h 0 0
def U (h : Field3) := secondSlope (fun x => G h x 0)
def V (h : Field3) (u : ℝ) := secondSlope (G h u)
def B (h : Field3) (u v : ℝ) := deriv (h u v) 0
def C (h : Field3) (u : ℝ) := dslope (fun y => dslope (fun x => B h x y) 0 u) 0
def D (h : Field3) (u v : ℝ) := secondSlope (h u v)

lemma Sym.even_right (s : Sym h) (u v : ℝ) : h u (-v) 0 = h u v 0 := by
  simpa using s.refl u v 0

lemma Sym.even_left (s : Sym h) (u v : ℝ) : h (-u) v 0 = h u v 0 := by
  rw [s.swap v (-u),s.even_right,s.swap]

lemma Sym.univariate (s : Sym h) (u : ℝ) :
    h u 0 0 = h 0 0 0 + u^2 * (A h + u^2 * U h u) := by
  have e (x : ℝ) : G h (-x) 0 = G h x 0 :=
    second_even (f := fun t => h t 0 0) (fun t => s.even_left t 0) x
  rw [show h u 0 0 = h 0 0 0 + u^2 * G h u 0 from
    even_second (f := fun t => h t 0 0) (fun t => s.even_left t 0) u,
    even_second (f := fun t => G h t 0) e u]
  rfl

lemma Sym.axes (s : Sym h) (u v : ℝ) :
    h u v 0 = h 0 0 0 + A h * (u^2 + v^2) + u^4 * U h u + v^4 * U h v +
      u^2 * v^2 * V h u v := by
  have uv : h u v 0 = h 0 v 0 + u^2 * G h u v :=
    even_second (f := fun t => h t v 0) (fun t => s.even_left t v) u
  have ev (y : ℝ) : G h u (-y) = G h u y := by
    simp only [G,s.even_right]
  have guv : G h u v = G h u 0 + v^2 * V h u v := even_second ev v
  have gu0 : G h u 0 = A h + u^2 * U h u :=
    even_second (f := fun t => G h t 0)
      (second_even (f := fun t => h t 0 0) (fun t => s.even_left t 0)) u
  rw [uv,s.swap v 0,s.univariate,guv,gu0]
  ring

lemma Sym.twist (s : Sym h) (u v : ℝ) : B h u v = u * v * C h u v := by
  have e (a : ℝ) : B h a 0 = 0 :=
    even_deriv_zero (fun t => by simpa using s.refl a 0 t)
  have e' (a : ℝ) : B h 0 a = 0 := by
    unfold B
    rw [show h 0 a = h a 0 from funext (s.swap a 0)]
    exact e a
  unfold C
  rw [mul_assoc,slope_identity,mul_sub,slope_identity,slope_identity,e',e',e]
  ring

theorem Sym.expansion (s : Sym h) (u v ψ : ℝ) :
    h u v ψ = h 0 0 0 + A h * (u^2 + v^2) + u^4 * U h u + v^4 * U h v +
      u^2*v^2*V h u v + u*v*ψ*C h u v + ψ^2 * D h u v ψ := by
  rw [slope2_identity (h u v) ψ,s.axes,show deriv (h u v) 0 = _ from s.twist u v,D]
  ring

end Jet

end Sphere.Proofs.M549Work
