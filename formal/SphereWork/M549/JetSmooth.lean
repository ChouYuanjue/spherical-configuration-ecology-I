import SphereWork.M549.Normal

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Jet

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → Field3} {p : P}

def Smooth (f : P → Field3) (p : P) : Prop :=
  ContDiffAt ℝ ∞ (fun z : P × ℝ × ℝ × ℝ => f z.1 z.2.1 z.2.2.1 z.2.2.2) (p,0,0,0)

namespace Smooth
variable (h : Smooth f p)
include h

lemma smoothG : ContDiffAt ℝ ∞ (fun z : P × ℝ × ℝ => G (f z.1) z.2.1 z.2.2) (p,0,0) := by
  let H := fun a : P × ℝ => fun u => f a.1 u a.2 0
  have hh : ContDiffAt ℝ ∞ (Function.uncurry H) ((p,0),0) :=
    ContDiffAt.comp (f := fun z : (P × ℝ) × ℝ => (z.1.1,z.2,z.1.2,(0 : ℝ)))
      ((p,0),0) h (by fun_prop)
  exact (secondSlope_smooth hh).comp
    (f := fun z : P × ℝ × ℝ => ((z.1,z.2.2),z.2.1)) (p,0,0) (by fun_prop)

lemma smoothA : ContDiffAt ℝ ∞ (fun t => A (f t)) p :=
  h.smoothG.comp (f := fun t => (t,0,0)) p (by fun_prop)

lemma smoothU : ContDiffAt ℝ ∞ (fun z : P × ℝ => U (f z.1) z.2) (p,0) :=
  secondSlope_smooth (F := fun a => fun u => G (f a) u 0)
    (h.smoothG.comp (f := fun z : P × ℝ => (z.1,z.2,0)) (p,0) (by fun_prop))

lemma smoothV : ContDiffAt ℝ ∞ (fun z : P × ℝ × ℝ => V (f z.1) z.2.1 z.2.2) (p,0,0) := by
  let H := fun a : P × ℝ => G (f a.1) a.2
  have hh : ContDiffAt ℝ ∞ (Function.uncurry H) ((p,0),0) :=
    h.smoothG.comp (f := fun z : (P × ℝ) × ℝ => (z.1.1,z.1.2,z.2)) ((p,0),0) (by fun_prop)
  exact (secondSlope_smooth hh).comp
    (f := fun z : P × ℝ × ℝ => ((z.1,z.2.1),z.2.2)) (p,0,0) (by fun_prop)

lemma smoothD : Smooth (fun t => D (f t)) p := by
  let H := fun a : P × ℝ × ℝ => f a.1 a.2.1 a.2.2
  have hh : ContDiffAt ℝ ∞ (Function.uncurry H) ((p,0,0),0) :=
    ContDiffAt.comp (f := fun z : (P × ℝ × ℝ) × ℝ => (z.1.1,z.1.2.1,z.1.2.2,z.2))
      ((p,0,0),0) h (by fun_prop)
  exact (secondSlope_smooth hh).comp
    (f := fun z : P × ℝ × ℝ × ℝ => ((z.1,z.2.1,z.2.2.1),z.2.2.2)) (p,0,0,0) (by fun_prop)

lemma smoothC : ContDiffAt ℝ ∞ (fun z : P × ℝ × ℝ => C (f z.1) z.2.1 z.2.2) (p,0,0) := by
  let H := fun a : P × ℝ × ℝ => f a.1 a.2.1 a.2.2
  have hh : ContDiffAt ℝ ∞ (Function.uncurry H) ((p,0,0),0) :=
    ContDiffAt.comp (f := fun z : (P × ℝ × ℝ) × ℝ => (z.1.1,z.1.2.1,z.1.2.2,z.2))
      ((p,0,0),0) h (by fun_prop)
  let K := fun a : P × ℝ => fun u => B (f a.1) u a.2
  have k : ContDiffAt ℝ ∞ (Function.uncurry K) ((p,0),0) :=
    (partial_smooth hh).comp (f := fun z : (P × ℝ) × ℝ => ((z.1.1,z.2,z.1.2),0))
      ((p,0),0) (by fun_prop)
  let L := fun a : P × ℝ => fun v => dslope (K (a.1,v)) 0 a.2
  have l : ContDiffAt ℝ ∞ (Function.uncurry L) ((p,0),0) :=
    (slope_smooth k).comp (f := fun z : (P × ℝ) × ℝ => ((z.1.1,z.2),z.1.2))
      ((p,0),0) (by fun_prop)
  exact (slope_smooth l).comp
    (f := fun z : P × ℝ × ℝ => ((z.1,z.2.1),z.2.2)) (p,0,0) (by fun_prop)

end Smooth

end Jet

end Sphere.Proofs.M549Work
