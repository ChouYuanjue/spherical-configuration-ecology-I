import SphereWork.M324.Weight
import SphereWork.M324.Digits

noncomputable section
namespace Sphere.Proofs.M324Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/- A term represents an integer multiple of three linear forms. We multiply
the three packed integers instead of enumerating all entries of the tensor.
Only the data and integer operations in the check are reduced by the kernel. -/

abbrev Row := Var → ℤ

def dot (x : Var → ℝ) (a : Row) : ℝ :=
  ((List.finRange 15).map fun i => (a i : ℝ) * x i).sum

def rowCode (a : Row) : ℤ :=
  ((List.finRange 15).map fun i => a i * ((Coeffs.radix ^ wt i : ℕ) : ℤ)).sum

def rowMass (a : Row) : ℕ :=
  ((List.finRange 15).map fun i => (a i).natAbs).sum

structure Term where
  factor : ℤ
  a : Row
  b : Row
  c : Row

def Term.val (x : Var → ℝ) (t : Term) : ℝ :=
  (t.factor : ℝ) * dot x t.a * dot x t.b * dot x t.c

def Term.code (t : Term) : ℤ :=
  t.factor * rowCode t.a * rowCode t.b * rowCode t.c

def Term.cost (t : Term) : ℕ :=
  t.factor.natAbs * rowMass t.a * rowMass t.b * rowMass t.c

def Term.coeffs (t : Term) : Coeffs :=
  (List.finRange 15).flatMap fun i =>
    (List.finRange 15).flatMap fun j =>
      (List.finRange 15).map fun k =>
        (wt i + wt j + wt k, t.factor * t.a i * t.b j * t.c k)

lemma flat_sum {A B C : Type} [AddMonoid C] (l : List A) (f : A → List B) (g : B → C) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma expand_three {R : Type} [CommSemiring R] (f g h : Var → R)
    (r : R) (F : Var → Var → Var → R)
    (hF : ∀ i j k, F i j k = r * f i * g j * h k) :
    ((List.finRange 15).map fun i =>
      ((List.finRange 15).map fun j =>
        ((List.finRange 15).map fun k => F i j k).sum).sum).sum =
      r * ((List.finRange 15).map f).sum *
        ((List.finRange 15).map g).sum * ((List.finRange 15).map h).sum := by
  simp only [hF, List.sum_map_mul_left, List.sum_map_mul_right]

theorem Term.pack_coeffs (t : Term) : Coeffs.pack t.coeffs = t.code := by
  simp only [Coeffs.pack, Term.coeffs, flat_sum, List.map_map, Function.comp_def, Term.code, rowCode]
  apply expand_three
  intro i j k
  simp only [pow_add, Nat.cast_mul]
  ring

theorem Term.mass_coeffs (t : Term) : Coeffs.mass t.coeffs = t.cost := by
  simp only [Coeffs.mass, Term.coeffs, flat_sum, List.map_map, Function.comp_def, Term.cost, rowMass]
  apply expand_three
  intro i j k
  simp only [Int.natAbs_mul]

theorem Term.apply_coeffs (t : Term) (x : Var → ℝ) :
    Coeffs.apply (lookup x) t.coeffs = t.val x := by
  simp only [Coeffs.apply, Term.coeffs, flat_sum, List.map_map, Function.comp_def, Term.val, dot]
  apply expand_three
  intro i j k
  rw [lookup_triple]
  push_cast
  ring

abbrev Cubic := List Term
namespace Cubic

def val (x : Var → ℝ) (p : Cubic) : ℝ := (p.map (Term.val x)).sum
def code (p : Cubic) : ℤ := (p.map Term.code).sum
def cost (p : Cubic) : ℕ := (p.map Term.cost).sum

theorem verify (p : Cubic) (r : Coeffs) (limit : ℕ)
    (hcost : cost p + Coeffs.mass r < Coeffs.radix)
    (hcode : code p = Coeffs.pack r)
    (hres : Coeffs.mass r ≤ limit)
    (x : Var → ℝ) (hx : ∀ i, |x i| ≤ 1) : val x p ≤ (limit : ℝ) := by
  let q := p.flatMap Term.coeffs
  have hp : Coeffs.pack q = code p := by
    simp only [q, Coeffs.pack, flat_sum, code]
    exact congrArg List.sum (congrArg (fun f : Term → ℤ => p.map f) (funext fun t => t.pack_coeffs))
  have hm : Coeffs.mass q = cost p := by
    simp only [q, Coeffs.mass, flat_sum, cost]
    exact congrArg List.sum (congrArg (fun f : Term → ℕ => p.map f) (funext fun t => t.mass_coeffs))
  have hv : Coeffs.apply (lookup x) q = val x p := by
    simp only [q, Coeffs.apply, flat_sum, val]
    exact congrArg List.sum (congrArg (fun f : Term → ℝ => p.map f) (funext fun t => t.apply_coeffs x))
  rw [← hv, Coeffs.cancel q r (by rwa [hm]) (hp.trans hcode)]
  exact (le_abs_self _).trans ((Coeffs.bound _ (lookup_bound x hx) _).trans
    (Nat.cast_le.mpr hres))

end Cubic

end Sphere.Proofs.M324Work
