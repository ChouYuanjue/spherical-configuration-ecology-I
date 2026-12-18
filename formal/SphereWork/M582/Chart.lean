import SphereWork.M582.Calculus
import SphereWork.M582.Action

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n d : ℕ} {X : Points n} {f : ℝ → ℝ}

def chart {X : Points n} (e : Vec d ≃L[ℝ] sectionSpace X) (x : Vec d) :=
  sliceMap X (e x)

variable (e : Vec d ≃L[ℝ] sectionSpace X)

lemma chart_reg (cx : Configuration X) : ContDiff ℝ 3 (chart e) :=
  (slice_smooth cx).comp e.contDiff

@[simp] lemma chart_zero : chart e 0 = X := by rw [chart,map_zero,slice_zero]

lemma chart_line (v : Vec d) (t : ℝ) :
    chart e (t • v) = sphericalPath X (e v).val t := by
  rw [chart,map_smul,slice_line]

lemma chart_unit (cx : Configuration X) (v) : UnitPoints (chart e v) :=
  unit_slice cx (show normalSlice X (e v).val from (e v).property).1

lemma chart_d (cx : Configuration X) (v : Vec d) :
    fderiv ℝ (chart e) 0 v = (e v).val := by
  have h : HasFDerivAt (sliceMap X) (sectionSpace X).subtypeL (e 0) := by
    rw [map_zero]; exact (slice_strict cx).hasFDerivAt
  have a : HasFDerivAt (chart e) ((sectionSpace X).subtypeL.comp e.toContinuousLinearMap) 0 :=
    h.comp 0 e.hasFDerivAt
  rw [a.fderiv]; rfl

lemma sphere_zero (X v : Points n) : sphericalPath X v 0 = X :=
  funext fun i => Circle.p_zero X v i

lemma sphere_deriv (X v : Points n) : HasDerivAt (sphericalPath X v) v 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [Circle.q_zero] using Circle.hasDerivAt_sphericalPath_apply X v i 0

lemma sphere_reg (X v : Points n) : ContDiff ℝ 2 (sphericalPath X v) := by
  apply contDiff_pi.mpr
  intro i
  unfold sphericalPath
  fun_prop

lemma balance_d (sx : Centered X) (v : Points n) (i : Fin n) :
    HasDerivAt (fun t => balance (sphericalPath X v t) i) ⟪X i,∑ j, v j⟫ 0 := by
  have d := hasDerivAt_pi.mp (sphere_deriv X v)
  have s : HasDerivAt (fun t => ∑ j, sphericalPath X v t j) (∑ j, v j) 0 :=
    HasDerivAt.fun_sum (fun j _ => d j)
  simpa only [balance,sphere_zero,show (∑ j, X j) = 0 from sx,inner_zero_right,add_zero]
    using (d i).inner ℝ s

def indexRow (e : Vec d ≃L[ℝ] sectionSpace X) (q : ℝ) (i : Row n) (v : Vec d) :=
  row q i (chart e v)

def localRow (e : Vec d ≃L[ℝ] sectionSpace X) (q : ℝ) (i : Fin (Fintype.card (Row n))) :=
  indexRow e q ((Fintype.equivFin _).symm i)

def base (e : Vec d ≃L[ℝ] sectionSpace X) (f : ℝ → ℝ) (v : Vec d) :=
  Energy (dot f) (chart e v)

lemma index_reg (cx : Configuration X) (q) (i : Row n) : ContDiff ℝ 3 (indexRow e q i) :=
  (row_smooth q i).comp (chart_reg e cx)

lemma base_reg (cx : Configuration X) (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 3 (base e f) := by
  have a := (base_smooth (n := n) hf).comp (chart_reg e cx)
  simp only [Function.comp_def] at a
  exact a

lemma row_line (cx : Configuration X) (q) (i : Row n) (v : Vec d) :
    HasDerivAt (fun t => row q i (sphericalPath X (e v).val t))
      (fderiv ℝ (indexRow e q i) 0 v) 0 := by
  simpa only [indexRow,chart_line] using
    line_zero ((index_reg e cx q i).of_le (by decide)) v

lemma edge_d (cx : Configuration X) (q) (i j : Fin n) (h : i < j) (v : Vec d) :
    fderiv ℝ (indexRow e q (.inl (i,j))) 0 v = edgeD X (e v).val i j := by
  apply (row_line e cx q (.inl (i,j)) v).unique
  simp only [row,ite_eq_left h]
  have a := (Circle.hasDerivAt_g X (e v).val i j 0).sub_const q
  rwa [Circle.g'_zero] at a

lemma sum_d (cx : Configuration X) (sx : Centered X) (q) (i : Fin n) (v : Vec d) :
    fderiv ℝ (indexRow e q (.inr (.inl i))) 0 v = ⟪X i,∑ j, (e v).val j⟫ ∧
    fderiv ℝ (indexRow e q (.inr (.inr i))) 0 v = -⟪X i,∑ j, (e v).val j⟫ := by
  have a := balance_d sx (e v).val i
  exact ⟨(row_line e cx q _ v).unique a,(row_line e cx q _ v).unique a.neg⟩

end Sphere.Proofs.M582Work
