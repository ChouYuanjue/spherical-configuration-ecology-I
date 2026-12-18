import SphereWork.M584.Tail
import SphereWork.M584.Circle
import SphereWork.M584.Move

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {f g : ℝ → ℝ}

/-- The variable h is the reciprocal of the third coefficient parameter. -/
def smoothPart (f g : ℝ → ℝ) (h t : ℝ) := f t + h*t^2 * g (h^2*t)

def addLine (f : ℝ → ℝ) (D t : ℝ) := f t + D*t

def adjusted (f g : ℝ → ℝ) (D h : ℝ) := addLine (smoothPart f g h) D

def third (f : ℝ → ℝ) (B t : ℝ) :=
  f t + (B/(1/B^2)) * Real.exp ((1/B^2)*t)

@[simp] lemma smooth_zero (f g : ℝ → ℝ) : smoothPart f g 0 = f := by
  funext t; simp [smoothPart]

@[simp] lemma adjusted_zero (f g : ℝ → ℝ) (D : ℝ) : adjusted f g D 0 = addLine f D := by
  simp [adjusted]

lemma adjusted_reg (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (D : ℝ) :
    ContDiff ℝ 3 (Function.uncurry (adjusted f g D)) := by
  unfold Function.uncurry adjusted addLine smoothPart
  fun_prop

lemma smooth_reg (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (h : ℝ) :
    ContDiff ℝ 3 (smoothPart f g h) := by
  unfold smoothPart
  fun_prop

lemma third_reg (hf : ContDiff ℝ 3 f) (B : ℝ) : ContDiff ℝ 3 (third f B) := by
  unfold third
  fun_prop

lemma scalar_identity (eg : ∀ t : ℝ, Real.exp t - (1+t) = t^2 * g t)
    {B : ℝ} (b : 0 < B) (t : ℝ) :
    third f B t = addLine (smoothPart f g B⁻¹) B t + B/(1/B^2) := by
  have ex := sub_eq_iff_eq_add.mp (eg ((1/B^2)*t))
  unfold third addLine smoothPart
  rw [ex,inv_pow,one_div]
  field_simp
  ring

lemma line_energy (h122 : M122) (f : ℝ → ℝ) (D : ℝ) {Y : Points n}
    (hu : UnitPoints Y) :
    Energy (dot (addLine f D)) Y =
      Energy (dot f) Y + D * ((‖∑ i, Y i‖^2 - n) / 2) := by
  have e : (‖∑ i, Y i‖^2 - n) / 2 = moment Y 1 := by
    linarith [(h122 n Y hu).1]
  rw [e]
  simp only [Energy,dot,addLine,moment,pow_one,Finset.sum_add_distrib,Finset.mul_sum]

/-- Use the same offset at both competitors, including configurations with collisions. -/
lemma energy_gap (h122 : M122) (eg : ∀ t : ℝ, Real.exp t - (1+t) = t^2 * g t)
    {B : ℝ} (b : 0 < B) (D : ℝ) {X Y : Points n}
    (cx : UnitPoints X) (cy : UnitPoints Y) (sx : Centered X) :
    Energy (dot (third f B)) Y - Energy (dot (third f B)) X =
      Energy (dot (adjusted f g D B⁻¹)) Y - Energy (dot (adjusted f g D B⁻¹)) X +
        (B-D) * ‖∑ i, Y i‖^2 / 2 := by
  have e (Z : Points n) : Energy (dot (third f B)) Z =
      Energy (dot (addLine (smoothPart f g B⁻¹) B)) Z +
        ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), B/(1/B^2) := by
    simp only [Energy,dot,scalar_identity eg b,Finset.sum_add_distrib]
  unfold adjusted
  rw [e,e,line_energy h122 _ B cy,line_energy h122 _ B cx,
    line_energy h122 _ D cy,line_energy h122 _ D cx,show (∑ i, X i) = 0 from sx,norm_zero]
  ring

lemma energy_cont (hf : Continuous f) :
    Continuous (fun X : Points n => Energy (dot f) X) := by
  unfold Energy dot
  fun_prop

lemma joint_energy (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (D : ℝ) :
    ContDiff ℝ 3 (fun p : ℝ × Points n => Energy (dot (adjusted f g D p.1)) p.2) := by
  unfold Energy dot
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have ev (i : Fin n) : ContDiff ℝ 3 (fun p : ℝ × Points n => p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin n => E) i).comp contDiff_snd
  have c := (ev i).inner ℝ (ev j)
  have a : ContDiff ℝ 3 (fun p : ℝ × Points n => p.1) := contDiff_fst
  exact ((hf.comp c).add ((a.mul (c.pow 2)).mul
    (hg.comp ((a.pow 2).mul c)))).add (contDiff_const.mul c)

end Sphere.Proofs.M584Work
