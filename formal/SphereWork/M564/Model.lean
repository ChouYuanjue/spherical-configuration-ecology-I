import SphereWork.M564.Curvature
import SphereWork.M564.Limits
import SphereWork.M564.Spectrum

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open MeasureTheory


variable {μ : Measure ℝ} {ε : ℝ} {X : Points 8}

lemma spectrum (h201 : M201) (h : PosMeasure μ) : Spectrum (Laplace μ) :=
  (h201 _).mpr ⟨μ,0,h,fun _ _ => (zero_add _).symm⟩

lemma laplace_min (h201 : M201) (h204 : M204) (h : PosMeasure μ) :
    ∃ X : Points 8, Minimum (dot (Laplace μ)) X :=
  (h204 8 (Or.inr rfl)).2.2 _ (spectrum h201 h)

lemma energy_reg {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Iio 1)) (cx : Configuration X) :
    ContDiffAt ℝ 2 (fun Y : Points 8 => Energy (dot f) Y) X := by
  have a (i : Fin 8) : ContDiff ℝ 2 (fun Y : Points 8 => Y i) := by fun_prop
  unfold Energy dot
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j hj => ?_
  have hlt : ⟪X i,X j⟫ < 1 := by
    have ne := cx.1.ne (Finset.mem_filter.mp hj).2.ne
    have p := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    rw [norm_sub_sq_real,cx.2,cx.2] at p
    linarith
  exact (hf.contDiffAt (Iio_mem_nhds hlt)).comp X ((a i).inner ℝ (a j)).contDiffAt

lemma soft_reg (h201 : M201) (h : PosMeasure μ) (cx : Configuration X) :
    ContDiffAt ℝ 2 (softRemainder μ) X := by
  have r := energy_reg (spectrum_reg (spectrum h201 h)) cx
  unfold softRemainder
  refine (r.sub ?_).div_const _
  exact ContDiffAt.sum fun j _ => contDiffAt_const.mul (moment_reg j).contDiffAt

def D (μ : Measure ℝ) : Vec 8 :=
  weights (atomMoment μ 1 / atomMoment μ 4) (atomMoment μ 2 / atomMoment μ 4)

def lower (μ : Measure ℝ) := atomMoment μ 3 / atomMoment μ 4

def offset (μ : Measure ℝ) := atomMoment μ 0 * moment B 0 - 4 * atomMoment μ 1 +
  (32/3 - 4) * atomMoment μ 2 - 4 * atomMoment μ 3

namespace Coords

variable (C : Coords)

def rest (μ : Measure ℝ) (z : Z) := C.P z + softRemainder μ (C.pts z)

def F (μ : Measure ℝ) := momentPenalty (D μ) (lower μ) C.T (C.rest μ)

lemma rest_near (h201 : M201) :
    ∀ᶠ z in 𝓝 (0:Z), ∀ μ, PosMeasure μ → ContDiffAt ℝ 2 (C.rest μ) z := by
  filter_upwards [C.P_reg.eventually (by decide),C.pts_reg.eventually (by decide),C.config]
    with z p w cz
  exact fun _ h => p.add ((soft_reg h201 h cz).comp z w)

lemma F_near (h201 : M201) :
    ∀ᶠ z in 𝓝 (0:Z), ∀ μ, PosMeasure μ → ContDiffAt ℝ 2 (C.F μ) z := by
  filter_upwards [C.rest_near h201,C.T_reg.eventually (by decide)] with z r t
  intro μ h
  have a : ContDiffAt ℝ 2 (fun x : Z => ∑ i, D μ i * x.1 i ^ 2) z := by fun_prop
  have b : ContDiffAt ℝ 2 (fun x : Z => ∑ i, (C.T x i)^2) z := by
    have c : ContDiff ℝ 2 (fun w : Third => ∑ i, (w i)^2) := by fun_prop
    exact c.contDiffAt.comp z t
  exact ((a.div_const _).add ((contDiffAt_const.mul b).div_const _)).add (r _ h)

lemma energy_eq :
    ∀ᶠ z in 𝓝 (0:Z), ∀ μ, 0 < atomMoment μ 4 →
      Energy (dot (Laplace μ)) (C.pts z) = atomMoment μ 4 * C.F μ z + offset μ := by
  filter_upwards [C.strong_eq] with z e
  intro μ h
  have a := strong_sq (C.unit z) (atomMoment μ 1 / atomMoment μ 4)
    (atomMoment μ 2 / atomMoment μ 4)
  rw [e] at a
  unfold F momentPenalty rest T P D lower softRemainder offset
  rw [a,third_sq (C.unit z),Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,
    zeroth (C.pts z)]
  field_simp
  ring

end Coords

end Sphere.Proofs.M564Work
