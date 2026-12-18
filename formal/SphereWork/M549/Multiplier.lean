import SphereWork.M549.WeightLimits
import SphereWork.M549.Optimal

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

def splitScale (δ : ℝ) := eightL^4 * δ^3 / (2*(1+eightK))

lemma split_positive {δ : ℝ} (h : 0 < δ) : 0 < splitScale δ := by
  have a := K_pos
  have b := L_pos
  unfold splitScale
  positivity

lemma split_exact (δ : ℝ) : 2 * splitScale δ * factor δ = radius δ ^ 4 := by
  have a := K_pos
  unfold splitScale factor radius
  field_simp

namespace Family.Chart
open Contact
variable {ℓ : ℝ} {P : Family ℓ} (C : P.Chart) (R : Dual)

def mx (δ : ℝ) (z : Coord) := splitScale δ * C.lambdaX δ z
def my (δ : ℝ) (z : Coord) := splitScale δ * C.lambdaY δ z
def beta (δ : ℝ) (z : Coord) := R.beta (P.g δ) (C.mx δ z) (C.my δ z) (C.view δ z)
def weights (δ : ℝ) (z : Coord) := R.weights (P.g δ) (C.mx δ z) (C.my δ z) (C.view δ z)

lemma state_limit :
    Tendsto (fun p : ℝ × Coord => (p.1,C.view p.1 p.2,C.mx p.1 p.2,C.my p.1 p.2))
      (𝓝 (0,P.center)) (𝓝 initialState) := by
  have s : ContinuousAt (fun p : ℝ × Coord => splitScale p.1) (0,P.center) := by
    unfold splitScale
    fun_prop
  have x : ContinuousAt (fun p : ℝ × Coord => C.lambdaX p.1 p.2) (0,P.center) := by
    unfold lambdaX xweight
    split_ifs
    · exact (C.first_cont eX).neg
    · exact continuousAt_const
  have y : ContinuousAt (fun p : ℝ × Coord => C.lambdaY p.1 p.2) (0,P.center) := by
    unfold lambdaY yweight
    split_ifs
    · exact (C.first_cont eY).neg
    · exact continuousAt_const
  have u : Tendsto (fun p : ℝ × Coord => (C.mx p.1 p.2,C.my p.1 p.2))
      (𝓝 (0,P.center)) (𝓝 (0,0)) := by
    simpa [mx,my,splitScale] using ((s.mul x).prodMk (s.mul y)).tendsto
  exact (continuous_fst.tendsto ((0:ℝ),P.center)).prodMk_nhds
    (C.view_tendsto.prodMk_nhds u)

lemma stable_weights (h519 : M519) (h535 : M535) :
    ∀ᶠ p in 𝓝 ((0:ℝ),P.center), R.validAt (C.view p.1 p.2) ∧
      (∀ j, 0 < C.beta R p.1 p.2 j) ∧
      OddPositive (P.g p.1) (C.weights R p.1 p.2) (C.view p.1 p.2) := by
  filter_upwards [C.view_tendsto.eventually R.valid,C.view_regular,
    C.state_limit.eventually (beta_and_odd P R h519 h535)] with p r hp h
  exact ⟨r hp.1.2,h⟩

lemma mx_active {δ : ℝ} (d : 0 < δ) {z : Coord} (c : C.Critical δ z) :
    (P.p = 1 → 0 < C.mx δ z) ∧ (P.p ≠ 1 → C.mx δ z = 0 ∧ C.lambdaX δ z = 0) := by
  constructor
  · intro a
    apply mul_pos (M549Work.split_positive d)
    simpa [lambdaX,xweight,a] using c.downX a
  · intro a
    simp [mx,lambdaX,xweight,a]

lemma my_active {δ : ℝ} (d : 0 < δ) {z : Coord} (c : C.Critical δ z) :
    (P.q = 1 → 0 < C.my δ z) ∧ (P.q ≠ 1 → C.my δ z = 0 ∧ C.lambdaY δ z = 0) := by
  constructor
  · intro a
    apply mul_pos (M549Work.split_positive d)
    simpa [lambdaY,yweight,a] using c.downY a
  · intro a
    simp [my,lambdaY,yweight,a]

end Family.Chart

end Sphere.Proofs.M549Work
