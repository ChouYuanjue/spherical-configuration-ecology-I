import SphereWork.M549.Concentrate
import SphereWork.M549.Inverse

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! On the upper faces use the real slack as a coordinate. Coordinates
not on these faces, including W, are unchanged. -/

namespace Family
variable {ℓ : ℝ} (P : Family ℓ)

def rect (δ : ℝ) (z : Coord) : Coord :=
  (if P.p = 1 then 1 + scaledFace 2 δ z else z.1,
    if P.q = 1 then 1 + scaledFace 1 δ z else z.2.1,z.2.2)
def safe (y : Coord) : Prop := (P.p = 1 → y.1 ≤ 1) ∧ (P.q = 1 → y.2.1 ≤ 1)
def tight (y : Coord) : Prop := (P.p = 1 → y.1 = 1) ∧ (P.q = 1 → y.2.1 = 1)
def free (w : Coord) : Prop := (P.p = 1 → w.1 = 0) ∧ (P.q = 1 → w.2.1 = 0)

@[simp] lemma rect_zero : P.rect 0 = id := by
  funext z
  simp [rect,EdgeJet.at_zero]

lemma rect_smooth (z : Coord) :
    ContDiffAt ℝ ∞ (Function.uncurry P.rect) (0,z) := by
  unfold Function.uncurry rect
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ (by fun_prop))
  · by_cases h : P.p = 1
    · simp only [h,ite_true]
      exact contDiffAt_const.add (face_smooth 2 z)
    · simp only [ite_eq_right h]; fun_prop
  · by_cases h : P.q = 1
    · simp only [h,ite_true]
      exact contDiffAt_const.add (face_smooth 1 z)
    · simp only [ite_eq_right h]; fun_prop

lemma rect_tendsto :
    Tendsto (fun p : ℝ × Coord => (p.1,P.rect p.1 p.2)) (𝓝 (0,P.center)) (𝓝 (0,P.center)) := by
  have c : ContinuousAt (fun p : ℝ × Coord => (p.1,P.rect p.1 p.2)) (0,P.center) :=
    continuousAt_fst.prodMk (P.rect_smooth _).continuousAt
  simpa using c.tendsto

def inactive (δ : ℝ) (z : Coord) : Prop :=
  scaledFace 0 δ z < 0 ∧ scaledFace 3 δ z < 0 ∧
    (P.p ≠ 1 → scaledFace 2 δ z < 0) ∧ (P.q ≠ 1 → scaledFace 1 δ z < 0)

lemma inactive_near (h : P.strict) :
    ∀ᶠ p in 𝓝 ((0:ℝ),P.center), P.inactive p.1 p.2 := by
  have a (i) (v : scaledFace i 0 P.center < 0) :
      ∀ᶠ p in 𝓝 ((0:ℝ),P.center), scaledFace i p.1 p.2 < 0 :=
    (face_smooth i _).continuousAt.eventually_lt continuousAt_const v
  have b := P.center_oriented h
  have x := b.1.trans b.2
  have y := b.1
  refine (a 0 ?_).and ((a 3 ?_).and (Eventually.and ?_ ?_))
  · simp [EdgeJet.at_zero]; linarith
  · simp [EdgeJet.at_zero]; linarith
  · by_cases k : P.p = 1
    · exact Eventually.of_forall fun _ v => (v k).elim
    refine (a 2 ?_).mono fun _ hp _ => hp
    simp [EdgeJet.at_zero]
    nlinarith [(P.center_xy h).1,lt_of_le_of_ne (P.phase h).first.hi k]
  · by_cases k : P.q = 1
    · exact Eventually.of_forall fun _ v => (v k).elim
    refine (a 1 ?_).mono fun _ hp _ => hp
    simp [EdgeJet.at_zero]
    nlinarith [(P.center_xy h).2,lt_of_le_of_ne (P.phase h).second.hi k]

lemma safe_iff {δ : ℝ} {z : Coord} (hi : P.inactive δ z) :
    P.safe (P.rect δ z) ↔ admissible δ z := by
  constructor
  · intro b i
    fin_cases i
    · exact hi.1.le
    · by_cases k : P.q = 1
      · simpa [rect,k] using b.2 k
      · exact (hi.2.2.2 k).le
    · by_cases k : P.p = 1
      · simpa [rect,k] using b.1 k
      · exact (hi.2.2.1 k).le
    · exact hi.2.1.le
  · intro a
    exact ⟨fun k => by simpa [rect,k] using a 2,fun k => by simpa [rect,k] using a 1⟩

structure Chart where
  inv : ℝ → Coord → Coord
  smooth : ContDiffAt ℝ ∞ (Function.uncurry inv) (0,P.center)
  init : inv 0 P.center = P.center
  right : ∀ᶠ p in 𝓝 ((0:ℝ),P.center), P.rect p.1 (inv p.1 p.2) = p.2
  left : ∀ᶠ p in 𝓝 ((0:ℝ),P.center), inv p.1 (P.rect p.1 p.2) = p.2

lemma chart_exists : Nonempty P.Chart := by
  obtain ⟨g,h,a,b,c⟩ := param_inverse (P.rect_smooth P.center) P.rect_zero
  exact ⟨g,h,a,b,c⟩

namespace Chart
variable {P} (C : P.Chart)

def cost (δ : ℝ) (y : Coord) := P.cost δ (C.inv δ y)
def view (δ : ℝ) (y : Coord) := shapeAt δ (C.inv δ y)

lemma tendsto :
    Tendsto (fun p : ℝ × Coord => (p.1,C.inv p.1 p.2)) (𝓝 (0,P.center)) (𝓝 (0,P.center)) := by
  have c : ContinuousAt (fun p : ℝ × Coord => (p.1,C.inv p.1 p.2)) (0,P.center) :=
    continuousAt_fst.prodMk C.smooth.continuousAt
  simpa [C.init] using c.tendsto

lemma cost_smooth : ContDiffAt ℝ ∞ (Function.uncurry C.cost) (0,P.center) := by
  have c := P.cost_smooth P.center
  rw [← show ((0:ℝ),C.inv 0 P.center) = (0,P.center) by rw [C.init]] at c
  exact c.comp (f := fun p : ℝ × Coord => (p.1,C.inv p.1 p.2)) (0,P.center)
    (contDiffAt_fst.prodMk C.smooth)

lemma cost_zero : C.cost 0 =ᶠ[𝓝 P.center] P.limitCost := by
  have t : Tendsto (fun y => ((0:ℝ),y)) (𝓝 P.center) (𝓝 (0,P.center)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [t.eventually C.right] with y hy
  simpa [cost,show C.inv 0 y = y by simpa using hy] using P.cost_zero y

end Chart
end Family

end Sphere.Proofs.M549Work
