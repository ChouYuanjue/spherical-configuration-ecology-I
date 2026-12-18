import SphereWork.M582.Chart
import SphereWork.M582.Locate

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {d : ℕ} {X : Points 8} {f : ℝ → ℝ} {q H : ℝ}
  (e : Vec d ≃L[ℝ] sectionSpace X)

lemma ball_of_lowest (cx : Configuration X)
    {v : sectionSpace X} {r : ℝ} (small : ‖e.symm v‖ < r)
    (m : Lowest (aug f q H) (sliceMap X v)) :
    minimizesBall (aug f q H ∘ chart e) r (e.symm v) := by
  refine ⟨small.le,fun u _ => ?_⟩
  have h := m.2 _ (chart_unit e cx u)
  simpa only [Function.comp_apply,chart,e.apply_symm_apply] using h

lemma move_lowest (f : ℝ → ℝ) (q H : ℝ) {Y Z : Points 8}
    (m : Lowest (aug f q H) Y) (c : UnitPoints Z) (eq : shape Z = shape Y) :
    Lowest (aug f q H) Z :=
  ⟨c,fun A a => (aug_shape f q H eq).trans_le (m.2 A a)⟩

/-- Shrink the ambient normal coordinate first. All group translates have
the same norm there, even when the chosen coordinates on Vec d are not
isometric. -/
lemma capture (cx : Configuration X) {r s δ : ℝ}
    (size : ∀ v : sectionSpace X, ‖v‖ < s → ‖e.symm v‖ < r)
    (rep : ∀ Y : Points 8, Configuration Y → dist (shape X) (shape Y) < δ →
      ∃ v : sectionSpace X, ‖v‖ < s ∧ shape Y = shape (sliceMap X v))
    (allMin : ∀ Y : Points 8, Lowest (aug f q H) Y →
      Configuration Y ∧ dist (shape X) (shape Y) < δ)
    (ex : ∃ Y : Points 8, Lowest (aug f q H) Y)
    {x : Vec d} (unique : ∀ z, minimizesBall (aug f q H ∘ chart e) r z → z = x) :
    ‖(e x : sectionSpace X)‖ < s ∧ Lowest (aug f q H) (chart e x) ∧
    (∀ Y : Points 8, Lowest (aug f q H) Y → shape Y = shape (chart e x)) ∧
    fixedSlice X (e x).val := by
  have lift (Y : Points 8) (m : Lowest (aug f q H) Y) :
      ‖(e x : sectionSpace X)‖ < s ∧ shape Y = shape (chart e x) := by
    obtain ⟨cy,near⟩ := allMin Y m
    obtain ⟨v,hv,eq⟩ := rep Y cy near
    have nv : normalSlice X v.val := v.property
    have m' := move_lowest f q H m (unit_slice cx nv.1) eq.symm
    have z := unique _ (ball_of_lowest e cx (size v hv) m')
    rw [← z,chart,e.apply_symm_apply]
    exact ⟨hv,eq⟩
  obtain ⟨Y,m⟩ := ex
  obtain ⟨small,eq⟩ := lift Y m
  have opt := move_lowest f q H m (chart_unit e cx x) eq.symm
  have nv : normalSlice X (e x).val := (e x).property
  refine ⟨small,opt,fun Z mZ => (lift Z mZ).2,nv,?_⟩
  intro Q σ h i
  obtain ⟨hw,ew,sw⟩ := act nv h
  let w : sectionSpace X := ⟨_,hw⟩
  have sh : shape (sliceMap X w) = shape (chart e x) :=
    (shape_eq_iff _ _).mpr ⟨Q.symm,σ,sw⟩
  have mw := move_lowest f q H opt (unit_slice cx (show normalSlice X w.val from hw).1) sh
  have z := unique _ (ball_of_lowest e cx (size w (ew.trans_lt small)) mw)
  have wt : w = e x := by rw [← z,e.apply_symm_apply]
  exact Q.symm_apply_eq.mp (congrArg (fun v : sectionSpace X => v.val i) wt)

end Sphere.Proofs.M582Work
