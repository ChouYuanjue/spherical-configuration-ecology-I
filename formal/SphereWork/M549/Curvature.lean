import SphereWork.M549.LimitLine

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

private lemma FaceSign.parts {ℓ a b p q x w : ℝ} (s : FaceSign ℓ a b p q)
    (h : x^2 = p) (hw : p = 1 → w = 0) :
    0 ≤ 2*grad ℓ a b p q*w^2 ∧
      (2*x*w ≠ 0 → 0 < p ∧ p < 1 ∧ 0 < a) ∧
      (2*x*w = 0 → 2*grad ℓ a b p q*w^2 = 0 → w = 0) := by
  by_cases h1 : p = 1
  · simp [hw h1]
  rcases s.lo.eq_or_lt with e|e
  · have nx : x = 0 := by nlinarith
    have g := s.atZero e.symm
    have ng := g.ne'
    refine ⟨by positivity,?_,?_⟩
    · simp [nx]
    · intro _ v
      by_contra bad
      exact (ne_of_gt (show 0 < 2*grad ℓ a b p q*w^2 by positivity)) v
  have hi := lt_of_le_of_ne s.hi h1
  obtain ⟨g,r⟩ := s.inside e hi
  have x0 : x ≠ 0 := fun j => by rw [j] at h; norm_num at h; exact e.ne h
  exact ⟨by simp [g],fun _ => ⟨e,hi,r⟩,fun u _ => (mul_eq_zero.mp u).resolve_left
    (mul_ne_zero (by norm_num) x0)⟩

private lemma mixed {a b x y : ℝ} (h : |b| < 2*a) (hx : x ≠ 0) :
    0 < 2*a*(x^2+y^2)+2*b*x*y := by
  obtain ⟨h1,h2⟩ := abs_lt.mp h
  have u : 0 < 2*a+b := by linarith
  have v : 0 < 2*a-b := by linarith
  have e : 0 < (2*a+b)*(x+y)^2+(2*a-b)*(x-y)^2 := by
    by_cases b1 : x+y = 0
    · have b2 : x-y ≠ 0 := by intro t; apply hx; linarith
      positivity
    · positivity
  linarith

private lemma cross_term {a b x y : ℝ} (hx : x ≠ 0 → 0 < a)
    (hy : y ≠ 0 → 0 < a) (h : x ≠ 0 → y ≠ 0 → |b| < 2*a) :
    0 ≤ 2*a*(x^2+y^2)+2*b*x*y ∧
      (2*a*(x^2+y^2)+2*b*x*y = 0 → x = 0 ∧ y = 0) := by
  suffices e : x = 0 ∧ y = 0 ∨ 0 < 2*a*(x^2+y^2)+2*b*x*y by
    rcases e with ⟨rfl,rfl⟩|e
    · simp
    · exact ⟨e.le,fun t => (e.ne' t).elim⟩
  by_cases u : x = 0
  · by_cases v : y = 0
    · exact .inl ⟨u,v⟩
    have := hy v
    right
    rw [u]
    simp
    positivity
  by_cases v : y = 0
  · have := hx u
    right
    rw [v]
    simp
    positivity
  exact .inr (mixed (h u v) u)

namespace Family
open Model
variable {ℓ : ℝ} (P : Family ℓ)

lemma descent (h : P.strict) :
    (P.p = 1 → fderiv ℝ P.limitCost P.center eX < 0) ∧
    (P.q = 1 → fderiv ℝ P.limitCost P.center eY < 0) := by
  obtain ⟨x,y⟩ := P.center_xy h
  constructor
  · intro e
    have u : P.center.1 = 1 := by simp [center,e]
    rw [P.initial_gradient h,first,x,y]
    simp only [vx,vy,u,eX]
    linarith [(P.phase h).first.atOne e]
  · intro e
    have u : P.center.2.1 = 1 := by simp [center,e]
    rw [P.initial_gradient h,first,x,y]
    simp only [vx,vy,u,eY]
    linarith [(P.phase h).second.atOne e]

lemma curvature (h : P.strict) (w : Coord) (hw : P.free w) (ne : w ≠ 0) :
    0 < hessAt P.limitCost P.center w := by
  obtain ⟨x,y⟩ := P.center_xy h
  have s := P.phase h
  obtain ⟨d₁,g₁,u₁⟩ := s.first.parts x hw.1
  obtain ⟨d₂,g₂,u₂⟩ := s.second.parts y hw.2
  obtain ⟨b,v⟩ := cross_term (b := P.b)
    (fun z => (g₁ z).2.2) (fun z => (g₂ z).2.2)
    (fun i j => s.coupled (g₁ i).1 (g₁ i).2.1 (g₂ j).1 (g₂ j).2.1)
  rw [P.initial_hessian h,second,x,y,vx,vy]
  have d := P.dpos
  have c := mul_nonneg (mul_pos (by norm_num : (0:ℝ)<2) d).le
    (sq_nonneg (correction P.tcoef P.center w))
  by_contra! bad
  obtain ⟨t,l⟩ := v (by linarith)
  have i := u₁ t (by linarith)
  have j := u₂ l (by linarith)
  have e : correction P.tcoef P.center w = 0 := by
    by_contra n
    linarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<2) d) (sq_pos_of_ne_zero n)]
  simp [correction,vx,vy,i,j] at e
  exact ne (Prod.ext i (Prod.ext j e))

end Family

end Sphere.Proofs.M549Work
