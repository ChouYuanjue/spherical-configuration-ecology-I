import SphereWork.M549.Feasible
import SphereWork.M549.Phase

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

def oriented (z : Coord) : Prop := 0 ≤ z.2.1 ∧ z.2.1 ≤ z.1

lemma oriented_closed : IsClosed {z | oriented z} :=
  (isClosed_le continuous_const continuous_snd.fst).inter
    (isClosed_le continuous_snd.fst continuous_fst)

namespace Family
variable {ℓ : ℝ} (P : Family ℓ)

def p := (phasePoint ℓ P.a P.b).1
def q := (phasePoint ℓ P.a P.b).2
def center : Coord := (Real.sqrt P.p,Real.sqrt P.q,-P.tcoef*(P.p-P.q))
def strict := strictPhase ℓ P.a P.b

lemma phase (h : P.strict) : Phase ℓ P.a P.b P.p P.q := Phase.of_strict h

lemma center_xy (h : P.strict) : P.center.1^2 = P.p ∧ P.center.2.1^2 = P.q :=
  ⟨Real.sq_sqrt (P.phase h).first.lo,Real.sq_sqrt (P.phase h).second.lo⟩

lemma center_oriented (h : P.strict) : oriented P.center :=
  ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (P.phase h).order⟩

lemma center_adjust (h : P.strict) : P.adjust P.center = 0 := by
  rw [adjust,(P.center_xy h).1,(P.center_xy h).2]
  change -P.tcoef * (P.p-P.q) + _ = _
  ring

lemma center_value (h : P.strict) :
    P.limitCost P.center = squareCost ℓ P.a P.b P.p P.q := by
  simp [limitCost,(P.center_xy h).1,(P.center_xy h).2,P.center_adjust h]

lemma center_le (h : P.strict) :
    P.center.1 ≤ 1 ∧ P.center.2.1 ≤ 1 := by
  have e := P.center_xy h
  exact ⟨by nlinarith [(P.phase h).first.hi],by nlinarith [(P.phase h).second.hi]⟩

lemma cost_unique (h548 : M548) (h : P.strict) {z : Coord}
    (o : oriented z) (m : admissible 0 z) (e : P.limitCost z ≤ P.limitCost P.center) :
    z = P.center := by
  have x := m 2
  have y := m 1
  simp [EdgeJet.at_zero] at x y
  have ox := o.1.trans o.2
  have oy := o.1
  have hx : z.1^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith⟩
  have hy : z.2.1^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith⟩
  have a := P.phase h
  have best := (h548 ℓ P.a P.b h P.p P.q ⟨a.first.lo,a.first.hi⟩
    ⟨a.second.lo,a.second.hi⟩).mpr (.inl rfl)
  rw [P.center_value h,limitCost] at e
  have b := best _ hx _ hy
  have ad : P.adjust z = 0 := by
    by_contra bad
    linarith [mul_pos P.dpos (sq_pos_of_ne_zero bad)]
  rw [ad] at e
  have u := (h548 ℓ P.a P.b h _ _ hx hy).mp (fun r hr s hs =>
    le_trans (by simpa using e) (best r hr s hs))
  have eq : z.1^2 = P.p ∧ z.2.1^2 = P.q := by
    change (z.1^2,z.2.1^2) = (P.p,P.q) ∨ (z.2.1^2,z.1^2) = (P.p,P.q) at u
    simp only [Prod.mk.injEq] at u
    rcases u with u|u
    · exact u
    have le := pow_le_pow_left₀ oy o.2 2
    constructor <;> linarith [a.order]
  rw [adjust,eq.1,eq.2] at ad
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (Real.sqrt_sq ox).symm.trans (congrArg Real.sqrt eq.1)
  · exact (Real.sqrt_sq oy).symm.trans (congrArg Real.sqrt eq.2)
  · change _ = -P.tcoef * (P.p-P.q)
    linarith

lemma inward (h : P.strict) {v : ℝ} (hv : P.limitCost P.center < v) :
    ∃ y : Coord, |y.1| < 1 ∧ |y.2.1| < 1 ∧ P.limitCost y < v := by
  let f := fun t : ℝ => t • P.center
  have c : Continuous (fun t => P.limitCost (f t)) := by
    unfold limitCost squareCost f adjust
    fun_prop
  have a : ∀ᶠ t in 𝓝 (1:ℝ), P.limitCost (f t) < v :=
    c.continuousAt.eventually_lt continuousAt_const (by simpa [f] using hv)
  have b : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t,ht,r⟩ := (b.and (a.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u,w⟩ := P.center_le h
  obtain ⟨j,k⟩ := P.center_oriented h
  have aux (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) : |t*x| < 1 := by
    rw [abs_of_nonneg (mul_nonneg ht.1.le hx)]
    nlinarith [ht.1,ht.2]
  exact ⟨f t,aux _ (j.trans k) u,aux _ j w,r⟩

end Family

end Sphere.Proofs.M549Work
