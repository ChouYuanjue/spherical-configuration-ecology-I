import SphereWork.M549.Unique

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

def swapH (z : Coord) : Coord := (z.1,-z.2.1,z.2.2)
def reflectH (z : Coord) : Coord := (z.2.1,z.1,-z.2.2)

lemma swap_shape (δ : ℝ) (z : Coord) :
    shape (shapeAt δ (swapH z)) = shape (shapeAt δ z) := by
  have a : uh (swapH z) = vh z := by unfold uh vh swapH; dsimp; ring
  have b : vh (swapH z) = uh z := by unfold uh vh swapH; dsimp; ring
  rw [shapeAt,shapeAt,a,b]
  exact shape_swap _ _ _ _

lemma reflect_shape (δ : ℝ) (z : Coord) :
    shape (shapeAt δ (reflectH z)) = shape (shapeAt δ z) := by
  have a : uh (reflectH z) = uh z := by unfold uh reflectH; dsimp; ring
  have b : vh (reflectH z) = -vh z := by unfold vh reflectH; dsimp; ring
  rw [shapeAt,shapeAt,a,b,show (reflectH z).2.2 = -z.2.2 from rfl,mul_neg,mul_neg]
  exact shape_refl _ _ _ _

namespace Family
variable {ℓ : ℝ} (P : Family ℓ)

structure Pattern (z : Coord) : Prop where
  axis : P.q = 0 → z.2.1 = 0
  diagonal : P.p = P.q → z.1 = z.2.1 ∧ z.2.2 = 0
  above : 0 < P.q → 0 < z.2.1
  gap : P.q < P.p → z.2.1 < z.1

def uniqueIn (δ r : ℝ) := ∀ x y, dist x P.center < r → dist y P.center < r →
      P.wins δ x → P.wins δ y → x = y

private lemma fixed_near {r : ℝ} (hr : 0 < r) (T : Coord → Coord) (hc : Continuous T)
    (eq : T P.center = P.center) (hs : ∀ δ z, shape (shapeAt δ (T z)) = shape (shapeAt δ z)) :
    ∀ᶠ z in 𝓝 P.center, ∀ δ, P.uniqueIn δ r → P.wins δ z → z = T z := by
  have t := hc.tendsto P.center
  rw [eq] at t
  filter_upwards [Metric.ball_mem_nhds P.center hr,t (Metric.ball_mem_nhds P.center hr)]
    with z hz htz δ u w
  exact u z (T z) hz htz w (capMin_shape w (hs δ z).symm)

lemma pattern_near (strict : P.strict) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 P.center, ∀ δ, P.uniqueIn δ r → P.wins δ z → P.Pattern z := by
  have a : ∀ᶠ z in 𝓝 P.center, ∀ δ, P.uniqueIn δ r → P.wins δ z → P.q = 0 → z.2.1 = 0 := by
    by_cases h : P.q = 0
    · have k := P.fixed_near hr swapH (by unfold swapH; fun_prop)
        (by simp [swapH,center,h]) swap_shape
      filter_upwards [k] with z hz δ u w _
      have n : z.2.1 = -z.2.1 := congrArg (fun t : Coord => t.2.1) (hz δ u w)
      linarith
    exact Eventually.of_forall fun _ _ _ _ c => (h c).elim
  have b : ∀ᶠ z in 𝓝 P.center, ∀ δ, P.uniqueIn δ r → P.wins δ z →
      P.p = P.q → z.1 = z.2.1 ∧ z.2.2 = 0 := by
    by_cases h : P.p = P.q
    · have k := P.fixed_near hr reflectH (by unfold reflectH; fun_prop)
        (by simp [reflectH,center,h]) reflect_shape
      filter_upwards [k] with z hz δ u w _
      have n : z.2.2 = -z.2.2 := congrArg (fun t : Coord => t.2.2) (hz δ u w)
      exact ⟨congrArg Prod.fst (hz δ u w),by linarith⟩
    exact Eventually.of_forall fun _ _ _ _ c => (h c).elim
  have c : ∀ᶠ z in 𝓝 P.center, 0 < P.q → 0 < z.2.1 := by
    by_cases h : 0 < P.q
    · have e : 0 < P.center.2.1 := Real.sqrt_pos.mpr h
      exact (continuousAt_const.eventually_lt continuousAt_snd.fst e).mono fun _ v _ => v
    exact Eventually.of_forall fun _ v => (h v).elim
  have d : ∀ᶠ z in 𝓝 P.center, P.q < P.p → z.2.1 < z.1 := by
    by_cases h : P.q < P.p
    · have hq := (P.phase strict).second.lo
      have e : P.center.2.1 < P.center.1 := Real.sqrt_lt_sqrt hq h
      exact (continuousAt_snd.fst.eventually_lt continuousAt_fst e).mono fun _ v _ => v
    exact Eventually.of_forall fun _ v => (h v).elim
  filter_upwards [a,b,c,d] with z A B X Y δ u w
  exact ⟨A δ u w,B δ u w,X,Y⟩

end Family

end Sphere.Proofs.M549Work
