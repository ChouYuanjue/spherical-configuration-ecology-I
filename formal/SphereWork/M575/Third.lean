import SphereWork.M575.Frame
import SphereWork.M575.Projection

noncomputable section
namespace Sphere.Proofs.M575Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {X Y : Points 8} {q : ℝ}

variable {ε t : ℝ}

/-- The error parameter t bounds the rescaled displacement as well as
the error in the moment comparison. -/
structure Estimates (Y : Points 8) (ε t : ℝ) : Prop where
  ep : 0 < ε
  et : ε < t
  tiny : t < 1/100
  reg : Regular Y
  unit : UnitPoints Y
  cap : MaxLe Y (1/3-ε)
  mom : moment Y 2 ≤ 20/3 + boundZ (1/3-ε) + t*ε^3
  move : offset Y ≤ t*ε
  rad : |radius (scaledA ε Y) - 6| < t
  a : 0 ≤ cubeA Y 2
  d : 0 ≤ cubeD Y 2

/-- The projected cap is q + 12(tε)². The slope records the second
coefficient in 1/3 - 3p², and the gain records the cubic improvement of
the diagonal moment bound over its leading term. -/
def step (ε t : ℝ) := 1 - 12 * t^2 * ε
def pCap (ε t : ℝ) := 1/3 - ε * step ε t
def slope (ε t : ℝ) := 24 * t^2 + 3 * step ε t ^ 2
def gain (ε t : ℝ) := 18 - 27/2 * ε - t/8 - 144*t^2

lemma point_le (A : Vec 3) (hz : ∑ i, A i = 0) (i) :
    3 * A i ^ 2 ≤ 2 * radius A := by
  have aux (x y z : ℝ) (h : x+y+z = 0) :
      3*x^2 ≤ 2 * (x^2 + y^2 + z^2) := by
    have e : 2 * (x^2+y^2+z^2) - 3*x^2 = (y-z)^2 := by
      linear_combination (y+z-x)*h
    linarith [sq_nonneg (y-z)]
  rw [Fin.sum_univ_three] at hz
  rw [radius,Fin.sum_univ_three]
  fin_cases i
  · exact aux _ _ _ hz
  · change 3 * A 1 ^ 2 ≤ _
    linarith only [aux (A 1) (A 0) (A 2) (by linarith)]
  · change 3 * A 2 ^ 2 ≤ _
    linarith only [aux (A 2) (A 0) (A 1) (by linarith)]

lemma triple_prod_le (A : Vec 3) (hz : ∑ i, A i = 0) (ha : 0 ≤ A 2) :
    6 * (∏ i, A i) ≤ radius A * A 2 := by
  have e : ∏ i, A i = A 2 * ((A 2)^2 - radius A / 2) := by
    rw [Fin.sum_univ_three] at hz
    rw [Fin.prod_univ_three,radius,Fin.sum_univ_three]
    linear_combination (A 2 * (A 0 + A 1 - A 2) / 2) * hz
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right (point_le A hz 2) ha]

lemma pair_diff (A : Vec 3) (hz : ∑ i, A i = 0) :
    (A 0 - A 1)^2 = 2 * radius A - 3 * A 2 ^ 2 := by
  rw [Fin.sum_univ_three] at hz
  rw [radius,Fin.sum_univ_three]
  linear_combination (A 2 - A 0 - A 1) * hz

namespace Estimates

variable (h : Estimates Y ε t)
include h

lemma sumA : ∑ i, scaledA ε Y i = 0 := by
  simp only [scaledA_val,← Finset.sum_div,h.reg.sum_A,zero_div]

lemma sumD : ∑ i, scaledD ε Y i = 0 := by
  simp only [scaledD_val,← Finset.sum_div,h.reg.sum_D,zero_div]

lemma bounds : 0 < step ε t ∧ 144*t^2 < gain ε t ∧ 0 < pCap ε t := by
  have ht := h.ep.trans h.et
  have et := h.et.trans h.tiny
  have st := (sq_lt_sq₀ ht.le (show (0:ℝ) ≤ 1/100 by norm_num)).mpr h.tiny
  have se := mul_lt_mul_of_pos_right st h.ep
  have hn := mul_nonneg (sq_nonneg t) h.ep.le
  have hi : 0 < step ε t := by unfold step; linarith
  have hu : step ε t ≤ 1 := by unfold step; linarith
  refine ⟨hi,?_,?_⟩
  · unfold gain
    linarith [h.tiny]
  · unfold pCap
    linarith [mul_le_mul_of_nonneg_left hu h.ep.le]

lemma data : blockData (paritySq Y 0) (paritySq Y 1) (pCap ε t) := by
  apply projected_block h.unit h.reg h.cap h.bounds.2.2
  have le := pow_le_pow_left₀ (show 0 ≤ offset Y from dist_nonneg) h.move 2
  unfold pCap step
  nlinarith only [le]

lemma upper : radius (scaledA ε Y) ≤ 6 - ε * gain ε t := by
  have small : radius (scaledA ε Y) ≤ 7 := by linarith [(abs_lt.mp h.rad).2,h.tiny]
  have hd := pow_le_pow_left₀ (show 0 ≤ offset Y from dist_nonneg) h.move 2
  have he := mul_le_mul_of_nonneg_left hd h.ep.le
  apply le_of_mul_le_mul_left _ (show 0 < 16 * ε^2 by have := h.ep; positivity)
  refine (radial_bound h.unit h.reg h.ep small).trans ?_
  have hm := h.mom
  unfold boundZ at hm
  unfold gain
  linarith only [he,hm]

lemma above (i : Fin 3) : 2 * pCap ε t < paritySq Y 0 i + paritySq Y 1 i := by
  have h₁ := h.bounds.1
  have h₂ := h.bounds.2.1
  have lt : radius (scaledA ε Y) < 6 * step ε t ^ 2 := by
    apply h.upper.trans_lt
    have p := mul_lt_mul_of_pos_left h₂ h.ep
    unfold step
    linarith only [p,sq_nonneg (t^2 * ε)]
  have a : -(scaledA ε Y i) < 2 * step ε t := by
    nlinarith only [point_le _ h.sumA i,lt,h₁]
  have d := cubeA_val Y h.ep i
  unfold cubeA at d
  unfold pCap
  linarith only [d,mul_lt_mul_of_pos_left a h.ep]

lemma prod_lower (hm : M353) :
    2/9 * gain ε t - 4/3 * slope ε t + ε * slope ε t ^ 2 / 3 +
        (2 - ε * slope ε t) * radius (scaledA ε Y) / 6 ≤
      ∏ i, scaledA ε Y i := by
  have m := hm _ _ _ h.bounds.2.2 h.data (fun i => (h.above i).le)
  have hb : blockRadius (paritySq Y 0) (paritySq Y 1) = ε^2 * radius (scaledA ε Y) := by
    change (∑ i, cubeA Y i ^ 2) = _
    simp only [cubeA_val Y h.ep,mul_pow,radius,← Finset.mul_sum]
  have hp : ∏ i, (paritySq Y 0 i + paritySq Y 1 i - 2/3) = ε^3 * ∏ i, scaledA ε Y i := by
    change (∏ i, cubeA Y i) = _
    simp only [cubeA_val Y h.ep,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin]
  have pc : pCap ε t ^ 2 = 1/9 - ε * (2 - ε * slope ε t) / 3 := by
    unfold pCap step slope
    unfold step
    ring
  rw [hb,hp,pc] at m
  apply le_of_mul_le_mul_left _ (show 0 < 16 * ε^3 by have := h.ep; positivity)
  linarith only [m,mul_le_mul_of_nonneg_left h.upper (sq_nonneg ε)]

end Estimates

end Sphere.Proofs.M575Work
