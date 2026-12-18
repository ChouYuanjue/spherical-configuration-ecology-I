/- The degenerate Heron identity is shared with
   SphereWork/M575/Heron.lean by @inertia42 (PR #845),
   f5852fb6595cee779011681c21917ce7e0508f36, CC BY-NC 4.0.
   Here the contact equations make the identity exact. -/
import SphereWork.M577.Moments

noncomputable section
namespace Sphere.Proofs.M577Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {u v : Vec 3} {q : ℝ}

def divisor (q : ℝ) : ℝ := 8/3 + 8*q^2
def constantPart (q : ℝ) : ℝ := 3*(4*q^2 - 4/9)^2

lemma divisor_pos (q : ℝ) : 0 < divisor q := by unfold divisor; positivity

private def heron (B : Vec 3) : ℝ :=
  2*(B 0*B 1 + B 1*B 2 + B 2*B 0) - (B 0^2 + B 1^2 + B 2^2)

/-- A zero-sum triple gives degenerate triangle lengths after taking
absolute values. -/
private lemma degenerate (D : Vec 3) (hz : ∑ i, D i = 0) :
    heron (fun i => D i ^ 2) = 0 := by
  rw [Fin.sum_univ_three] at hz
  have d : D 2 = -D 0 - D 1 := by linarith
  simp only [heron,d]
  ring

private lemma polynomial (A : Vec 3) (hz : ∑ i, A i = 0) (q : ℝ) :
    heron (fun i => (2/3 + A i)^2 - 4*q^2) =
      constantPart q - divisor q * squares A - 16 * triple A := by
  rw [Fin.sum_univ_three] at hz
  have d : A 2 = -A 0 - A 1 := by linarith
  simp only [heron,constantPart,divisor,squares,triple,Fin.sum_univ_three,Fin.prod_univ_three,d]
  ring

lemma Pair.radius (h : Pair u v q) :
    squares (deviations u v) = (constantPart q - 16 * triple (deviations u v)) / divisor q := by
  have hz : ∑ i, (u i - v i) = 0 := by rw [Finset.sum_sub_distrib,h.su,h.sv,sub_self]
  have he := degenerate (fun i => u i - v i) hz
  have e : (fun i => (u i - v i)^2) = fun i => (2/3 + deviations u v i)^2 - 4*q^2 := by
    funext i
    unfold deviations
    linarith only [h.uv i]
  rw [e,polynomial _ h.sum_zero] at he
  apply (eq_div_iff (divisor_pos q).ne').mpr
  linarith only [he]

def constantEnergy (q s : ℝ) :=
  20/3 + s/3 * thirdConst q + 8*(1+s/3) * constantPart q / divisor q

def coefficient (q s : ℝ) := 16*s - 128*(1+s/3) / divisor q

def tail (s : ℝ) (X : Points 8) := (2 / s^2) * expTailEnergy 3 s X

lemma energy_split (s : ℝ) (X : Points 8) :
    Energy (dot (thresholdPot s)) X =
      moment X 2 + s/3 * moment X 3 + tail s X := by
  by_cases hs : s = 0
  · subst s
    simp [Energy,dot,moment,thresholdPot,tail]
  have e : Energy (dot (thresholdPot s)) X =
      2 / s^2 * (Energy (dot (expPot s)) X - moment X 0 - s * moment X 1) := by
    simp only [Energy,dot,thresholdPot,expPot,moment,hs,ite_false,pow_zero,pow_one,
      ← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [e,tail,expTailEnergy]
  norm_num [Finset.sum_range_succ,Nat.factorial]
  field_simp
  ring

/-- After removing the exponential tail, all angular dependence of the
second and third moments is carried by one product. This identity
also holds when the exponent vanishes. -/
lemma Pair.energy_formula (h : Pair u v q) (s : ℝ) :
    Energy (dot (thresholdPot s)) (signed u v) =
      constantEnergy q s + coefficient q s * triple (deviations u v) + tail s (signed u v) := by
  rw [energy_split,h.second,h.third,h.radius,constantEnergy,coefficient]
  ring

namespace Branch
variable (B : Branch)

lemma exact_energy {p : Param} (h : Pair (B.U p) (B.V p) (cap p.1))
    (hp : 0 < B.w p) (s : ℝ) :
    Energy (dot (thresholdPot s)) (B.curve p) =
      constantEnergy (cap p.1) s + (coefficient (cap p.1) s * p.1^6) * B.prodA p +
        tail s (B.curve p) := by
  have e : triple (deviations (B.U p) (B.V p)) = p.1^6 * B.prodA p := by
    simp only [triple,deviations,B.sum_exact hp h.qp,prodA,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  rw [curve,h.energy_formula,e,mul_assoc]

end Branch

end Sphere.Proofs.M577Work
