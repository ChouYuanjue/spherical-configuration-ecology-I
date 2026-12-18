import SphereTasks.Part5

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! The strict intervals exclude exactly those endpoints at which a face
derivative or an interior curvature in the square model could disappear. -/

def grad (ℓ a b p q : ℝ) := ℓ + 2*a*p + b*q

structure FaceSign (ℓ a b p q : ℝ) : Prop where
  lo : 0 ≤ p
  hi : p ≤ 1
  atZero : p = 0 → 0 < grad ℓ a b p q
  atOne : p = 1 → grad ℓ a b p q < 0
  inside : 0 < p → p < 1 → grad ℓ a b p q = 0 ∧ 0 < a

structure Phase (ℓ a b p q : ℝ) : Prop where
  first : FaceSign ℓ a b p q
  second : FaceSign ℓ a b q p
  order : q ≤ p
  coupled : 0 < p → p < 1 → 0 < q → q < 1 → |b| < 2*a

namespace Phase
variable {ℓ a b : ℝ}

private lemma nullCase (h : 0 < ℓ) : Phase ℓ a b 0 0 := by
  have f : FaceSign ℓ a b 0 0 := by constructor <;> simp [grad,h]
  exact ⟨f,f,le_rfl,fun hp => (lt_irrefl _ hp).elim⟩

private lemma corner (h : ℓ + 2*a + b < 0) : Phase ℓ a b 1 1 := by
  have f : FaceSign ℓ a b 1 1 := by constructor <;> simp [grad,h]
  exact ⟨f,f,le_rfl,fun _ hp => (lt_irrefl _ hp).elim⟩

private lemma axial (d : ℓ + 2*a < 0) (e : 0 < ℓ + b) : Phase ℓ a b 1 0 := by
  exact ⟨by constructor <;> simp [grad,d],by constructor <;> simp [grad,e],
    zero_le_one,fun _ hp => (lt_irrefl _ hp).elim⟩

private lemma innerAxis (ha : 0 < a) (hb : 2*a < b) (u : -2*a < ℓ) (v : ℓ < 0) :
    Phase ℓ a b (-ℓ/(2*a)) 0 := by
  let x := -ℓ/(2*a)
  have lo : 0 < x := div_pos (neg_pos.mpr v) (by positivity)
  have hi : x < 1 := (div_lt_one (by positivity : 0 < 2*a)).mpr (by linarith)
  have eq : x * (2*a) = -ℓ := div_mul_cancel₀ _ (by positivity)
  have s : 0 < ℓ + b*x := by nlinarith
  change Phase ℓ a b x 0
  refine ⟨⟨lo.le,hi.le,fun e => (lo.ne' e).elim,fun e => (hi.ne e).elim,
    fun _ _ => ⟨?_,ha⟩⟩,?_,lo.le,fun _ _ h => (lt_irrefl _ h).elim⟩
  · unfold grad; nlinarith
  · constructor <;> simp [grad,s]

private lemma innerEdge (ha : 0 < a) (hb : 2*a < b) (u : -b-2*a < ℓ) (v : ℓ < -b) :
    Phase ℓ a b 1 (-(ℓ+b)/(2*a)) := by
  let y := -(ℓ+b)/(2*a)
  have lo : 0 < y := div_pos (by linarith) (by positivity)
  have hi : y < 1 := (div_lt_one (by positivity : 0 < 2*a)).mpr (by linarith)
  have eq : y * (2*a) = -(ℓ+b) := div_mul_cancel₀ _ (by positivity)
  have s : ℓ + 2*a + b*y < 0 := by nlinarith
  change Phase ℓ a b 1 y
  refine ⟨?_,⟨lo.le,hi.le,fun e => (lo.ne' e).elim,fun e => (hi.ne e).elim,
    fun _ _ => ⟨?_,ha⟩⟩,hi.le,fun _ h => (lt_irrefl _ h).elim⟩
  · constructor <;> simp [grad,s]
  · unfold grad; nlinarith

private lemma diagonal (ha : 0 < a) (hb : -2*a < b) (hc : b < 2*a)
    (l : ℓ ≠ 0) (k : ℓ ≠ -(2*a+b)) :
    let y := min 1 (max 0 (-ℓ/(2*a+b)))
    Phase ℓ a b y y := by
  have pos : 0 < 2*a+b := by linarith
  dsimp only
  rcases lt_or_gt_of_ne l with u|u
  · have lo := div_pos (neg_pos.mpr u) pos
    rw [max_eq_right lo.le]
    rcases lt_or_gt_of_ne k with v|v
    · rw [min_eq_left ((one_le_div pos).mpr (by linarith))]
      exact corner (by linarith)
    have hi := (div_lt_one pos).mpr (show -ℓ < 2*a+b by linarith)
    rw [min_eq_right hi.le]
    let y := -ℓ/(2*a+b)
    have eq : y * (2*a+b) = -ℓ := div_mul_cancel₀ _ pos.ne'
    have sign : FaceSign ℓ a b y y := by
      refine ⟨lo.le,hi.le,fun e => (lo.ne' e).elim,fun e => (hi.ne e).elim,
        fun _ _ => ⟨?_,ha⟩⟩
      unfold grad
      linarith
    exact ⟨sign,sign,le_rfl,fun _ _ _ _ => abs_lt.mpr ⟨by linarith,hc⟩⟩
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) pos.le),
      min_eq_right zero_le_one]
    exact nullCase u

theorem of_strict (h : strictPhase ℓ a b) :
    Phase ℓ a b (phasePoint ℓ a b).1 (phasePoint ℓ a b).2 := by
  unfold phasePoint
  rcases h with ⟨ha,hb,h1,h2⟩|⟨ha,hb,h1,h2,h3,h4⟩|⟨ha,hb,hc,h1,h2⟩
  · rw [ite_eq_left ha]
    split
    · exact nullCase (by linarith)
    split
    · exact axial (by linarith) (by linarith)
    exact corner (by linarith)
  · rw [ite_eq_right (not_lt_of_ge ha.le),ite_eq_left hb]
    split
    · exact nullCase (by assumption)
    split
    · exact innerAxis ha hb (by assumption) (lt_of_le_of_ne (not_lt.mp (by assumption)) h1)
    split
    · have e := lt_of_le_of_ne (not_lt.mp (by assumption)) h2
      exact axial (by linarith) (by linarith)
    split
    · exact innerEdge ha hb (by assumption) (lt_of_le_of_ne (not_lt.mp (by assumption)) h3)
    have e := lt_of_le_of_ne (not_lt.mp (by assumption)) h4
    exact corner (by linarith)
  · rw [ite_eq_right (not_lt_of_ge ha.le),ite_eq_right (not_lt_of_ge hc.le)]
    exact diagonal ha hb hc h1 h2

end Phase

end Sphere.Proofs.M549Work
