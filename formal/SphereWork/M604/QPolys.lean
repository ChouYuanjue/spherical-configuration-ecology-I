import SphereWork.M604.PolyOps

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

private lemma q_succ_eq (qp qc : List Mon4) (k : ℕ) (u v t : ℝ)
    (hp : evalM u v t qp = projectedPower u v t k)
    (hc : evalM u v t qc = projectedPower u v t (k + 1)) :
    evalM u v t (mulListM (scaleM 2 q1_M) qc ++ scaleM (-1) (mulListM w_M qp)) = projectedPower u v t (k + 2) := by
  simp only [projectedPower, evalM_append, evalM_mulListM, evalM_scaleM, evalM_q1, evalM_w, hp, hc]
  ring

private lemma evalM_of_eqS1 {xs ys : List Mon4}
    (hx : (xs.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true)
    (hy : (ys.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true)
    (heq : eqS (toSTreeM [xs]) (toSTreeM [ys]) = true) (u v t : ℝ) :
    evalM u v t xs = evalM u v t ys := by
  have hx' : ([xs].all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by
    simpa using hx
  have hy' : ([ys].all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by
    simpa using hy
  have h1 := evalMM_of_eqS hx' hy' (by simp) (by simp) heq u v t
  simpa [evalMM] using h1

def q0_r : List Mon4 := [⟨0, 0, 0, 1⟩]
def q1_r : List Mon4 := [⟨0, 0, 1, 1⟩, ⟨1, 1, 0, -1⟩]
def q2_r : List Mon4 := [⟨0, 0, 0, -1⟩, ⟨0, 0, 2, 2⟩, ⟨0, 2, 0, 1⟩, ⟨1, 1, 1, -4⟩, ⟨2, 0, 0, 1⟩, ⟨2, 2, 0, 1⟩]
def q3_r : List Mon4 := [⟨0, 0, 1, -3⟩, ⟨0, 0, 3, 4⟩, ⟨0, 2, 1, 3⟩, ⟨1, 1, 0, 3⟩, ⟨1, 1, 2, -12⟩, ⟨1, 3, 0, -3⟩, ⟨2, 0, 1, 3⟩, ⟨2, 2, 1, 9⟩, ⟨3, 1, 0, -3⟩, ⟨3, 3, 0, -1⟩]
def q4_r : List Mon4 := [⟨0, 0, 0, 1⟩, ⟨0, 0, 2, -8⟩, ⟨0, 0, 4, 8⟩, ⟨0, 2, 0, -2⟩, ⟨0, 2, 2, 8⟩, ⟨0, 4, 0, 1⟩, ⟨1, 1, 1, 16⟩, ⟨1, 1, 3, -32⟩, ⟨1, 3, 1, -16⟩, ⟨2, 0, 0, -2⟩, ⟨2, 0, 2, 8⟩, ⟨2, 2, 0, -4⟩, ⟨2, 2, 2, 40⟩, ⟨2, 4, 0, 6⟩, ⟨3, 1, 1, -16⟩, ⟨3, 3, 1, -16⟩, ⟨4, 0, 0, 1⟩, ⟨4, 2, 0, 6⟩, ⟨4, 4, 0, 1⟩]
def q5_r : List Mon4 := [⟨0, 0, 1, 5⟩, ⟨0, 0, 3, -20⟩, ⟨0, 0, 5, 16⟩, ⟨0, 2, 1, -10⟩, ⟨0, 2, 3, 20⟩, ⟨0, 4, 1, 5⟩, ⟨1, 1, 0, -5⟩, ⟨1, 1, 2, 60⟩, ⟨1, 1, 4, -80⟩, ⟨1, 3, 0, 10⟩, ⟨1, 3, 2, -60⟩, ⟨1, 5, 0, -5⟩, ⟨2, 0, 1, -10⟩, ⟨2, 0, 3, 20⟩, ⟨2, 2, 1, -40⟩, ⟨2, 2, 3, 140⟩, ⟨2, 4, 1, 50⟩, ⟨3, 1, 0, 10⟩, ⟨3, 1, 2, -60⟩, ⟨3, 3, 2, -100⟩, ⟨3, 5, 0, -10⟩, ⟨4, 0, 1, 5⟩, ⟨4, 2, 1, 50⟩, ⟨4, 4, 1, 25⟩, ⟨5, 1, 0, -5⟩, ⟨5, 3, 0, -10⟩, ⟨5, 5, 0, -1⟩]
def q6_r : List Mon4 := [⟨0, 0, 0, -1⟩, ⟨0, 0, 2, 18⟩, ⟨0, 0, 4, -48⟩, ⟨0, 0, 6, 32⟩, ⟨0, 2, 0, 3⟩, ⟨0, 2, 2, -36⟩, ⟨0, 2, 4, 48⟩, ⟨0, 4, 0, -3⟩, ⟨0, 4, 2, 18⟩, ⟨0, 6, 0, 1⟩, ⟨1, 1, 1, -36⟩, ⟨1, 1, 3, 192⟩, ⟨1, 1, 5, -192⟩, ⟨1, 3, 1, 72⟩, ⟨1, 3, 3, -192⟩, ⟨1, 5, 1, -36⟩, ⟨2, 0, 0, 3⟩, ⟨2, 0, 2, -36⟩, ⟨2, 0, 4, 48⟩, ⟨2, 2, 0, 9⟩, ⟨2, 2, 2, -216⟩, ⟨2, 2, 4, 432⟩, ⟨2, 4, 0, -27⟩, ⟨2, 4, 2, 252⟩, ⟨2, 6, 0, 15⟩, ⟨3, 1, 1, 72⟩, ⟨3, 1, 3, -192⟩, ⟨3, 3, 1, 48⟩, ⟨3, 3, 3, -448⟩, ⟨3, 5, 1, -120⟩, ⟨4, 0, 0, -3⟩, ⟨4, 0, 2, 18⟩, ⟨4, 2, 0, -27⟩, ⟨4, 2, 2, 252⟩, ⟨4, 4, 0, 15⟩, ⟨4, 4, 2, 210⟩, ⟨4, 6, 0, 15⟩, ⟨5, 1, 1, -36⟩, ⟨5, 3, 1, -120⟩, ⟨5, 5, 1, -36⟩, ⟨6, 0, 0, 1⟩, ⟨6, 2, 0, 15⟩, ⟨6, 4, 0, 15⟩, ⟨6, 6, 0, 1⟩]

lemma evalM_q0_r (u v t : ℝ) : evalM u v t q0_r = projectedPower u v t 0 := evalM_q0 u v t
lemma evalM_q1_r (u v t : ℝ) : evalM u v t q1_r = projectedPower u v t 1 := evalM_q1 u v t

lemma evalM_q2_r (u v t : ℝ) : evalM u v t q2_r = projectedPower u v t 2 := by
  let lhs : List Mon4 := mulListM (scaleM 2 q1_M) q1_r ++ scaleM (-1) (mulListM w_M q0_r)
  have hB1 : (lhs.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q2_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [lhs]) (toSTreeM [q2_r]) = true := by decide +kernel
  have h1 := evalM_of_eqS1 hB1 hB2 heq u v t
  rw [← h1]
  exact q_succ_eq q0_r q1_r 0 u v t (evalM_q0_r u v t) (evalM_q1_r u v t)

lemma evalM_q3_r (u v t : ℝ) : evalM u v t q3_r = projectedPower u v t 3 := by
  let lhs : List Mon4 := mulListM (scaleM 2 q1_M) q2_r ++ scaleM (-1) (mulListM w_M q1_r)
  have hB1 : (lhs.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q3_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [lhs]) (toSTreeM [q3_r]) = true := by decide +kernel
  have h1 := evalM_of_eqS1 hB1 hB2 heq u v t
  rw [← h1]
  exact q_succ_eq q1_r q2_r 1 u v t (evalM_q1_r u v t) (evalM_q2_r u v t)

lemma evalM_q4_r (u v t : ℝ) : evalM u v t q4_r = projectedPower u v t 4 := by
  let lhs : List Mon4 := mulListM (scaleM 2 q1_M) q3_r ++ scaleM (-1) (mulListM w_M q2_r)
  have hB1 : (lhs.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q4_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [lhs]) (toSTreeM [q4_r]) = true := by decide +kernel
  have h1 := evalM_of_eqS1 hB1 hB2 heq u v t
  rw [← h1]
  exact q_succ_eq q2_r q3_r 2 u v t (evalM_q2_r u v t) (evalM_q3_r u v t)

lemma evalM_q5_r (u v t : ℝ) : evalM u v t q5_r = projectedPower u v t 5 := by
  let lhs : List Mon4 := mulListM (scaleM 2 q1_M) q4_r ++ scaleM (-1) (mulListM w_M q3_r)
  have hB1 : (lhs.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q5_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [lhs]) (toSTreeM [q5_r]) = true := by decide +kernel
  have h1 := evalM_of_eqS1 hB1 hB2 heq u v t
  rw [← h1]
  exact q_succ_eq q3_r q4_r 3 u v t (evalM_q3_r u v t) (evalM_q4_r u v t)

lemma evalM_q6_r (u v t : ℝ) : evalM u v t q6_r = projectedPower u v t 6 := by
  let lhs : List Mon4 := mulListM (scaleM 2 q1_M) q5_r ++ scaleM (-1) (mulListM w_M q4_r)
  have hB1 : (lhs.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q6_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [lhs]) (toSTreeM [q6_r]) = true := by decide +kernel
  have h1 := evalM_of_eqS1 hB1 hB2 heq u v t
  rw [← h1]
  exact q_succ_eq q4_r q5_r 4 u v t (evalM_q4_r u v t) (evalM_q5_r u v t)

lemma projectedPower_swapUV_0 (u v t : ℝ) :
    projectedPower v u t 0 = projectedPower u v t 0 := by
  rw [← evalM_q0_r v u t, ← evalM_q0_r u v t, ← evalM_swapUVM u v t q0_r]
  have hB1 : ((swapUVM q0_r).all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q0_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [swapUVM q0_r]) (toSTreeM [q0_r]) = true := by decide +kernel
  exact evalM_of_eqS1 hB1 hB2 heq u v t

lemma projectedPower_swapUV_1 (u v t : ℝ) :
    projectedPower v u t 1 = projectedPower u v t 1 := by
  rw [← evalM_q1_r v u t, ← evalM_q1_r u v t, ← evalM_swapUVM u v t q1_r]
  have hB1 : ((swapUVM q1_r).all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q1_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [swapUVM q1_r]) (toSTreeM [q1_r]) = true := by decide +kernel
  exact evalM_of_eqS1 hB1 hB2 heq u v t

lemma projectedPower_swapUV_2 (u v t : ℝ) :
    projectedPower v u t 2 = projectedPower u v t 2 := by
  rw [← evalM_q2_r v u t, ← evalM_q2_r u v t, ← evalM_swapUVM u v t q2_r]
  have hB1 : ((swapUVM q2_r).all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q2_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [swapUVM q2_r]) (toSTreeM [q2_r]) = true := by decide +kernel
  exact evalM_of_eqS1 hB1 hB2 heq u v t

lemma projectedPower_swapUV_3 (u v t : ℝ) :
    projectedPower v u t 3 = projectedPower u v t 3 := by
  rw [← evalM_q3_r v u t, ← evalM_q3_r u v t, ← evalM_swapUVM u v t q3_r]
  have hB1 : ((swapUVM q3_r).all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q3_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [swapUVM q3_r]) (toSTreeM [q3_r]) = true := by decide +kernel
  exact evalM_of_eqS1 hB1 hB2 heq u v t

lemma projectedPower_swapUV_4 (u v t : ℝ) :
    projectedPower v u t 4 = projectedPower u v t 4 := by
  rw [← evalM_q4_r v u t, ← evalM_q4_r u v t, ← evalM_swapUVM u v t q4_r]
  have hB1 : ((swapUVM q4_r).all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q4_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [swapUVM q4_r]) (toSTreeM [q4_r]) = true := by decide +kernel
  exact evalM_of_eqS1 hB1 hB2 heq u v t

lemma projectedPower_swapUV_5 (u v t : ℝ) :
    projectedPower v u t 5 = projectedPower u v t 5 := by
  rw [← evalM_q5_r v u t, ← evalM_q5_r u v t, ← evalM_swapUVM u v t q5_r]
  have hB1 : ((swapUVM q5_r).all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q5_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [swapUVM q5_r]) (toSTreeM [q5_r]) = true := by decide +kernel
  exact evalM_of_eqS1 hB1 hB2 heq u v t

lemma projectedPower_swapUV_6 (u v t : ℝ) :
    projectedPower v u t 6 = projectedPower u v t 6 := by
  rw [← evalM_q6_r v u t, ← evalM_q6_r u v t, ← evalM_swapUVM u v t q6_r]
  have hB1 : ((swapUVM q6_r).all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have hB2 : (q6_r.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) = true := by decide +kernel
  have heq : eqS (toSTreeM [swapUVM q6_r]) (toSTreeM [q6_r]) = true := by decide +kernel
  exact evalM_of_eqS1 hB1 hB2 heq u v t

end Sphere.Work.M604
