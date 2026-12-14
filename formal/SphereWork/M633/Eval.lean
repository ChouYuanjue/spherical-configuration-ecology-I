import SphereWork.M633.Core

namespace Sphere.Work.M633

open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

def twoB : Ball := (2 * S_val, 0)

lemma twoB_in : InBall twoB (2 : ℝ) := by
  unfold InBall twoB
  dsimp only
  push_cast
  rw [S_val_eq]
  simp [mul_comm]

def loB : Ball := (-220113431787733, 1)
private theorem loB_eq : loB = qBall (-391) 500 := by decide +kernel
lemma loB_in : InBall loB (((-391 : ℚ) / 500) : ℝ) := by
  rw [loB_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-391) (by decide : 0 < 500)
def spanB : Ball := (282601158092475, 1)
private theorem spanB_eq : spanB = qBall (1004001) 1000000 := by decide +kernel
lemma spanB_in : InBall spanB (((1004001 : ℚ) / 1000000) : ℝ) := by
  rw [spanB_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (1004001) (by decide : 0 < 1000000)
def c32 : Ball := (422212465065984, 1)
private theorem c32_eq : c32 = qBall (3) 2 := by decide +kernel
lemma c32_in : InBall c32 (((3 : ℚ) / 2) : ℝ) := by
  rw [c32_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (3) (by decide : 0 < 2)
def c12 : Ball := (140737488355328, 1)
private theorem c12_eq : c12 = qBall (1) 2 := by decide +kernel
lemma c12_in : InBall c12 (((1 : ℚ) / 2) : ℝ) := by
  rw [c12_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (1) (by decide : 0 < 2)
def c53 : Ball := (469124961184426, 1)
private theorem c53_eq : c53 = qBall (5) 3 := by decide +kernel
lemma c53_in : InBall c53 (((5 : ℚ) / 3) : ℝ) := by
  rw [c53_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (5) (by decide : 0 < 3)
def c23 : Ball := (187649984473770, 1)
private theorem c23_eq : c23 = qBall (2) 3 := by decide +kernel
lemma c23_in : InBall c23 (((2 : ℚ) / 3) : ℝ) := by
  rw [c23_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (2) (by decide : 0 < 3)
def c74 : Ball := (492581209243648, 1)
private theorem c74_eq : c74 = qBall (7) 4 := by decide +kernel
lemma c74_in : InBall c74 (((7 : ℚ) / 4) : ℝ) := by
  rw [c74_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (7) (by decide : 0 < 4)
def c34 : Ball := (211106232532992, 1)
private theorem c34_eq : c34 = qBall (3) 4 := by decide +kernel
lemma c34_in : InBall c34 (((3 : ℚ) / 4) : ℝ) := by
  rw [c34_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (3) (by decide : 0 < 4)
def tcAcc0 : Ball := (10833248, 1)
private theorem tcAcc0_eq : tcAcc0 = qBall (1202732241928604079) 31250000000000000000000000 := by decide +kernel
lemma tcAcc0_in : InBall tcAcc0 (((1202732241928604079 : ℚ) / 31250000000000000000000000) : ℝ) := by
  rw [tcAcc0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (1202732241928604079) (by decide : 0 < 31250000000000000000000000)
def tw0 : Ball := (22401412890348, 1)
private theorem tw0_eq : tw0 = qBall (39792903) 500000000 := by decide +kernel
lemma tw0_in : InBall tw0 (((39792903 : ℚ) / 500000000) : ℝ) := by
  rw [tw0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (39792903) (by decide : 0 < 500000000)
def tw5_0 : Ball := (4480282578069, 1)
private theorem tw5_0_eq : tw5_0 = qBall (39792903) 2500000000 := by decide +kernel
lemma tw5_0_in : InBall tw5_0 (((39792903 : ℚ) / 2500000000) : ℝ) := by
  rw [tw5_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (39792903) (by decide : 0 < 2500000000)
def tc2_0 : Ball := (0, 1)
private theorem tc2_0_eq : tc2_0 = qBall (0) 1 := by decide +kernel
lemma tc2_0_in : InBall tc2_0 ((0 : ℚ) : ℝ) := by
  rw [tc2_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q0_0 : Ball := (-136086021478443, 1)
private theorem q0_0_eq : q0_0 = qBall (-48347467) 100000000 := by decide +kernel
lemma q0_0_in : InBall q0_0 (((-48347467 : ℚ) / 100000000) : ℝ) := by
  rw [q0_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-48347467) (by decide : 0 < 100000000)
def q0_1 : Ball := (202098405589052, 1)
private theorem q0_1_eq : q0_1 = qBall (71799777) 100000000 := by decide +kernel
lemma q0_1_in : InBall q0_1 (((71799777 : ℚ) / 100000000) : ℝ) := by
  rw [q0_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (71799777) (by decide : 0 < 100000000)
def q0_2 : Ball := (-90033264968315, 1)
private theorem q0_2_eq : q0_2 = qBall (-79965603) 250000000 := by decide +kernel
lemma q0_2_in : InBall q0_2 (((-79965603 : ℚ) / 250000000) : ℝ) := by
  rw [q0_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-79965603) (by decide : 0 < 250000000)
def q0_3 : Ball := (-6239752201896, 1)
private theorem q0_3_eq : q0_3 = qBall (-22168053) 1000000000 := by decide +kernel
lemma q0_3_in : InBall q0_3 (((-22168053 : ℚ) / 1000000000) : ℝ) := by
  rw [q0_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-22168053) (by decide : 0 < 1000000000)
def q0_4 : Ball := (108259264543338, 1)
private theorem q0_4_eq : q0_4 = qBall (38461417) 100000000 := by decide +kernel
lemma q0_4_in : InBall q0_4 (((38461417 : ℚ) / 100000000) : ℝ) := by
  rw [q0_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (38461417) (by decide : 0 < 100000000)
def hv0 : List ℚ := [((-48347467 : ℚ) / 100000000), ((71799777 : ℚ) / 100000000), ((-79965603 : ℚ) / 250000000), ((-22168053 : ℚ) / 1000000000), ((38461417 : ℚ) / 100000000)]
def tw1 : Ball := (5697731038892, 1)
private theorem tw1_eq : tw1 = qBall (20242407) 1000000000 := by decide +kernel
lemma tw1_in : InBall tw1 (((20242407 : ℚ) / 1000000000) : ℝ) := by
  rw [tw1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (20242407) (by decide : 0 < 1000000000)
def tw5_1 : Ball := (1139546207778, 1)
private theorem tw5_1_eq : tw5_1 = qBall (20242407) 5000000000 := by decide +kernel
lemma tw5_1_in : InBall tw5_1 (((20242407 : ℚ) / 5000000000) : ℝ) := by
  rw [tw5_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (20242407) (by decide : 0 < 5000000000)
def tc2_1 : Ball := (0, 1)
private theorem tc2_1_eq : tc2_1 = qBall (0) 1 := by decide +kernel
lemma tc2_1_in : InBall tc2_1 ((0 : ℚ) : ℝ) := by
  rw [tc2_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q1_0 : Ball := (149564776686254, 1)
private theorem q1_0_eq : q1_0 = qBall (132840207) 250000000 := by decide +kernel
lemma q1_0_in : InBall q1_0 (((132840207 : ℚ) / 250000000) : ℝ) := by
  rw [q1_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (132840207) (by decide : 0 < 250000000)
def q1_1 : Ball := (-102249813760013, 1)
private theorem q1_1_eq : q1_1 = qBall (-45408039) 125000000 := by decide +kernel
lemma q1_1_in : InBall q1_1 (((-45408039 : ℚ) / 125000000) : ℝ) := by
  rw [q1_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-45408039) (by decide : 0 < 125000000)
def q1_2 : Ball := (86381691221346, 1)
private theorem q1_2_eq : q1_2 = qBall (38361177) 125000000 := by decide +kernel
lemma q1_2_in : InBall q1_2 (((38361177 : ℚ) / 125000000) : ℝ) := by
  rw [q1_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (38361177) (by decide : 0 < 125000000)
def q1_3 : Ball := (-146450054251394, 1)
private theorem q1_3_eq : q1_3 = qBall (-520295111) 1000000000 := by decide +kernel
lemma q1_3_in : InBall q1_3 (((-520295111 : ℚ) / 1000000000) : ℝ) := by
  rw [q1_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-520295111) (by decide : 0 < 1000000000)
def q1_4 : Ball := (132265266352297, 1)
private theorem q1_4_eq : q1_4 = qBall (469900621) 1000000000 := by decide +kernel
lemma q1_4_in : InBall q1_4 (((469900621 : ℚ) / 1000000000) : ℝ) := by
  rw [q1_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (469900621) (by decide : 0 < 1000000000)
def hv1 : List ℚ := [((132840207 : ℚ) / 250000000), ((-45408039 : ℚ) / 125000000), ((38361177 : ℚ) / 125000000), ((-520295111 : ℚ) / 1000000000), ((469900621 : ℚ) / 1000000000)]
def tw2 : Ball := (915477939978, 1)
private theorem tw2_eq : tw2 = qBall (3252431) 1000000000 := by decide +kernel
lemma tw2_in : InBall tw2 (((3252431 : ℚ) / 1000000000) : ℝ) := by
  rw [tw2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (3252431) (by decide : 0 < 1000000000)
def tw5_2 : Ball := (183095587995, 1)
private theorem tw5_2_eq : tw5_2 = qBall (3252431) 5000000000 := by decide +kernel
lemma tw5_2_in : InBall tw5_2 (((3252431 : ℚ) / 5000000000) : ℝ) := by
  rw [tw5_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (3252431) (by decide : 0 < 5000000000)
def tc2_2 : Ball := (0, 1)
private theorem tc2_2_eq : tc2_2 = qBall (0) 1 := by decide +kernel
lemma tc2_2_in : InBall tc2_2 ((0 : ℚ) : ℝ) := by
  rw [tc2_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q2_0 : Ball := (-62166965302583, 1)
private theorem q2_0_eq : q2_0 = qBall (-55215357) 250000000 := by decide +kernel
lemma q2_0_in : InBall q2_0 (((-55215357 : ℚ) / 250000000) : ℝ) := by
  rw [q2_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-55215357) (by decide : 0 < 250000000)
def q2_1 : Ball := (133534986742915, 1)
private theorem q2_1_eq : q2_1 = qBall (237205787) 500000000 := by decide +kernel
lemma q2_1_in : InBall q2_1 (((237205787 : ℚ) / 500000000) : ℝ) := by
  rw [q2_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (237205787) (by decide : 0 < 500000000)
def q2_2 : Ball := (122606518954566, 1)
private theorem q2_2_eq : q2_2 = qBall (435585857) 1000000000 := by decide +kernel
lemma q2_2_in : InBall q2_2 (((435585857 : ℚ) / 1000000000) : ℝ) := by
  rw [q2_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (435585857) (by decide : 0 < 1000000000)
def q2_3 : Ball := (-200605361544538, 1)
private theorem q2_3_eq : q2_3 = qBall (-178173353) 250000000 := by decide +kernel
lemma q2_3_in : InBall q2_3 (((-178173353 : ℚ) / 250000000) : ℝ) := by
  rw [q2_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-178173353) (by decide : 0 < 250000000)
def q2_4 : Ball := (47507564149381, 1)
private theorem q2_4_eq : q2_4 = qBall (168780773) 1000000000 := by decide +kernel
lemma q2_4_in : InBall q2_4 (((168780773 : ℚ) / 1000000000) : ℝ) := by
  rw [q2_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (168780773) (by decide : 0 < 1000000000)
def hv2 : List ℚ := [((-55215357 : ℚ) / 250000000), ((237205787 : ℚ) / 500000000), ((435585857 : ℚ) / 1000000000), ((-178173353 : ℚ) / 250000000), ((168780773 : ℚ) / 1000000000)]
def tw3 : Ball := (117362398914, 1)
private theorem tw3_eq : tw3 = qBall (83391) 200000000 := by decide +kernel
lemma tw3_in : InBall tw3 (((83391 : ℚ) / 200000000) : ℝ) := by
  rw [tw3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (83391) (by decide : 0 < 200000000)
def tw5_3 : Ball := (23472479782, 1)
private theorem tw5_3_eq : tw5_3 = qBall (83391) 1000000000 := by decide +kernel
lemma tw5_3_in : InBall tw5_3 (((83391 : ℚ) / 1000000000) : ℝ) := by
  rw [tw5_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (83391) (by decide : 0 < 1000000000)
def tc2_3 : Ball := (17103486938051, 1)
private theorem tc2_3_eq : tc2_3 = qBall (3797737) 62500000 := by decide +kernel
lemma tc2_3_in : InBall tc2_3 (((3797737 : ℚ) / 62500000) : ℝ) := by
  rw [tc2_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (3797737) (by decide : 0 < 62500000)
def q3_0 : Ball := (51310460814153, 1)
private theorem q3_0_eq : q3_0 = qBall (11393211) 62500000 := by decide +kernel
lemma q3_0_in : InBall q3_0 (((11393211 : ℚ) / 62500000) : ℝ) := by
  rw [q3_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (11393211) (by decide : 0 < 62500000)
def q3_1 : Ball := (254305381092528, 1)
private theorem q3_1_eq : q3_1 = qBall (451737103) 500000000 := by decide +kernel
lemma q3_1_in : InBall q3_1 (((451737103 : ℚ) / 500000000) : ℝ) := by
  rw [q3_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (451737103) (by decide : 0 < 500000000)
def q3_2 : Ball := (-63976239446558, 1)
private theorem q3_2_eq : q3_2 = qBall (-227289261) 1000000000 := by decide +kernel
lemma q3_2_in : InBall q3_2 (((-227289261 : ℚ) / 1000000000) : ℝ) := by
  rw [q3_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-227289261) (by decide : 0 < 1000000000)
def q3_3 : Ball := (8288995585465, 1)
private theorem q3_3_eq : q3_3 = qBall (7362107) 250000000 := by decide +kernel
lemma q3_3_in : InBall q3_3 (((7362107 : ℚ) / 250000000) : ℝ) := by
  rw [q3_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (7362107) (by decide : 0 < 250000000)
def q3_4 : Ball := (-87689071837949, 1)
private theorem q3_4_eq : q3_4 = qBall (-62306833) 200000000 := by decide +kernel
lemma q3_4_in : InBall q3_4 (((-62306833 : ℚ) / 200000000) : ℝ) := by
  rw [q3_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-62306833) (by decide : 0 < 200000000)
def hv3 : List ℚ := [((11393211 : ℚ) / 62500000), ((451737103 : ℚ) / 500000000), ((-227289261 : ℚ) / 1000000000), ((7362107 : ℚ) / 250000000), ((-62306833 : ℚ) / 200000000)]
def tw4 : Ball := (30874473970284, 1)
private theorem tw4_eq : tw4 = qBall (54844083) 500000000 := by decide +kernel
lemma tw4_in : InBall tw4 (((54844083 : ℚ) / 500000000) : ℝ) := by
  rw [tw4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (54844083) (by decide : 0 < 500000000)
def tw5_4 : Ball := (6174894794056, 1)
private theorem tw5_4_eq : tw5_4 = qBall (54844083) 2500000000 := by decide +kernel
lemma tw5_4_in : InBall tw5_4 (((54844083 : ℚ) / 2500000000) : ℝ) := by
  rw [tw5_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (54844083) (by decide : 0 < 2500000000)
def tc2_4 : Ball := (0, 1)
private theorem tc2_4_eq : tc2_4 = qBall (0) 1 := by decide +kernel
lemma tc2_4_in : InBall tc2_4 ((0 : ℚ) : ℝ) := by
  rw [tc2_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q4_0 : Ball := (267704760356908, 1)
private theorem q4_0_eq : q4_0 = qBall (237769591) 250000000 := by decide +kernel
lemma q4_0_in : InBall q4_0 (((237769591 : ℚ) / 250000000) : ℝ) := by
  rw [q4_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (237769591) (by decide : 0 < 250000000)
def q4_1 : Ball := (38465806804374, 1)
private theorem q4_1_eq : q4_1 = qBall (68328999) 500000000 := by decide +kernel
lemma q4_1_in : InBall q4_1 (((68328999 : ℚ) / 500000000) : ℝ) := by
  rw [q4_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (68328999) (by decide : 0 < 500000000)
def q4_2 : Ball := (-11013239888561, 1)
private theorem q4_2_eq : q4_2 = qBall (-4890861) 125000000 := by decide +kernel
lemma q4_2_in : InBall q4_2 (((-4890861 : ℚ) / 125000000) : ℝ) := by
  rw [q4_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-4890861) (by decide : 0 < 125000000)
def q4_3 : Ball := (-38558440219211, 1)
private theorem q4_3_eq : q4_3 = qBall (-68493549) 500000000 := by decide +kernel
lemma q4_3_in : InBall q4_3 (((-68493549 : ℚ) / 500000000) : ℝ) := by
  rw [q4_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-68493549) (by decide : 0 < 500000000)
def q4_4 : Ball := (-66892905110282, 1)
private theorem q4_4_eq : q4_4 = qBall (-237651339) 1000000000 := by decide +kernel
lemma q4_4_in : InBall q4_4 (((-237651339 : ℚ) / 1000000000) : ℝ) := by
  rw [q4_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-237651339) (by decide : 0 < 1000000000)
def hv4 : List ℚ := [((237769591 : ℚ) / 250000000), ((68328999 : ℚ) / 500000000), ((-4890861 : ℚ) / 125000000), ((-68493549 : ℚ) / 500000000), ((-237651339 : ℚ) / 1000000000)]
def tw5 : Ball := (83096479674, 1)
private theorem tw5_eq : tw5 = qBall (147609) 500000000 := by decide +kernel
lemma tw5_in : InBall tw5 (((147609 : ℚ) / 500000000) : ℝ) := by
  rw [tw5_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (147609) (by decide : 0 < 500000000)
def tw5_5 : Ball := (16619295934, 1)
private theorem tw5_5_eq : tw5_5 = qBall (147609) 2500000000 := by decide +kernel
lemma tw5_5_in : InBall tw5_5 (((147609 : ℚ) / 2500000000) : ℝ) := by
  rw [tw5_5_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (147609) (by decide : 0 < 2500000000)
def tc2_5 : Ball := (0, 1)
private theorem tc2_5_eq : tc2_5 = qBall (0) 1 := by decide +kernel
lemma tc2_5_in : InBall tc2_5 ((0 : ℚ) : ℝ) := by
  rw [tc2_5_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q5_0 : Ball := (-22172889830682, 1)
private theorem q5_0_eq : q5_0 = qBall (-78773929) 1000000000 := by decide +kernel
lemma q5_0_in : InBall q5_0 (((-78773929 : ℚ) / 1000000000) : ℝ) := by
  rw [q5_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-78773929) (by decide : 0 < 1000000000)
def q5_1 : Ball := (263897160526751, 1)
private theorem q5_1_eq : q5_1 = qBall (234387763) 250000000 := by decide +kernel
lemma q5_1_in : InBall q5_1 (((234387763 : ℚ) / 250000000) : ℝ) := by
  rw [q5_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (234387763) (by decide : 0 < 250000000)
def q5_2 : Ball := (13997521471189, 1)
private theorem q5_2_eq : q5_2 = qBall (24864593) 500000000 := by decide +kernel
lemma q5_2_in : InBall q5_2 (((24864593 : ℚ) / 500000000) : ℝ) := by
  rw [q5_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (24864593) (by decide : 0 < 500000000)
def q5_3 : Ball := (94112320954861, 1)
private theorem q5_3_eq : q5_3 = qBall (33435413) 100000000 := by decide +kernel
lemma q5_3_in : InBall q5_3 (((33435413 : ℚ) / 100000000) : ℝ) := by
  rw [q5_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (33435413) (by decide : 0 < 100000000)
def q5_4 : Ball := (6461772063700, 1)
private theorem q5_4_eq : q5_4 = qBall (11478413) 500000000 := by decide +kernel
lemma q5_4_in : InBall q5_4 (((11478413 : ℚ) / 500000000) : ℝ) := by
  rw [q5_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (11478413) (by decide : 0 < 500000000)
def hv5 : List ℚ := [((-78773929 : ℚ) / 1000000000), ((234387763 : ℚ) / 250000000), ((24864593 : ℚ) / 500000000), ((33435413 : ℚ) / 100000000), ((11478413 : ℚ) / 500000000)]
def tw6 : Ball := (20997111713541, 1)
private theorem tw6_eq : tw6 = qBall (37298363) 500000000 := by decide +kernel
lemma tw6_in : InBall tw6 (((37298363 : ℚ) / 500000000) : ℝ) := by
  rw [tw6_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (37298363) (by decide : 0 < 500000000)
def tw5_6 : Ball := (4199422342708, 1)
private theorem tw5_6_eq : tw5_6 = qBall (37298363) 2500000000 := by decide +kernel
lemma tw5_6_in : InBall tw5_6 (((37298363 : ℚ) / 2500000000) : ℝ) := by
  rw [tw5_6_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (37298363) (by decide : 0 < 2500000000)
def tc2_6 : Ball := (0, 1)
private theorem tc2_6_eq : tc2_6 = qBall (0) 1 := by decide +kernel
lemma tc2_6_in : InBall tc2_6 ((0 : ℚ) : ℝ) := by
  rw [tc2_6_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q6_0 : Ball := (230248809207778, 1)
private theorem q6_0_eq : q6_0 = qBall (409004047) 500000000 := by decide +kernel
lemma q6_0_in : InBall q6_0 (((409004047 : ℚ) / 500000000) : ℝ) := by
  rw [q6_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (409004047) (by decide : 0 < 500000000)
def q6_1 : Ball := (-113774303967122, 1)
private theorem q6_1_eq : q6_1 = qBall (-202103763) 500000000 := by decide +kernel
lemma q6_1_in : InBall q6_1 (((-202103763 : ℚ) / 500000000) : ℝ) := by
  rw [q6_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-202103763) (by decide : 0 < 500000000)
def q6_2 : Ball := (7748935177150, 1)
private theorem q6_2_eq : q6_2 = qBall (6882437) 250000000 := by decide +kernel
lemma q6_2_in : InBall q6_2 (((6882437 : ℚ) / 250000000) : ℝ) := by
  rw [q6_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (6882437) (by decide : 0 < 250000000)
def q6_3 : Ball := (114656539993825, 1)
private theorem q6_3_eq : q6_3 = qBall (203670929) 500000000 := by decide +kernel
lemma q6_3_in : InBall q6_3 (((203670929 : ℚ) / 500000000) : ℝ) := by
  rw [q6_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (203670929) (by decide : 0 < 500000000)
def q6_4 : Ball := (-7930197180853, 1)
private theorem q6_4_eq : q6_4 = qBall (-704343) 25000000 := by decide +kernel
lemma q6_4_in : InBall q6_4 (((-704343 : ℚ) / 25000000) : ℝ) := by
  rw [q6_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-704343) (by decide : 0 < 25000000)
def hv6 : List ℚ := [((409004047 : ℚ) / 500000000), ((-202103763 : ℚ) / 500000000), ((6882437 : ℚ) / 250000000), ((203670929 : ℚ) / 500000000), ((-704343 : ℚ) / 25000000)]
def tw7 : Ball := (38465453271804, 1)
private theorem tw7_eq : tw7 = qBall (68328371) 500000000 := by decide +kernel
lemma tw7_in : InBall tw7 (((68328371 : ℚ) / 500000000) : ℝ) := by
  rw [tw7_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (68328371) (by decide : 0 < 500000000)
def tw5_7 : Ball := (7693090654360, 1)
private theorem tw5_7_eq : tw5_7 = qBall (68328371) 2500000000 := by decide +kernel
lemma tw5_7_in : InBall tw5_7 (((68328371 : ℚ) / 2500000000) : ℝ) := by
  rw [tw5_7_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (68328371) (by decide : 0 < 2500000000)
def tc2_7 : Ball := (0, 1)
private theorem tc2_7_eq : tc2_7 = qBall (0) 1 := by decide +kernel
lemma tc2_7_in : InBall tc2_7 ((0 : ℚ) : ℝ) := by
  rw [tc2_7_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q7_0 : Ball := (-141732287351118, 1)
private theorem q7_0_eq : q7_0 = qBall (-125883559) 250000000 := by decide +kernel
lemma q7_0_in : InBall q7_0 (((-125883559 : ℚ) / 250000000) : ℝ) := by
  rw [q7_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-125883559) (by decide : 0 < 250000000)
def q7_1 : Ball := (126683916490550, 1)
private theorem q7_1_eq : q7_1 = qBall (450071683) 1000000000 := by decide +kernel
lemma q7_1_in : InBall q7_1 (((450071683 : ℚ) / 1000000000) : ℝ) := by
  rw [q7_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (450071683) (by decide : 0 < 1000000000)
def q7_2 : Ball := (-155052451394278, 1)
private theorem q7_2_eq : q7_2 = qBall (-110171393) 200000000 := by decide +kernel
lemma q7_2_in : InBall q7_2 (((-110171393 : ℚ) / 200000000) : ℝ) := by
  rw [q7_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-110171393) (by decide : 0 < 200000000)
def q7_3 : Ball := (108434122146895, 1)
private theorem q7_3_eq : q7_3 = qBall (385235389) 1000000000 := by decide +kernel
lemma q7_3_in : InBall q7_3 (((385235389 : ℚ) / 1000000000) : ℝ) := by
  rw [q7_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (385235389) (by decide : 0 < 1000000000)
def q7_4 : Ball := (-85393706171794, 1)
private theorem q7_4_eq : q7_4 = qBall (-75844847) 250000000 := by decide +kernel
lemma q7_4_in : InBall q7_4 (((-75844847 : ℚ) / 250000000) : ℝ) := by
  rw [q7_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-75844847) (by decide : 0 < 250000000)
def hv7 : List ℚ := [((-125883559 : ℚ) / 250000000), ((450071683 : ℚ) / 1000000000), ((-110171393 : ℚ) / 200000000), ((385235389 : ℚ) / 1000000000), ((-75844847 : ℚ) / 250000000)]
def tw8 : Ball := (18041816986963, 1)
private theorem tw8_eq : tw8 = qBall (6409741) 100000000 := by decide +kernel
lemma tw8_in : InBall tw8 (((6409741 : ℚ) / 100000000) : ℝ) := by
  rw [tw8_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (6409741) (by decide : 0 < 100000000)
def tw5_8 : Ball := (3608363397392, 1)
private theorem tw5_8_eq : tw5_8 = qBall (6409741) 500000000 := by decide +kernel
lemma tw5_8_in : InBall tw5_8 (((6409741 : ℚ) / 500000000) : ℝ) := by
  rw [tw5_8_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (6409741) (by decide : 0 < 500000000)
def tc2_8 : Ball := (0, 1)
private theorem tc2_8_eq : tc2_8 = qBall (0) 1 := by decide +kernel
lemma tc2_8_in : InBall tc2_8 ((0 : ℚ) : ℝ) := by
  rw [tc2_8_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q8_0 : Ball := (-73118892622866, 1)
private theorem q8_0_eq : q8_0 = qBall (-25977049) 100000000 := by decide +kernel
lemma q8_0_in : InBall q8_0 (((-25977049 : ℚ) / 100000000) : ℝ) := by
  rw [q8_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-25977049) (by decide : 0 < 100000000)
def q8_1 : Ball := (-17625031640924, 1)
private theorem q8_1_eq : q8_1 = qBall (-62616691) 1000000000 := by decide +kernel
lemma q8_1_in : InBall q8_1 (((-62616691 : ℚ) / 1000000000) : ℝ) := by
  rw [q8_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-62616691) (by decide : 0 < 1000000000)
def q8_2 : Ball := (153463072257508, 1)
private theorem q8_2_eq : q8_2 = qBall (136302589) 250000000 := by decide +kernel
lemma q8_2_in : InBall q8_2 (((136302589 : ℚ) / 250000000) : ℝ) := by
  rw [q8_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (136302589) (by decide : 0 < 250000000)
def q8_3 : Ball := (-157330419092123, 1)
private theorem q8_3_eq : q8_3 = qBall (-139737483) 250000000 := by decide +kernel
lemma q8_3_in : InBall q8_3 (((-139737483 : ℚ) / 250000000) : ℝ) := by
  rw [q8_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-139737483) (by decide : 0 < 250000000)
def q8_4 : Ball := (158957142077002, 1)
private theorem q8_4_eq : q8_4 = qBall (564729213) 1000000000 := by decide +kernel
lemma q8_4_in : InBall q8_4 (((564729213 : ℚ) / 1000000000) : ℝ) := by
  rw [q8_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (564729213) (by decide : 0 < 1000000000)
def hv8 : List ℚ := [((-25977049 : ℚ) / 100000000), ((-62616691 : ℚ) / 1000000000), ((136302589 : ℚ) / 250000000), ((-139737483 : ℚ) / 250000000), ((564729213 : ℚ) / 1000000000)]
def tw9 : Ball := (18159666337587, 1)
private theorem tw9_eq : tw9 = qBall (12903219) 200000000 := by decide +kernel
lemma tw9_in : InBall tw9 (((12903219 : ℚ) / 200000000) : ℝ) := by
  rw [tw9_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (12903219) (by decide : 0 < 200000000)
def tw5_9 : Ball := (3631933267517, 1)
private theorem tw5_9_eq : tw5_9 = qBall (12903219) 1000000000 := by decide +kernel
lemma tw5_9_in : InBall tw5_9 (((12903219 : ℚ) / 1000000000) : ℝ) := by
  rw [tw5_9_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (12903219) (by decide : 0 < 1000000000)
def tc2_9 : Ball := (0, 1)
private theorem tc2_9_eq : tc2_9 = qBall (0) 1 := by decide +kernel
lemma tc2_9_in : InBall tc2_9 ((0 : ℚ) : ℝ) := by
  rw [tc2_9_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q9_0 : Ball := (-261110772741248, 1)
private theorem q9_0_eq : q9_0 = qBall (-463825907) 500000000 := by decide +kernel
lemma q9_0_in : InBall q9_0 (((-463825907 : ℚ) / 500000000) : ℝ) := by
  rw [q9_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-463825907) (by decide : 0 < 500000000)
def q9_1 : Ball := (-15396340641352, 1)
private theorem q9_1_eq : q9_1 = qBall (-5469879) 100000000 := by decide +kernel
lemma q9_1_in : InBall q9_1 (((-5469879 : ℚ) / 100000000) : ℝ) := by
  rw [q9_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-5469879) (by decide : 0 < 100000000)
def q9_2 : Ball := (74192877285003, 1)
private theorem q9_2_eq : q9_2 = qBall (5271721) 20000000 := by decide +kernel
lemma q9_2_in : InBall q9_2 (((5271721 : ℚ) / 20000000) : ℝ) := by
  rw [q9_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (5271721) (by decide : 0 < 20000000)
def q9_3 : Ball := (-59922177874992, 1)
private theorem q9_3_eq : q9_3 = qBall (-212886341) 1000000000 := by decide +kernel
lemma q9_3_in : InBall q9_3 (((-212886341 : ℚ) / 1000000000) : ℝ) := by
  rw [q9_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-212886341) (by decide : 0 < 1000000000)
def q9_4 : Ball := (-41437050466084, 1)
private theorem q9_4_eq : q9_4 = qBall (-18401747) 125000000 := by decide +kernel
lemma q9_4_in : InBall q9_4 (((-18401747 : ℚ) / 125000000) : ℝ) := by
  rw [q9_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-18401747) (by decide : 0 < 125000000)
def hv9 : List ℚ := [((-463825907 : ℚ) / 500000000), ((-5469879 : ℚ) / 100000000), ((5271721 : ℚ) / 20000000), ((-212886341 : ℚ) / 1000000000), ((-18401747 : ℚ) / 125000000)]
def tw10 : Ball := (18204687134212, 1)
private theorem tw10_eq : tw10 = qBall (64676041) 1000000000 := by decide +kernel
lemma tw10_in : InBall tw10 (((64676041 : ℚ) / 1000000000) : ℝ) := by
  rw [tw10_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (64676041) (by decide : 0 < 1000000000)
def tw5_10 : Ball := (3640937426842, 1)
private theorem tw5_10_eq : tw5_10 = qBall (64676041) 5000000000 := by decide +kernel
lemma tw5_10_in : InBall tw5_10 (((64676041 : ℚ) / 5000000000) : ℝ) := by
  rw [tw5_10_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (64676041) (by decide : 0 < 5000000000)
def tc2_10 : Ball := (0, 1)
private theorem tc2_10_eq : tc2_10 = qBall (0) 1 := by decide +kernel
lemma tc2_10_in : InBall tc2_10 ((0 : ℚ) : ℝ) := by
  rw [tc2_10_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q10_0 : Ball := (259916202510236, 1)
private theorem q10_0_eq : q10_0 = qBall (115425981) 125000000 := by decide +kernel
lemma q10_0_in : InBall q10_0 (((115425981 : ℚ) / 125000000) : ℝ) := by
  rw [q10_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (115425981) (by decide : 0 < 125000000)
def q10_1 : Ball := (17855513484953, 1)
private theorem q10_1_eq : q10_1 = qBall (63435527) 1000000000 := by decide +kernel
lemma q10_1_in : InBall q10_1 (((63435527 : ℚ) / 1000000000) : ℝ) := by
  rw [q10_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (63435527) (by decide : 0 < 1000000000)
def q10_2 : Ball := (51839410842187, 1)
private theorem q10_2_eq : q10_2 = qBall (23021323) 125000000 := by decide +kernel
lemma q10_2_in : InBall q10_2 (((23021323 : ℚ) / 125000000) : ℝ) := by
  rw [q10_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (23021323) (by decide : 0 < 125000000)
def q10_3 : Ball := (-33692902615337, 1)
private theorem q10_3_eq : q10_3 = qBall (-29925309) 250000000 := by decide +kernel
lemma q10_3_in : InBall q10_3 (((-29925309 : ℚ) / 250000000) : ℝ) := by
  rw [q10_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-29925309) (by decide : 0 < 250000000)
def q10_4 : Ball := (-86777731017179, 1)
private theorem q10_4_eq : q10_4 = qBall (-19268527) 62500000 := by decide +kernel
lemma q10_4_in : InBall q10_4 (((-19268527 : ℚ) / 62500000) : ℝ) := by
  rw [q10_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-19268527) (by decide : 0 < 62500000)
def hv10 : List ℚ := [((115425981 : ℚ) / 125000000), ((63435527 : ℚ) / 1000000000), ((23021323 : ℚ) / 125000000), ((-29925309 : ℚ) / 250000000), ((-19268527 : ℚ) / 62500000)]
def tw11 : Ball := (1306600649441, 1)
private theorem tw11_eq : tw11 = qBall (2320989) 500000000 := by decide +kernel
lemma tw11_in : InBall tw11 (((2320989 : ℚ) / 500000000) : ℝ) := by
  rw [tw11_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (2320989) (by decide : 0 < 500000000)
def tw5_11 : Ball := (261320129888, 1)
private theorem tw5_11_eq : tw5_11 = qBall (2320989) 2500000000 := by decide +kernel
lemma tw5_11_in : InBall tw5_11 (((2320989 : ℚ) / 2500000000) : ℝ) := by
  rw [tw5_11_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (2320989) (by decide : 0 < 2500000000)
def tc2_11 : Ball := (0, 1)
private theorem tc2_11_eq : tc2_11 = qBall (0) 1 := by decide +kernel
lemma tc2_11_in : InBall tc2_11 ((0 : ℚ) : ℝ) := by
  rw [tc2_11_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q11_0 : Ball := (-190318342295540, 1)
private theorem q11_0_eq : q11_0 = qBall (-338073289) 500000000 := by decide +kernel
lemma q11_0_in : InBall q11_0 (((-338073289 : ℚ) / 500000000) : ℝ) := by
  rw [q11_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-338073289) (by decide : 0 < 500000000)
def q11_1 : Ball := (147219723368360, 1)
private theorem q11_1_eq : q11_1 = qBall (20921181) 40000000 := by decide +kernel
lemma q11_1_in : InBall q11_1 (((20921181 : ℚ) / 40000000) : ℝ) := by
  rw [q11_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (20921181) (by decide : 0 < 40000000)
def q11_2 : Ball := (-137922923235807, 1)
private theorem q11_2_eq : q11_2 = qBall (-30625041) 62500000 := by decide +kernel
lemma q11_2_in : InBall q11_2 (((-30625041 : ℚ) / 62500000) : ℝ) := by
  rw [q11_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-30625041) (by decide : 0 < 62500000)
def q11_3 : Ball := (2480910030153, 1)
private theorem q11_3_eq : q11_3 = qBall (8813963) 1000000000 := by decide +kernel
lemma q11_3_in : InBall q11_3 (((8813963 : ℚ) / 1000000000) : ℝ) := by
  rw [q11_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (8813963) (by decide : 0 < 1000000000)
def q11_4 : Ball := (48005796813207, 1)
private theorem q11_4_eq : q11_4 = qBall (170550851) 1000000000 := by decide +kernel
lemma q11_4_in : InBall q11_4 (((170550851 : ℚ) / 1000000000) : ℝ) := by
  rw [q11_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (170550851) (by decide : 0 < 1000000000)
def hv11 : List ℚ := [((-338073289 : ℚ) / 500000000), ((20921181 : ℚ) / 40000000), ((-30625041 : ℚ) / 62500000), ((8813963 : ℚ) / 1000000000), ((170550851 : ℚ) / 1000000000)]
def tw12 : Ball := (85492014403634, 1)
private theorem tw12_eq : tw12 = qBall (303728649) 1000000000 := by decide +kernel
lemma tw12_in : InBall tw12 (((303728649 : ℚ) / 1000000000) : ℝ) := by
  rw [tw12_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (303728649) (by decide : 0 < 1000000000)
def tw5_12 : Ball := (17098402880726, 1)
private theorem tw5_12_eq : tw5_12 = qBall (303728649) 5000000000 := by decide +kernel
lemma tw5_12_in : InBall tw5_12 (((303728649 : ℚ) / 5000000000) : ℝ) := by
  rw [tw5_12_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (303728649) (by decide : 0 < 5000000000)
def tc2_12 : Ball := (0, 1)
private theorem tc2_12_eq : tc2_12 = qBall (0) 1 := by decide +kernel
lemma tc2_12_in : InBall tc2_12 ((0 : ℚ) : ℝ) := by
  rw [tc2_12_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q12_0 : Ball := (-54428689301326, 1)
private theorem q12_0_eq : q12_0 = qBall (-193369549) 1000000000 := by decide +kernel
lemma q12_0_in : InBall q12_0 (((-193369549 : ℚ) / 1000000000) : ℝ) := by
  rw [q12_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-193369549) (by decide : 0 < 1000000000)
def q12_1 : Ball := (149984155261255, 1)
private theorem q12_1_eq : q12_1 = qBall (13321269) 25000000 := by decide +kernel
lemma q12_1_in : InBall q12_1 (((13321269 : ℚ) / 25000000) : ℝ) := by
  rw [q12_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (13321269) (by decide : 0 < 25000000)
def q12_2 : Ball := (-217471162286531, 1)
private theorem q12_2_eq : q12_2 = qBall (-772612773) 1000000000 := by decide +kernel
lemma q12_2_in : InBall q12_2 (((-772612773 : ℚ) / 1000000000) : ℝ) := by
  rw [q12_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-772612773) (by decide : 0 < 1000000000)
def q12_3 : Ball := (75622113204098, 1)
private theorem q12_3_eq : q12_3 = qBall (67165929) 250000000 := by decide +kernel
lemma q12_3_in : InBall q12_3 (((67165929 : ℚ) / 250000000) : ℝ) := by
  rw [q12_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (67165929) (by decide : 0 < 250000000)
def q12_4 : Ball := (-27532218141775, 1)
private theorem q12_4_eq : q12_4 = qBall (-12226761) 125000000 := by decide +kernel
lemma q12_4_in : InBall q12_4 (((-12226761 : ℚ) / 125000000) : ℝ) := by
  rw [q12_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-12226761) (by decide : 0 < 125000000)
def hv12 : List ℚ := [((-193369549 : ℚ) / 1000000000), ((13321269 : ℚ) / 25000000), ((-772612773 : ℚ) / 1000000000), ((67165929 : ℚ) / 250000000), ((-12226761 : ℚ) / 125000000)]
def tw13 : Ball := (14018504023328, 1)
private theorem tw13_eq : tw13 = qBall (49803731) 1000000000 := by decide +kernel
lemma tw13_in : InBall tw13 (((49803731 : ℚ) / 1000000000) : ℝ) := by
  rw [tw13_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (49803731) (by decide : 0 < 1000000000)
def tw5_13 : Ball := (2803700804665, 1)
private theorem tw5_13_eq : tw5_13 = qBall (49803731) 5000000000 := by decide +kernel
lemma tw5_13_in : InBall tw5_13 (((49803731 : ℚ) / 5000000000) : ℝ) := by
  rw [tw5_13_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (49803731) (by decide : 0 < 5000000000)
def tc2_13 : Ball := (0, 1)
private theorem tc2_13_eq : tc2_13 = qBall (0) 1 := by decide +kernel
lemma tc2_13_in : InBall tc2_13 ((0 : ℚ) : ℝ) := by
  rw [tc2_13_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q13_0 : Ball := (-184202015182082, 1)
private theorem q13_0_eq : q13_0 = qBall (-654417019) 1000000000 := by decide +kernel
lemma q13_0_in : InBall q13_0 (((-654417019 : ℚ) / 1000000000) : ℝ) := by
  rw [q13_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-654417019) (by decide : 0 < 1000000000)
def q13_1 : Ball := (165317669561904, 1)
private theorem q13_1_eq : q13_1 = qBall (293663173) 500000000 := by decide +kernel
lemma q13_1_in : InBall q13_1 (((293663173 : ℚ) / 500000000) : ℝ) := by
  rw [q13_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (293663173) (by decide : 0 < 500000000)
def q13_2 : Ball := (109370881846912, 1)
private theorem q13_2_eq : q13_2 = qBall (97140857) 250000000 := by decide +kernel
lemma q13_2_in : InBall q13_2 (((97140857 : ℚ) / 250000000) : ℝ) := by
  rw [q13_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (97140857) (by decide : 0 < 250000000)
def q13_3 : Ball := (-60055622628176, 1)
private theorem q13_3_eq : q13_3 = qBall (-13335027) 62500000 := by decide +kernel
lemma q13_3_in : InBall q13_3 (((-13335027 : ℚ) / 62500000) : ℝ) := by
  rw [q13_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-13335027) (by decide : 0 < 62500000)
def q13_4 : Ball := (48981431585208, 1)
private theorem q13_4_eq : q13_4 = qBall (87008501) 500000000 := by decide +kernel
lemma q13_4_in : InBall q13_4 (((87008501 : ℚ) / 500000000) : ℝ) := by
  rw [q13_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (87008501) (by decide : 0 < 500000000)
def hv13 : List ℚ := [((-654417019 : ℚ) / 1000000000), ((293663173 : ℚ) / 500000000), ((97140857 : ℚ) / 250000000), ((-13335027 : ℚ) / 62500000), ((87008501 : ℚ) / 500000000)]
def tw14 : Ball := (6699568035000, 1)
private theorem tw14_eq : tw14 = qBall (23801647) 1000000000 := by decide +kernel
lemma tw14_in : InBall tw14 (((23801647 : ℚ) / 1000000000) : ℝ) := by
  rw [tw14_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (23801647) (by decide : 0 < 1000000000)
def tw5_14 : Ball := (1339913607000, 1)
private theorem tw5_14_eq : tw5_14 = qBall (23801647) 5000000000 := by decide +kernel
lemma tw5_14_in : InBall tw5_14 (((23801647 : ℚ) / 5000000000) : ℝ) := by
  rw [tw5_14_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (23801647) (by decide : 0 < 5000000000)
def tc2_14 : Ball := (0, 1)
private theorem tc2_14_eq : tc2_14 = qBall (0) 1 := by decide +kernel
lemma tc2_14_in : InBall tc2_14 ((0 : ℚ) : ℝ) := by
  rw [tc2_14_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (0) (by decide : 0 < 1)
def q14_0 : Ball := (-43385783076120, 1)
private theorem q14_0_eq : q14_0 = qBall (-30827453) 200000000 := by decide +kernel
lemma q14_0_in : InBall q14_0 (((-30827453 : ℚ) / 200000000) : ℝ) := by
  rw [q14_0_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-30827453) (by decide : 0 < 200000000)
def q14_1 : Ball := (258521288242427, 1)
private theorem q14_1_eq : q14_1 = qBall (918452117) 1000000000 := by decide +kernel
lemma q14_1_in : InBall q14_1 (((918452117 : ℚ) / 1000000000) : ℝ) := by
  rw [q14_1_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (918452117) (by decide : 0 < 1000000000)
def q14_2 : Ball := (-82890594239902, 1)
private theorem q14_2_eq : q14_2 = qBall (-73621637) 250000000 := by decide +kernel
lemma q14_2_in : InBall q14_2 (((-73621637 : ℚ) / 250000000) : ℝ) := by
  rw [q14_2_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-73621637) (by decide : 0 < 250000000)
def q14_3 : Ball := (-17920082718711, 1)
private theorem q14_3_eq : q14_3 = qBall (-63664923) 1000000000 := by decide +kernel
lemma q14_3_in : InBall q14_3 (((-63664923 : ℚ) / 1000000000) : ℝ) := by
  rw [q14_3_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (-63664923) (by decide : 0 < 1000000000)
def q14_4 : Ball := (57624647103315, 1)
private theorem q14_4_eq : q14_4 = qBall (6397621) 31250000 := by decide +kernel
lemma q14_4_in : InBall q14_4 (((6397621 : ℚ) / 31250000) : ℝ) := by
  rw [q14_4_eq]
  simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using inBall_qBall (6397621) (by decide : 0 < 31250000)
def hv14 : List ℚ := [((-30827453 : ℚ) / 200000000), ((918452117 : ℚ) / 1000000000), ((-73621637 : ℚ) / 250000000), ((-63664923 : ℚ) / 1000000000), ((6397621 : ℚ) / 31250000)]

abbrev D1 := Ball × Ball
abbrev D2 := Ball × Ball × Ball
abbrev P12 := Ball × Ball × Ball

structure P2 where
  v : Ball
  ga : Ball
  gb : Ball
  haa : Ball
  hab : Ball
  hbb : Ball

structure J1 where
  v : Ball
  g0 : Ball
  g1 : Ball
  g2 : Ball

structure J2 where
  v : Ball
  g0 : Ball
  g1 : Ball
  g2 : Ball
  h00 : Ball
  h01 : Ball
  h02 : Ball
  h11 : Ball
  h12 : Ball
  h22 : Ball

structure HMat where
  h00 : Ball
  h01 : Ball
  h02 : Ball
  h11 : Ball
  h12 : Ball
  h22 : Ball

structure Leg5 (α : Type) where
  p0 : α
  p1 : α
  p2 : α
  p3 : α
  p4 : α

structure Pow7 (α : Type) where
  p0 : α
  p1 : α
  p2 : α
  p3 : α
  p4 : α
  p5 : α
  p6 : α

structure D1R where
  v : ℝ → ℝ
  g : ℝ → ℝ
  h : ℝ → ℝ

def Has1D (d : D1R) : Prop :=
  (∀ u, HasDerivAt d.v (d.g u) u) ∧ (∀ u, HasDerivAt d.g (d.h u) u)

def HasLeg1D (L : Leg5 D1R) : Prop :=
  Has1D L.p0 ∧ Has1D L.p1 ∧ Has1D L.p2 ∧ Has1D L.p3 ∧ Has1D L.p4

structure P2R where
  v : ℝ → ℝ → ℝ
  ga : ℝ → ℝ → ℝ
  gb : ℝ → ℝ → ℝ
  haa : ℝ → ℝ → ℝ
  hab : ℝ → ℝ → ℝ
  hbb : ℝ → ℝ → ℝ

def InD1 (b : D1) (v g : ℝ) : Prop := InBall b.1 v ∧ InBall b.2 g
def InD2 (b : D2) (v g h : ℝ) : Prop := InBall b.1 v ∧ InBall b.2.1 g ∧ InBall b.2.2 h

def InLeg1 (L : Leg5 D1) (lr : Leg5 D1R) (u : ℝ) : Prop :=
  InD1 L.p0 (lr.p0.v u) (lr.p0.g u) ∧ InD1 L.p1 (lr.p1.v u) (lr.p1.g u) ∧
  InD1 L.p2 (lr.p2.v u) (lr.p2.g u) ∧ InD1 L.p3 (lr.p3.v u) (lr.p3.g u) ∧
  InD1 L.p4 (lr.p4.v u) (lr.p4.g u)

def InLeg2 (L : Leg5 D2) (lr : Leg5 D1R) (u : ℝ) : Prop :=
  InD2 L.p0 (lr.p0.v u) (lr.p0.g u) (lr.p0.h u) ∧ InD2 L.p1 (lr.p1.v u) (lr.p1.g u) (lr.p1.h u) ∧
  InD2 L.p2 (lr.p2.v u) (lr.p2.g u) (lr.p2.h u) ∧ InD2 L.p3 (lr.p3.v u) (lr.p3.g u) (lr.p3.h u) ∧
  InD2 L.p4 (lr.p4.v u) (lr.p4.g u) (lr.p4.h u)

def InP12 (p : P12) (A : P2R) (ua ub : ℝ) : Prop :=
  InBall p.1 (A.v ua ub) ∧ InBall p.2.1 (A.ga ua ub) ∧ InBall p.2.2 (A.gb ua ub)

def InP2 (p : P2) (A : P2R) (ua ub : ℝ) : Prop :=
  InBall p.v (A.v ua ub) ∧ InBall p.ga (A.ga ua ub) ∧ InBall p.gb (A.gb ua ub) ∧
  InBall p.haa (A.haa ua ub) ∧ InBall p.hab (A.hab ua ub) ∧ InBall p.hbb (A.hbb ua ub)

def InJ1 (b : J1) (A : J2R) (x : ℝ × ℝ × ℝ) : Prop :=
  InBall b.v (A.v x) ∧ InBall b.g0 (A.g0 x) ∧ InBall b.g1 (A.g1 x) ∧ InBall b.g2 (A.g2 x)

def InJ2 (b : J2) (A : J2R) (x : ℝ × ℝ × ℝ) : Prop :=
  InBall b.v (A.v x) ∧ InBall b.g0 (A.g0 x) ∧ InBall b.g1 (A.g1 x) ∧ InBall b.g2 (A.g2 x) ∧
  InBall b.h00 (A.h00 x) ∧ InBall b.h01 (A.h01 x) ∧ InBall b.h02 (A.h02 x) ∧
  InBall b.h11 (A.h11 x) ∧ InBall b.h12 (A.h12 x) ∧ InBall b.h22 (A.h22 x)

def InHMat (b : HMat) (A : J2R) (x : ℝ × ℝ × ℝ) : Prop :=
  InBall b.h00 (A.h00 x) ∧ InBall b.h01 (A.h01 x) ∧ InBall b.h02 (A.h02 x) ∧
  InBall b.h11 (A.h11 x) ∧ InBall b.h12 (A.h12 x) ∧ InBall b.h22 (A.h22 x)

-- D1 & D2 & D1R ops
noncomputable def d1rConst (c : ℝ) : D1R := ⟨fun _ => c, fun _ => 0, fun _ => 0⟩
noncomputable def d1rAdd (a b : D1R) : D1R := ⟨fun u => a.v u + b.v u, fun u => a.g u + b.g u, fun u => a.h u + b.h u⟩
noncomputable def d1rSub (a b : D1R) : D1R := ⟨fun u => a.v u - b.v u, fun u => a.g u - b.g u, fun u => a.h u - b.h u⟩
noncomputable def d1rSc (c : ℝ) (a : D1R) : D1R := ⟨fun u => c * a.v u, fun u => c * a.g u, fun u => c * a.h u⟩
noncomputable def d1rMul (a b : D1R) : D1R :=
  ⟨fun u => a.v u * b.v u,
   fun u => a.g u * b.v u + a.v u * b.g u,
   fun u => a.h u * b.v u + a.v u * b.h u + 2 * (a.g u * b.g u)⟩

lemma has1D_const (c : ℝ) : Has1D (d1rConst c) :=
  ⟨fun u => hasDerivAt_const u c, fun u => hasDerivAt_const u 0⟩
lemma has1D_add {a b : D1R} (ha : Has1D a) (hb : Has1D b) : Has1D (d1rAdd a b) :=
  ⟨fun u => (ha.1 u).add (hb.1 u), fun u => (ha.2 u).add (hb.2 u)⟩
lemma has1D_sub {a b : D1R} (ha : Has1D a) (hb : Has1D b) : Has1D (d1rSub a b) :=
  ⟨fun u => (ha.1 u).sub (hb.1 u), fun u => (ha.2 u).sub (hb.2 u)⟩
lemma has1D_sc (c : ℝ) {a : D1R} (ha : Has1D a) : Has1D (d1rSc c a) :=
  ⟨fun u => (ha.1 u).const_mul c, fun u => (ha.2 u).const_mul c⟩
lemma has1D_mul {a b : D1R} (ha : Has1D a) (hb : Has1D b) : Has1D (d1rMul a b) := by
  refine ⟨fun u => (ha.1 u).mul (hb.1 u), fun u => ?_⟩
  have h1 := ((ha.2 u).mul (hb.1 u)).add ((ha.1 u).mul (hb.2 u))
  have h2 : (d1rMul a b).g = fun t => a.g t * b.v t + a.v t * b.g t := rfl
  rw [h2]
  convert h1 using 1
  dsimp only [d1rMul]
  ring

@[inline] def d1Add (a b : D1) : D1 := (bAdd a.1 b.1, bAdd a.2 b.2)
@[inline] def d1Sub (a b : D1) : D1 := (bSub a.1 b.1, bSub a.2 b.2)
@[inline] def d1Sc (c : Ball) (a : D1) : D1 := (bMul c a.1, bMul c a.2)
@[inline] def d1Mul (a b : D1) : D1 := (bMul a.1 b.1, bAdd (bMul a.2 b.1) (bMul a.1 b.2))

lemma inD1_add {a b : D1} {va ga vb gb : ℝ} (ha : InD1 a va ga) (hb : InD1 b vb gb) :
    InD1 (d1Add a b) (va + vb) (ga + gb) := ⟨inBall_add ha.1 hb.1, inBall_add ha.2 hb.2⟩
lemma inD1_sub {a b : D1} {va ga vb gb : ℝ} (ha : InD1 a va ga) (hb : InD1 b vb gb) :
    InD1 (d1Sub a b) (va - vb) (ga - gb) := ⟨inBall_sub ha.1 hb.1, inBall_sub ha.2 hb.2⟩
lemma inD1_sc {c : Ball} {cv : ℝ} (hc : InBall c cv) {a : D1} {va ga : ℝ} (ha : InD1 a va ga) :
    InD1 (d1Sc c a) (cv * va) (cv * ga) := ⟨inBall_mul hc ha.1, inBall_mul hc ha.2⟩
lemma inD1_mul {a b : D1} {va ga vb gb : ℝ} (ha : InD1 a va ga) (hb : InD1 b vb gb) :
    InD1 (d1Mul a b) (va * vb) (ga * vb + va * gb) :=
  ⟨inBall_mul ha.1 hb.1, inBall_add (inBall_mul ha.2 hb.1) (inBall_mul ha.1 hb.2)⟩

@[inline] def d2Add (a b : D2) : D2 := (bAdd a.1 b.1, bAdd a.2.1 b.2.1, bAdd a.2.2 b.2.2)
@[inline] def d2Sub (a b : D2) : D2 := (bSub a.1 b.1, bSub a.2.1 b.2.1, bSub a.2.2 b.2.2)
@[inline] def d2Sc (c : Ball) (a : D2) : D2 := (bMul c a.1, bMul c a.2.1, bMul c a.2.2)
@[inline] def d2Mul (a b : D2) : D2 :=
  (bMul a.1 b.1, bAdd (bMul a.2.1 b.1) (bMul a.1 b.2.1),
   bAdd (bAdd (bMul a.2.2 b.1) (bMul a.1 b.2.2)) (bMul twoB (bMul a.2.1 b.2.1)))

lemma inD2_add {a b : D2} {va ga ha' vb gb hb' : ℝ} (ha : InD2 a va ga ha') (hb : InD2 b vb gb hb') :
    InD2 (d2Add a b) (va + vb) (ga + gb) (ha' + hb') :=
  ⟨inBall_add ha.1 hb.1, inBall_add ha.2.1 hb.2.1, inBall_add ha.2.2 hb.2.2⟩
lemma inD2_sub {a b : D2} {va ga ha' vb gb hb' : ℝ} (ha : InD2 a va ga ha') (hb : InD2 b vb gb hb') :
    InD2 (d2Sub a b) (va - vb) (ga - gb) (ha' - hb') :=
  ⟨inBall_sub ha.1 hb.1, inBall_sub ha.2.1 hb.2.1, inBall_sub ha.2.2 hb.2.2⟩
lemma inD2_sc {c : Ball} {cv : ℝ} (hc : InBall c cv) {a : D2} {va ga ha' : ℝ} (ha : InD2 a va ga ha') :
    InD2 (d2Sc c a) (cv * va) (cv * ga) (cv * ha') :=
  ⟨inBall_mul hc ha.1, inBall_mul hc ha.2.1, inBall_mul hc ha.2.2⟩
lemma inD2_mul {a b : D2} {va ga ha' vb gb hb' : ℝ} (ha : InD2 a va ga ha') (hb : InD2 b vb gb hb') :
    InD2 (d2Mul a b) (va * vb) (ga * vb + va * gb) (ha' * vb + va * hb' + 2 * (ga * gb)) :=
  ⟨inBall_mul ha.1 hb.1, inBall_add (inBall_mul ha.2.1 hb.1) (inBall_mul ha.1 hb.2.1),
   inBall_add (inBall_add (inBall_mul ha.2.2 hb.1) (inBall_mul ha.1 hb.2.2)) (inBall_mul twoB_in (inBall_mul ha.2.1 hb.2.1))⟩

-- Lift D1R to J2R
noncomputable def liftD0 (d : D1R) : J2R :=
  ⟨fun x => d.v x.1, fun x => d.g x.1, fun _ => 0, fun _ => 0,
   fun x => d.h x.1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
noncomputable def liftD1 (d : D1R) : J2R :=
  ⟨fun x => d.v x.2.1, fun _ => 0, fun x => d.g x.2.1, fun _ => 0,
   fun _ => 0, fun _ => 0, fun _ => 0, fun x => d.h x.2.1, fun _ => 0, fun _ => 0⟩
noncomputable def liftD2 (d : D1R) : J2R :=
  ⟨fun x => d.v x.2.2, fun _ => 0, fun _ => 0, fun x => d.g x.2.2,
   fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun x => d.h x.2.2⟩

lemma hasJ2_liftD0 {d : D1R} {c δ : ℝ × ℝ × ℝ} (hd : Has1D d) : HasJ2 (liftD0 d) c δ :=
  hasJ2_of_1d0 d.v d.g d.h hd.1 hd.2 c δ
lemma hasJ2_liftD1 {d : D1R} {c δ : ℝ × ℝ × ℝ} (hd : Has1D d) : HasJ2 (liftD1 d) c δ :=
  hasJ2_of_1d1 d.v d.g d.h hd.1 hd.2 c δ
lemma hasJ2_liftD2 {d : D1R} {c δ : ℝ × ℝ × ℝ} (hd : Has1D d) : HasJ2 (liftD2 d) c δ :=
  hasJ2_of_1d2 d.v d.g d.h hd.1 hd.2 c δ

@[inline] def lift10 (x : D1) : J1 := ⟨x.1, x.2, zeroB, zeroB⟩
@[inline] def lift11 (x : D1) : J1 := ⟨x.1, zeroB, x.2, zeroB⟩
@[inline] def lift12 (x : D1) : J1 := ⟨x.1, zeroB, zeroB, x.2⟩
lemma inJ1_lift10 {b : D1} {d : D1R} {x : ℝ × ℝ × ℝ} (hb : InD1 b (d.v x.1) (d.g x.1)) :
    InJ1 (lift10 b) (liftD0 d) x := ⟨hb.1, hb.2, zeroB_in, zeroB_in⟩
lemma inJ1_lift11 {b : D1} {d : D1R} {x : ℝ × ℝ × ℝ} (hb : InD1 b (d.v x.2.1) (d.g x.2.1)) :
    InJ1 (lift11 b) (liftD1 d) x := ⟨hb.1, zeroB_in, hb.2, zeroB_in⟩
lemma inJ1_lift12 {b : D1} {d : D1R} {x : ℝ × ℝ × ℝ} (hb : InD1 b (d.v x.2.2) (d.g x.2.2)) :
    InJ1 (lift12 b) (liftD2 d) x := ⟨hb.1, zeroB_in, zeroB_in, hb.2⟩

@[inline] def lift20 (x : D2) : J2 := ⟨x.1, x.2.1, zeroB, zeroB, x.2.2, zeroB, zeroB, zeroB, zeroB, zeroB⟩
@[inline] def lift21 (x : D2) : J2 := ⟨x.1, zeroB, x.2.1, zeroB, zeroB, zeroB, zeroB, x.2.2, zeroB, zeroB⟩
@[inline] def lift22 (x : D2) : J2 := ⟨x.1, zeroB, zeroB, x.2.1, zeroB, zeroB, zeroB, zeroB, zeroB, x.2.2⟩
lemma inJ2_lift20 {b : D2} {d : D1R} {x : ℝ × ℝ × ℝ} (hb : InD2 b (d.v x.1) (d.g x.1) (d.h x.1)) :
    InJ2 (lift20 b) (liftD0 d) x := ⟨hb.1, hb.2.1, zeroB_in, zeroB_in, hb.2.2, zeroB_in, zeroB_in, zeroB_in, zeroB_in, zeroB_in⟩
lemma inJ2_lift21 {b : D2} {d : D1R} {x : ℝ × ℝ × ℝ} (hb : InD2 b (d.v x.2.1) (d.g x.2.1) (d.h x.2.1)) :
    InJ2 (lift21 b) (liftD1 d) x := ⟨hb.1, zeroB_in, hb.2.1, zeroB_in, zeroB_in, zeroB_in, zeroB_in, hb.2.2, zeroB_in, zeroB_in⟩
lemma inJ2_lift22 {b : D2} {d : D1R} {x : ℝ × ℝ × ℝ} (hb : InD2 b (d.v x.2.2) (d.g x.2.2) (d.h x.2.2)) :
    InJ2 (lift22 b) (liftD2 d) x := ⟨hb.1, zeroB_in, zeroB_in, hb.2.1, zeroB_in, zeroB_in, zeroB_in, zeroB_in, zeroB_in, hb.2.2⟩

-- J1 and J2 arithmetic
@[inline] def j1Add (a b : J1) : J1 := ⟨bAdd a.v b.v, bAdd a.g0 b.g0, bAdd a.g1 b.g1, bAdd a.g2 b.g2⟩
@[inline] def j1Sub (a b : J1) : J1 := ⟨bSub a.v b.v, bSub a.g0 b.g0, bSub a.g1 b.g1, bSub a.g2 b.g2⟩
@[inline] def j1Sc (c : Ball) (a : J1) : J1 := ⟨bMul c a.v, bMul c a.g0, bMul c a.g1, bMul c a.g2⟩
@[inline] def j1Mul (a b : J1) : J1 :=
  ⟨bMul a.v b.v, bAdd (bMul a.g0 b.v) (bMul a.v b.g0), bAdd (bMul a.g1 b.v) (bMul a.v b.g1), bAdd (bMul a.g2 b.v) (bMul a.v b.g2)⟩

lemma inJ1_add {a b : J1} {A B : J2R} {x : ℝ × ℝ × ℝ} (ha : InJ1 a A x) (hb : InJ1 b B x) :
    InJ1 (j1Add a b) (j2rAdd A B) x := ⟨inBall_add ha.1 hb.1, inBall_add ha.2.1 hb.2.1, inBall_add ha.2.2.1 hb.2.2.1, inBall_add ha.2.2.2 hb.2.2.2⟩
lemma inJ1_sub {a b : J1} {A B : J2R} {x : ℝ × ℝ × ℝ} (ha : InJ1 a A x) (hb : InJ1 b B x) :
    InJ1 (j1Sub a b) (j2rSub A B) x := ⟨inBall_sub ha.1 hb.1, inBall_sub ha.2.1 hb.2.1, inBall_sub ha.2.2.1 hb.2.2.1, inBall_sub ha.2.2.2 hb.2.2.2⟩
lemma inJ1_sc {c : Ball} {cv : ℝ} (hc : InBall c cv) {a : J1} {A : J2R} {x : ℝ × ℝ × ℝ} (ha : InJ1 a A x) :
    InJ1 (j1Sc c a) (j2rScale cv A) x := ⟨inBall_mul hc ha.1, inBall_mul hc ha.2.1, inBall_mul hc ha.2.2.1, inBall_mul hc ha.2.2.2⟩
lemma inJ1_mul {a b : J1} {A B : J2R} {x : ℝ × ℝ × ℝ} (ha : InJ1 a A x) (hb : InJ1 b B x) :
    InJ1 (j1Mul a b) (j2rMul A B) x :=
  ⟨inBall_mul ha.1 hb.1, inBall_add (inBall_mul ha.2.1 hb.1) (inBall_mul ha.1 hb.2.1),
   inBall_add (inBall_mul ha.2.2.1 hb.1) (inBall_mul ha.1 hb.2.2.1), inBall_add (inBall_mul ha.2.2.2 hb.1) (inBall_mul ha.1 hb.2.2.2)⟩

@[inline] def j2Add (a b : J2) : J2 :=
  ⟨bAdd a.v b.v, bAdd a.g0 b.g0, bAdd a.g1 b.g1, bAdd a.g2 b.g2,
   bAdd a.h00 b.h00, bAdd a.h01 b.h01, bAdd a.h02 b.h02,
   bAdd a.h11 b.h11, bAdd a.h12 b.h12, bAdd a.h22 b.h22⟩
@[inline] def j2Sub (a b : J2) : J2 :=
  ⟨bSub a.v b.v, bSub a.g0 b.g0, bSub a.g1 b.g1, bSub a.g2 b.g2,
   bSub a.h00 b.h00, bSub a.h01 b.h01, bSub a.h02 b.h02,
   bSub a.h11 b.h11, bSub a.h12 b.h12, bSub a.h22 b.h22⟩
@[inline] def j2Sc (c : Ball) (a : J2) : J2 :=
  ⟨bMul c a.v, bMul c a.g0, bMul c a.g1, bMul c a.g2,
   bMul c a.h00, bMul c a.h01, bMul c a.h02, bMul c a.h11, bMul c a.h12, bMul c a.h22⟩
@[inline] def j2Mul (a b : J2) : J2 :=
  ⟨bMul a.v b.v,
   bAdd (bMul a.g0 b.v) (bMul a.v b.g0),
   bAdd (bMul a.g1 b.v) (bMul a.v b.g1),
   bAdd (bMul a.g2 b.v) (bMul a.v b.g2),
   bAdd (bAdd (bAdd (bMul a.h00 b.v) (bMul a.v b.h00)) (bMul a.g0 b.g0)) (bMul a.g0 b.g0),
   bAdd (bAdd (bAdd (bMul a.h01 b.v) (bMul a.v b.h01)) (bMul a.g0 b.g1)) (bMul a.g1 b.g0),
   bAdd (bAdd (bAdd (bMul a.h02 b.v) (bMul a.v b.h02)) (bMul a.g0 b.g2)) (bMul a.g2 b.g0),
   bAdd (bAdd (bAdd (bMul a.h11 b.v) (bMul a.v b.h11)) (bMul a.g1 b.g1)) (bMul a.g1 b.g1),
   bAdd (bAdd (bAdd (bMul a.h12 b.v) (bMul a.v b.h12)) (bMul a.g1 b.g2)) (bMul a.g2 b.g1),
   bAdd (bAdd (bAdd (bMul a.h22 b.v) (bMul a.v b.h22)) (bMul a.g2 b.g2)) (bMul a.g2 b.g2)⟩

lemma inJ2_add {a b : J2} {A B : J2R} {x : ℝ × ℝ × ℝ} (ha : InJ2 a A x) (hb : InJ2 b B x) :
    InJ2 (j2Add a b) (j2rAdd A B) x :=
  ⟨inBall_add ha.1 hb.1, inBall_add ha.2.1 hb.2.1, inBall_add ha.2.2.1 hb.2.2.1, inBall_add ha.2.2.2.1 hb.2.2.2.1,
   inBall_add ha.2.2.2.2.1 hb.2.2.2.2.1, inBall_add ha.2.2.2.2.2.1 hb.2.2.2.2.2.1, inBall_add ha.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1,
   inBall_add ha.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1, inBall_add ha.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1,
   inBall_add ha.2.2.2.2.2.2.2.2.2 hb.2.2.2.2.2.2.2.2.2⟩
lemma inJ2_sub {a b : J2} {A B : J2R} {x : ℝ × ℝ × ℝ} (ha : InJ2 a A x) (hb : InJ2 b B x) :
    InJ2 (j2Sub a b) (j2rSub A B) x :=
  ⟨inBall_sub ha.1 hb.1, inBall_sub ha.2.1 hb.2.1, inBall_sub ha.2.2.1 hb.2.2.1, inBall_sub ha.2.2.2.1 hb.2.2.2.1,
   inBall_sub ha.2.2.2.2.1 hb.2.2.2.2.1, inBall_sub ha.2.2.2.2.2.1 hb.2.2.2.2.2.1, inBall_sub ha.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1,
   inBall_sub ha.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1, inBall_sub ha.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1,
   inBall_sub ha.2.2.2.2.2.2.2.2.2 hb.2.2.2.2.2.2.2.2.2⟩
lemma inJ2_sc {c : Ball} {cv : ℝ} (hc : InBall c cv) {a : J2} {A : J2R} {x : ℝ × ℝ × ℝ} (ha : InJ2 a A x) :
    InJ2 (j2Sc c a) (j2rScale cv A) x :=
  ⟨inBall_mul hc ha.1, inBall_mul hc ha.2.1, inBall_mul hc ha.2.2.1, inBall_mul hc ha.2.2.2.1,
   inBall_mul hc ha.2.2.2.2.1, inBall_mul hc ha.2.2.2.2.2.1, inBall_mul hc ha.2.2.2.2.2.2.1,
   inBall_mul hc ha.2.2.2.2.2.2.2.1, inBall_mul hc ha.2.2.2.2.2.2.2.2.1, inBall_mul hc ha.2.2.2.2.2.2.2.2.2⟩
lemma inJ2_mul {a b : J2} {A B : J2R} {x : ℝ × ℝ × ℝ} (ha : InJ2 a A x) (hb : InJ2 b B x) :
    InJ2 (j2Mul a b) (j2rMul A B) x := by
  dsimp only [j2Mul, j2rMul]
  rcases ha with ⟨hav, hag0, hag1, hag2, hah00, hah01, hah02, hah11, hah12, hah22⟩
  rcases hb with ⟨hbv, hbg0, hbg1, hbg2, hbh00, hbh01, hbh02, hbh11, hbh12, hbh22⟩
  refine ⟨inBall_mul hav hbv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inBall_add (inBall_mul hag0 hbv) (inBall_mul hav hbg0)
  · exact inBall_add (inBall_mul hag1 hbv) (inBall_mul hav hbg1)
  · exact inBall_add (inBall_mul hag2 hbv) (inBall_mul hav hbg2)
  · exact inBall_add (inBall_add (inBall_add (inBall_mul hah00 hbv) (inBall_mul hav hbh00)) (inBall_mul hag0 hbg0)) (inBall_mul hag0 hbg0)
  · exact inBall_add (inBall_add (inBall_add (inBall_mul hah01 hbv) (inBall_mul hav hbh01)) (inBall_mul hag0 hbg1)) (inBall_mul hag1 hbg0)
  · exact inBall_add (inBall_add (inBall_add (inBall_mul hah02 hbv) (inBall_mul hav hbh02)) (inBall_mul hag0 hbg2)) (inBall_mul hag2 hbg0)
  · exact inBall_add (inBall_add (inBall_add (inBall_mul hah11 hbv) (inBall_mul hav hbh11)) (inBall_mul hag1 hbg1)) (inBall_mul hag1 hbg1)
  · exact inBall_add (inBall_add (inBall_add (inBall_mul hah12 hbv) (inBall_mul hav hbh12)) (inBall_mul hag1 hbg2)) (inBall_mul hag2 hbg1)
  · exact inBall_add (inBall_add (inBall_add (inBall_mul hah22 hbv) (inBall_mul hav hbh22)) (inBall_mul hag2 hbg2)) (inBall_mul hag2 hbg2)

@[inline] def hAdd (a b : HMat) : HMat :=
  ⟨bAdd a.h00 b.h00, bAdd a.h01 b.h01, bAdd a.h02 b.h02, bAdd a.h11 b.h11, bAdd a.h12 b.h12, bAdd a.h22 b.h22⟩
lemma inHMat_add {a b : HMat} {A B : J2R} {x : ℝ × ℝ × ℝ} (ha : InHMat a A x) (hb : InHMat b B x) :
    InHMat (hAdd a b) (j2rAdd A B) x :=
  ⟨inBall_add ha.1 hb.1, inBall_add ha.2.1 hb.2.1, inBall_add ha.2.2.1 hb.2.2.1,
   inBall_add ha.2.2.2.1 hb.2.2.2.1, inBall_add ha.2.2.2.2.1 hb.2.2.2.2.1, inBall_add ha.2.2.2.2.2 hb.2.2.2.2.2⟩

-- Pair P12/P2/P2R helpers
noncomputable def mkP2R (a b : D1R) : P2R :=
  ⟨fun u v => a.v u * b.v v, fun u v => a.g u * b.v v, fun u v => a.v u * b.g v,
   fun u v => a.h u * b.v v, fun u v => a.g u * b.g v, fun u v => a.v u * b.h v⟩
noncomputable def p2rAdd (p q : P2R) : P2R :=
  ⟨fun u v => p.v u v + q.v u v, fun u v => p.ga u v + q.ga u v, fun u v => p.gb u v + q.gb u v,
   fun u v => p.haa u v + q.haa u v, fun u v => p.hab u v + q.hab u v, fun u v => p.hbb u v + q.hbb u v⟩
noncomputable def p2rSc (w : ℝ) (p : P2R) : P2R :=
  ⟨fun u v => w * p.v u v, fun u v => w * p.ga u v, fun u v => w * p.gb u v,
   fun u v => w * p.haa u v, fun u v => w * p.hab u v, fun u v => w * p.hbb u v⟩

noncomputable def liftP01 (A : P2R) : J2R :=
  ⟨fun x => A.v x.1 x.2.1, fun x => A.ga x.1 x.2.1, fun x => A.gb x.1 x.2.1, fun _ => 0,
   fun x => A.haa x.1 x.2.1, fun x => A.hab x.1 x.2.1, fun _ => 0, fun x => A.hbb x.1 x.2.1, fun _ => 0, fun _ => 0⟩
noncomputable def liftP02 (A : P2R) : J2R :=
  ⟨fun x => A.v x.1 x.2.2, fun x => A.ga x.1 x.2.2, fun _ => 0, fun x => A.gb x.1 x.2.2,
   fun x => A.haa x.1 x.2.2, fun _ => 0, fun x => A.hab x.1 x.2.2, fun _ => 0, fun _ => 0, fun x => A.hbb x.1 x.2.2⟩
noncomputable def liftP12 (A : P2R) : J2R :=
  ⟨fun x => A.v x.2.1 x.2.2, fun _ => 0, fun x => A.ga x.2.1 x.2.2, fun x => A.gb x.2.1 x.2.2,
   fun _ => 0, fun _ => 0, fun _ => 0, fun x => A.haa x.2.1 x.2.2, fun x => A.hab x.2.1 x.2.2, fun x => A.hbb x.2.1 x.2.2⟩

lemma hasJ2_congr {A B : J2R} {c δ : ℝ × ℝ × ℝ} (hB : HasJ2 B c δ)
    (hv : A.v = B.v) (hg0 : A.g0 = B.g0) (hg1 : A.g1 = B.g1) (hg2 : A.g2 = B.g2)
    (hh00 : A.h00 = B.h00) (hh01 : A.h01 = B.h01) (hh02 : A.h02 = B.h02)
    (hh11 : A.h11 = B.h11) (hh12 : A.h12 = B.h12) (hh22 : A.h22 = B.h22) : HasJ2 A c δ := by
  simpa only [HasJ2, hv, hg0, hg1, hg2, hh00, hh01, hh02, hh11, hh12, hh22] using hB

lemma hasJ2_liftP01_mkP2R {a b : D1R} {c δ : ℝ × ℝ × ℝ} (ha : Has1D a) (hb : Has1D b) :
    HasJ2 (liftP01 (mkP2R a b)) c δ := by
  refine hasJ2_congr (hasJ2_mul (hasJ2_liftD0 ha) (hasJ2_liftD1 hb)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ext x; simp [liftP01, mkP2R, j2rMul, liftD0, liftD1]
lemma hasJ2_liftP02_mkP2R {a b : D1R} {c δ : ℝ × ℝ × ℝ} (ha : Has1D a) (hb : Has1D b) :
    HasJ2 (liftP02 (mkP2R a b)) c δ := by
  refine hasJ2_congr (hasJ2_mul (hasJ2_liftD0 ha) (hasJ2_liftD2 hb)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ext x; simp [liftP02, mkP2R, j2rMul, liftD0, liftD2]
lemma hasJ2_liftP12_mkP2R {a b : D1R} {c δ : ℝ × ℝ × ℝ} (ha : Has1D a) (hb : Has1D b) :
    HasJ2 (liftP12 (mkP2R a b)) c δ := by
  refine hasJ2_congr (hasJ2_mul (hasJ2_liftD1 ha) (hasJ2_liftD2 hb)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ext x; simp [liftP12, mkP2R, j2rMul, liftD1, liftD2]

lemma hasJ2_liftP01_sc (w : ℝ) {a b : D1R} {c δ : ℝ × ℝ × ℝ} (ha : Has1D a) (hb : Has1D b) :
    HasJ2 (liftP01 (p2rSc w (mkP2R a b))) c δ := by
  refine hasJ2_congr (hasJ2_scale w (hasJ2_liftP01_mkP2R ha hb)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ext x; simp [liftP01, p2rSc, j2rScale]

lemma hasJ2_liftP02_sc (w : ℝ) {a b : D1R} {c δ : ℝ × ℝ × ℝ} (ha : Has1D a) (hb : Has1D b) :
    HasJ2 (liftP02 (p2rSc w (mkP2R a b))) c δ := by
  refine hasJ2_congr (hasJ2_scale w (hasJ2_liftP02_mkP2R ha hb)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ext x; simp [liftP02, p2rSc, j2rScale]

lemma hasJ2_liftP12_sc (w : ℝ) {a b : D1R} {c δ : ℝ × ℝ × ℝ} (ha : Has1D a) (hb : Has1D b) :
    HasJ2 (liftP12 (p2rSc w (mkP2R a b))) c δ := by
  refine hasJ2_congr (hasJ2_scale w (hasJ2_liftP12_mkP2R ha hb)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ext x; simp [liftP12, p2rSc, j2rScale]

lemma hasJ2_liftP01_add {A B : P2R} {c δ : ℝ × ℝ × ℝ}
    (hA : HasJ2 (liftP01 A) c δ) (hB : HasJ2 (liftP01 B) c δ) :
    HasJ2 (liftP01 (p2rAdd A B)) c δ := by
  refine hasJ2_congr (hasJ2_add hA hB) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ext x; simp [liftP01, p2rAdd, j2rAdd]

lemma hasJ2_liftP02_add {A B : P2R} {c δ : ℝ × ℝ × ℝ}
    (hA : HasJ2 (liftP02 A) c δ) (hB : HasJ2 (liftP02 B) c δ) :
    HasJ2 (liftP02 (p2rAdd A B)) c δ := by
  refine hasJ2_congr (hasJ2_add hA hB) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ext x; simp [liftP02, p2rAdd, j2rAdd]

lemma hasJ2_liftP12_add {A B : P2R} {c δ : ℝ × ℝ × ℝ}
    (hA : HasJ2 (liftP12 A) c δ) (hB : HasJ2 (liftP12 B) c δ) :
    HasJ2 (liftP12 (p2rAdd A B)) c δ := by
  refine hasJ2_congr (hasJ2_add hA hB) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ext x; simp [liftP12, p2rAdd, j2rAdd]

lemma inHMat_diagAdd {h : HMat} {B : J2R} {d0 d1 d2 : D1R} {b0 b1 b2 : Ball} {x : ℝ × ℝ × ℝ}
    (hm : InHMat h B x) (h0 : InBall b0 (d0.h x.1)) (h1 : InBall b1 (d1.h x.2.1)) (h2 : InBall b2 (d2.h x.2.2)) :
    InHMat ⟨bAdd h.h00 b0, h.h01, h.h02, bAdd h.h11 b1, h.h12, bAdd h.h22 b2⟩
           (j2rAdd (j2rAdd (liftD0 d0) (j2rAdd (liftD1 d1) (liftD2 d2))) B) x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [j2rAdd, liftD0, liftD1, liftD2, add_zero, zero_add, add_comm] using inBall_add hm.1 h0
  · simpa [j2rAdd, liftD0, liftD1, liftD2] using hm.2.1
  · simpa [j2rAdd, liftD0, liftD1, liftD2] using hm.2.2.1
  · simpa [j2rAdd, liftD0, liftD1, liftD2, add_zero, zero_add, add_comm] using inBall_add hm.2.2.2.1 h1
  · simpa [j2rAdd, liftD0, liftD1, liftD2] using hm.2.2.2.2.1
  · simpa [j2rAdd, liftD0, liftD1, liftD2, add_zero, zero_add, add_comm] using inBall_add hm.2.2.2.2.2 h2

lemma inHMat_diagAdd0 {c : ℝ} {d0 d1 d2 : D1R} {P01 P02 P12 : P2R} {p01 p02 p12 : P2} {b0 b1 b2 : Ball} {x : ℝ × ℝ × ℝ}
    (h0 : InBall b0 (d0.h x.1)) (h1 : InBall b1 (d1.h x.2.1)) (h2 : InBall b2 (d2.h x.2.2))
    (hp01 : InP2 p01 P01 x.1 x.2.1) (hp02 : InP2 p02 P02 x.1 x.2.2) (hp12 : InP2 p12 P12 x.2.1 x.2.2) :
    InHMat ⟨bAdd b0 (bAdd p01.haa p02.haa), p01.hab, p02.hab, bAdd b1 (bAdd p01.hbb p12.haa), p12.hab, bAdd b2 (bAdd p02.hbb p12.hbb)⟩
           (j2rAdd (j2rAdd (j2rConst c) (j2rAdd (liftD0 d0) (j2rAdd (liftD1 d1) (liftD2 d2))))
                   (j2rAdd (liftP01 P01) (j2rAdd (liftP02 P02) (liftP12 P12)))) x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [j2rAdd, j2rConst, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12, add_zero, zero_add, add_assoc] using inBall_add h0 (inBall_add hp01.2.2.2.1 hp02.2.2.2.1)
  · simpa [j2rAdd, j2rConst, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12] using hp01.2.2.2.2.1
  · simpa [j2rAdd, j2rConst, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12] using hp02.2.2.2.2.1
  · simpa [j2rAdd, j2rConst, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12, add_zero, zero_add, add_assoc] using inBall_add h1 (inBall_add hp01.2.2.2.2.2 hp12.2.2.2.1)
  · simpa [j2rAdd, j2rConst, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12] using hp12.2.2.2.2.1
  · simpa [j2rAdd, j2rConst, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12, add_zero, zero_add, add_assoc] using inBall_add h2 (inBall_add hp02.2.2.2.2.2 hp12.2.2.2.2.2)

noncomputable def mulJR01 (r : J2R) (p : P2R) : J2R := j2rMul r (liftP01 p)
noncomputable def mulJR02 (r : J2R) (p : P2R) : J2R := j2rMul r (liftP02 p)
noncomputable def mulJR12 (r : J2R) (p : P2R) : J2R := j2rMul r (liftP12 p)

@[inline] def p1Add (a b : P12) : P12 := (bAdd a.1 b.1, bAdd a.2.1 b.2.1, bAdd a.2.2 b.2.2)
@[inline] def p1Sc (c : Ball) (a : P12) : P12 := (bMul c a.1, bMul c a.2.1, bMul c a.2.2)
@[inline] def mkJS01 (a b : D1) : P12 := (bMul a.1 b.1, bMul a.2 b.1, bMul a.1 b.2)
lemma inP12_add {a b : P12} {A B : P2R} {ua ub : ℝ} (ha : InP12 a A ua ub) (hb : InP12 b B ua ub) :
    InP12 (p1Add a b) (p2rAdd A B) ua ub := ⟨inBall_add ha.1 hb.1, inBall_add ha.2.1 hb.2.1, inBall_add ha.2.2 hb.2.2⟩
lemma inP12_sc {c : Ball} {cv : ℝ} (hc : InBall c cv) {a : P12} {A : P2R} {ua ub : ℝ} (ha : InP12 a A ua ub) :
    InP12 (p1Sc c a) (p2rSc cv A) ua ub := ⟨inBall_mul hc ha.1, inBall_mul hc ha.2.1, inBall_mul hc ha.2.2⟩
lemma inP12_mkJS01 {a b : D1} {ar br : D1R} {ua ub : ℝ}
    (ha : InD1 a (ar.v ua) (ar.g ua)) (hb : InD1 b (br.v ub) (br.g ub)) :
    InP12 (mkJS01 a b) (mkP2R ar br) ua ub := ⟨inBall_mul ha.1 hb.1, inBall_mul ha.2 hb.1, inBall_mul ha.1 hb.2⟩

@[inline] def liftP1_01 (a : P12) : J1 := ⟨a.1, a.2.1, a.2.2, zeroB⟩
@[inline] def liftP1_02 (a : P12) : J1 := ⟨a.1, a.2.1, zeroB, a.2.2⟩
@[inline] def liftP1_12 (a : P12) : J1 := ⟨a.1, zeroB, a.2.1, a.2.2⟩
lemma inJ1_liftP01 {a : P12} {A : P2R} {x : ℝ × ℝ × ℝ} (ha : InP12 a A x.1 x.2.1) : InJ1 (liftP1_01 a) (liftP01 A) x := ⟨ha.1, ha.2.1, ha.2.2, zeroB_in⟩
lemma inJ1_liftP02 {a : P12} {A : P2R} {x : ℝ × ℝ × ℝ} (ha : InP12 a A x.1 x.2.2) : InJ1 (liftP1_02 a) (liftP02 A) x := ⟨ha.1, ha.2.1, zeroB_in, ha.2.2⟩
lemma inJ1_liftP12 {a : P12} {A : P2R} {x : ℝ × ℝ × ℝ} (ha : InP12 a A x.2.1 x.2.2) : InJ1 (liftP1_12 a) (liftP12 A) x := ⟨ha.1, zeroB_in, ha.2.1, ha.2.2⟩

lemma inJ1_base0 {c0 : Ball} {c : ℝ} (hc : InBall c0 c)
    {a0 a1 a2 : D1} {d0 d1 d2 : D1R} {x : ℝ × ℝ × ℝ}
    (h0 : InD1 a0 (d0.v x.1) (d0.g x.1)) (h1 : InD1 a1 (d1.v x.2.1) (d1.g x.2.1)) (h2 : InD1 a2 (d2.v x.2.2) (d2.g x.2.2))
    {p01 p02 p12 : P12} {P01 P02 P12 : P2R}
    (hp01 : InP12 p01 P01 x.1 x.2.1) (hp02 : InP12 p02 P02 x.1 x.2.2) (hp12 : InP12 p12 P12 x.2.1 x.2.2) :
    InJ1 (j1Add ⟨bAdd c0 (bAdd a0.1 (bAdd a1.1 a2.1)), a0.2, a1.2, a2.2⟩
                (j1Add (liftP1_01 p01) (j1Add (liftP1_02 p02) (liftP1_12 p12))))
         (j2rAdd (j2rAdd (j2rConst c) (j2rAdd (liftD0 d0) (j2rAdd (liftD1 d1) (liftD2 d2))))
                 (j2rAdd (liftP01 P01) (j2rAdd (liftP02 P02) (liftP12 P12)))) x := by
  refine inJ1_add ?_ (inJ1_add (inJ1_liftP01 hp01) (inJ1_add (inJ1_liftP02 hp02) (inJ1_liftP12 hp12)))
  refine ⟨inBall_add hc (inBall_add h0.1 (inBall_add h1.1 h2.1)), ?_, ?_, ?_⟩
  · simpa [j2rAdd, j2rConst, liftD0, liftD1, liftD2] using h0.2
  · simpa [j2rAdd, j2rConst, liftD0, liftD1, liftD2] using h1.2
  · simpa [j2rAdd, j2rConst, liftD0, liftD1, liftD2] using h2.2

lemma inJ1_base3 {a0 a1 a2 : D1} {d0 d1 d2 : D1R} {x : ℝ × ℝ × ℝ}
    (h0 : InD1 a0 (d0.v x.1) (d0.g x.1)) (h1 : InD1 a1 (d1.v x.2.1) (d1.g x.2.1)) (h2 : InD1 a2 (d2.v x.2.2) (d2.g x.2.2)) :
    InJ1 ⟨bAdd a0.1 (bAdd a1.1 a2.1), a0.2, a1.2, a2.2⟩
         (j2rAdd (liftD0 d0) (j2rAdd (liftD1 d1) (liftD2 d2))) x := by
  refine ⟨inBall_add h0.1 (inBall_add h1.1 h2.1), ?_, ?_, ?_⟩
  · simpa [j2rAdd, liftD0, liftD1, liftD2] using h0.2
  · simpa [j2rAdd, liftD0, liftD1, liftD2] using h1.2
  · simpa [j2rAdd, liftD0, liftD1, liftD2] using h2.2

@[inline] def mulJ1_01 (r : J1) (p : P12) : J1 :=
  ⟨bMul r.v p.1, bAdd (bMul r.g0 p.1) (bMul r.v p.2.1), bAdd (bMul r.g1 p.1) (bMul r.v p.2.2), bMul r.g2 p.1⟩
@[inline] def mulJ1_02 (r : J1) (p : P12) : J1 :=
  ⟨bMul r.v p.1, bAdd (bMul r.g0 p.1) (bMul r.v p.2.1), bMul r.g1 p.1, bAdd (bMul r.g2 p.1) (bMul r.v p.2.2)⟩
@[inline] def mulJ1_12 (r : J1) (p : P12) : J1 :=
  ⟨bMul r.v p.1, bMul r.g0 p.1, bAdd (bMul r.g1 p.1) (bMul r.v p.2.1), bAdd (bMul r.g2 p.1) (bMul r.v p.2.2)⟩
lemma inJ1_mul01 {r : J1} {R : J2R} {p : P12} {A : P2R} {x : ℝ × ℝ × ℝ}
    (hr : InJ1 r R x) (hp : InP12 p A x.1 x.2.1) : InJ1 (mulJ1_01 r p) (mulJR01 R A) x := by
  refine ⟨inBall_mul hr.1 hp.1, inBall_add (inBall_mul hr.2.1 hp.1) (inBall_mul hr.1 hp.2.1),
          inBall_add (inBall_mul hr.2.2.1 hp.1) (inBall_mul hr.1 hp.2.2), ?_⟩
  simpa [mulJ1_01, mulJR01, j2rMul, liftP01, mul_zero, add_zero] using inBall_mul hr.2.2.2 hp.1
lemma inJ1_mul02 {r : J1} {R : J2R} {p : P12} {A : P2R} {x : ℝ × ℝ × ℝ}
    (hr : InJ1 r R x) (hp : InP12 p A x.1 x.2.2) : InJ1 (mulJ1_02 r p) (mulJR02 R A) x := by
  refine ⟨inBall_mul hr.1 hp.1, inBall_add (inBall_mul hr.2.1 hp.1) (inBall_mul hr.1 hp.2.1),
          ?_, inBall_add (inBall_mul hr.2.2.2 hp.1) (inBall_mul hr.1 hp.2.2)⟩
  simpa [mulJ1_02, mulJR02, j2rMul, liftP02, mul_zero, add_zero] using inBall_mul hr.2.2.1 hp.1
lemma inJ1_mul12 {r : J1} {R : J2R} {p : P12} {A : P2R} {x : ℝ × ℝ × ℝ}
    (hr : InJ1 r R x) (hp : InP12 p A x.2.1 x.2.2) : InJ1 (mulJ1_12 r p) (mulJR12 R A) x := by
  refine ⟨inBall_mul hr.1 hp.1, ?_,
          inBall_add (inBall_mul hr.2.2.1 hp.1) (inBall_mul hr.1 hp.2.1),
          inBall_add (inBall_mul hr.2.2.2 hp.1) (inBall_mul hr.1 hp.2.2)⟩
  simpa [mulJ1_12, mulJR12, j2rMul, liftP12, mul_zero, add_zero] using inBall_mul hr.2.1 hp.1

@[inline] def p2Add (a b : P2) : P2 :=
  ⟨bAdd a.v b.v, bAdd a.ga b.ga, bAdd a.gb b.gb, bAdd a.haa b.haa, bAdd a.hab b.hab, bAdd a.hbb b.hbb⟩
@[inline] def p2Sc (w : Ball) (a : P2) : P2 :=
  ⟨bMul w a.v, bMul w a.ga, bMul w a.gb, bMul w a.haa, bMul w a.hab, bMul w a.hbb⟩
@[inline] def mkP01 (a b : D2) : P2 :=
  ⟨bMul a.1 b.1, bMul a.2.1 b.1, bMul a.1 b.2.1, bMul a.2.2 b.1, bMul a.2.1 b.2.1, bMul a.1 b.2.2⟩
lemma inP2_add {a b : P2} {A B : P2R} {ua ub : ℝ} (ha : InP2 a A ua ub) (hb : InP2 b B ua ub) :
    InP2 (p2Add a b) (p2rAdd A B) ua ub :=
  ⟨inBall_add ha.1 hb.1, inBall_add ha.2.1 hb.2.1, inBall_add ha.2.2.1 hb.2.2.1,
   inBall_add ha.2.2.2.1 hb.2.2.2.1, inBall_add ha.2.2.2.2.1 hb.2.2.2.2.1, inBall_add ha.2.2.2.2.2 hb.2.2.2.2.2⟩
lemma inP2_sc {w : Ball} {wv : ℝ} (hw : InBall w wv) {a : P2} {A : P2R} {ua ub : ℝ} (ha : InP2 a A ua ub) :
    InP2 (p2Sc w a) (p2rSc wv A) ua ub :=
  ⟨inBall_mul hw ha.1, inBall_mul hw ha.2.1, inBall_mul hw ha.2.2.1,
   inBall_mul hw ha.2.2.2.1, inBall_mul hw ha.2.2.2.2.1, inBall_mul hw ha.2.2.2.2.2⟩
lemma inP2_mkP01 {a b : D2} {ar br : D1R} {ua ub : ℝ}
    (ha : InD2 a (ar.v ua) (ar.g ua) (ar.h ua)) (hb : InD2 b (br.v ub) (br.g ub) (br.h ub)) :
    InP2 (mkP01 a b) (mkP2R ar br) ua ub :=
  ⟨inBall_mul ha.1 hb.1, inBall_mul ha.2.1 hb.1, inBall_mul ha.1 hb.2.1,
   inBall_mul ha.2.2 hb.1, inBall_mul ha.2.1 hb.2.1, inBall_mul ha.1 hb.2.2⟩

@[inline] def mulR01 (r : J2) (p : P2) : HMat :=
  let h00 := bAdd (bAdd (bMul r.h00 p.v) (bMul r.v p.haa)) (bMul twoB (bMul r.g0 p.ga))
  let h11 := bAdd (bAdd (bMul r.h11 p.v) (bMul r.v p.hbb)) (bMul twoB (bMul r.g1 p.gb))
  let h22 := bMul r.h22 p.v
  let h01 := bAdd (bAdd (bMul r.h01 p.v) (bMul r.v p.hab)) (bAdd (bMul r.g0 p.gb) (bMul r.g1 p.ga))
  let h02 := bAdd (bMul r.h02 p.v) (bMul r.g2 p.ga)
  let h12 := bAdd (bMul r.h12 p.v) (bMul r.g2 p.gb)
  ⟨h00, h01, h02, h11, h12, h22⟩
@[inline] def mulR02 (r : J2) (p : P2) : HMat :=
  let h00 := bAdd (bAdd (bMul r.h00 p.v) (bMul r.v p.haa)) (bMul twoB (bMul r.g0 p.ga))
  let h22 := bAdd (bAdd (bMul r.h22 p.v) (bMul r.v p.hbb)) (bMul twoB (bMul r.g2 p.gb))
  let h11 := bMul r.h11 p.v
  let h02 := bAdd (bAdd (bMul r.h02 p.v) (bMul r.v p.hab)) (bAdd (bMul r.g0 p.gb) (bMul r.g2 p.ga))
  let h01 := bAdd (bMul r.h01 p.v) (bMul r.g1 p.ga)
  let h12 := bAdd (bMul r.h12 p.v) (bMul r.g1 p.gb)
  ⟨h00, h01, h02, h11, h12, h22⟩
@[inline] def mulR12 (r : J2) (p : P2) : HMat :=
  let h11 := bAdd (bAdd (bMul r.h11 p.v) (bMul r.v p.haa)) (bMul twoB (bMul r.g1 p.ga))
  let h22 := bAdd (bAdd (bMul r.h22 p.v) (bMul r.v p.hbb)) (bMul twoB (bMul r.g2 p.gb))
  let h00 := bMul r.h00 p.v
  let h12 := bAdd (bAdd (bMul r.h12 p.v) (bMul r.v p.hab)) (bAdd (bMul r.g1 p.gb) (bMul r.g2 p.ga))
  let h01 := bAdd (bMul r.h01 p.v) (bMul r.g0 p.ga)
  let h02 := bAdd (bMul r.h02 p.v) (bMul r.g0 p.gb)
  ⟨h00, h01, h02, h11, h12, h22⟩

lemma inHMat_mulR01 {r : J2} {R : J2R} {p : P2} {A : P2R} {x : ℝ × ℝ × ℝ}
    (hr : InJ2 r R x) (hp : InP2 p A x.1 x.2.1) : InHMat (mulR01 r p) (mulJR01 R A) x := by
  dsimp only [mulR01]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := inBall_add (inBall_add (inBall_mul hr.2.2.2.2.1 hp.1) (inBall_mul hr.1 hp.2.2.2.1)) (inBall_mul twoB_in (inBall_mul hr.2.1 hp.2.1))
    simpa [mulJR01, j2rMul, liftP01, two_mul, add_assoc] using this
  · have := inBall_add (inBall_add (inBall_mul hr.2.2.2.2.2.1 hp.1) (inBall_mul hr.1 hp.2.2.2.2.1)) (inBall_add (inBall_mul hr.2.1 hp.2.2.1) (inBall_mul hr.2.2.1 hp.2.1))
    simpa [mulJR01, j2rMul, liftP01, two_mul, add_assoc] using this
  · simpa [mulJR01, j2rMul, liftP01, mul_zero, add_zero] using inBall_add (inBall_mul hr.2.2.2.2.2.2.1 hp.1) (inBall_mul hr.2.2.2.1 hp.2.1)
  · have := inBall_add (inBall_add (inBall_mul hr.2.2.2.2.2.2.2.1 hp.1) (inBall_mul hr.1 hp.2.2.2.2.2)) (inBall_mul twoB_in (inBall_mul hr.2.2.1 hp.2.2.1))
    simpa [mulJR01, j2rMul, liftP01, two_mul, add_assoc] using this
  · simpa [mulJR01, j2rMul, liftP01, mul_zero, add_zero] using inBall_add (inBall_mul hr.2.2.2.2.2.2.2.2.1 hp.1) (inBall_mul hr.2.2.2.1 hp.2.2.1)
  · simpa [mulJR01, j2rMul, liftP01, mul_zero, add_zero] using inBall_mul hr.2.2.2.2.2.2.2.2.2 hp.1

lemma inHMat_mulR02 {r : J2} {R : J2R} {p : P2} {A : P2R} {x : ℝ × ℝ × ℝ}
    (hr : InJ2 r R x) (hp : InP2 p A x.1 x.2.2) : InHMat (mulR02 r p) (mulJR02 R A) x := by
  dsimp only [mulR02]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := inBall_add (inBall_add (inBall_mul hr.2.2.2.2.1 hp.1) (inBall_mul hr.1 hp.2.2.2.1)) (inBall_mul twoB_in (inBall_mul hr.2.1 hp.2.1))
    simpa [mulJR02, j2rMul, liftP02, two_mul, add_assoc] using this
  · simpa [mulJR02, j2rMul, liftP02, mul_zero, add_zero] using inBall_add (inBall_mul hr.2.2.2.2.2.1 hp.1) (inBall_mul hr.2.2.1 hp.2.1)
  · have := inBall_add (inBall_add (inBall_mul hr.2.2.2.2.2.2.1 hp.1) (inBall_mul hr.1 hp.2.2.2.2.1)) (inBall_add (inBall_mul hr.2.1 hp.2.2.1) (inBall_mul hr.2.2.2.1 hp.2.1))
    simpa [mulJR02, j2rMul, liftP02, two_mul, add_assoc] using this
  · simpa [mulJR02, j2rMul, liftP02, mul_zero, add_zero] using inBall_mul hr.2.2.2.2.2.2.2.1 hp.1
  · simpa [mulJR02, j2rMul, liftP02, mul_zero, add_zero] using inBall_add (inBall_mul hr.2.2.2.2.2.2.2.2.1 hp.1) (inBall_mul hr.2.2.1 hp.2.2.1)
  · have := inBall_add (inBall_add (inBall_mul hr.2.2.2.2.2.2.2.2.2 hp.1) (inBall_mul hr.1 hp.2.2.2.2.2)) (inBall_mul twoB_in (inBall_mul hr.2.2.2.1 hp.2.2.1))
    simpa [mulJR02, j2rMul, liftP02, two_mul, add_assoc] using this

lemma inHMat_mulR12 {r : J2} {R : J2R} {p : P2} {A : P2R} {x : ℝ × ℝ × ℝ}
    (hr : InJ2 r R x) (hp : InP2 p A x.2.1 x.2.2) : InHMat (mulR12 r p) (mulJR12 R A) x := by
  dsimp only [mulR12]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [mulJR12, j2rMul, liftP12, mul_zero, add_zero] using inBall_mul hr.2.2.2.2.1 hp.1
  · simpa [mulJR12, j2rMul, liftP12, mul_zero, add_zero] using inBall_add (inBall_mul hr.2.2.2.2.2.1 hp.1) (inBall_mul hr.2.1 hp.2.1)
  · simpa [mulJR12, j2rMul, liftP12, mul_zero, add_zero] using inBall_add (inBall_mul hr.2.2.2.2.2.2.1 hp.1) (inBall_mul hr.2.1 hp.2.2.1)
  · have := inBall_add (inBall_add (inBall_mul hr.2.2.2.2.2.2.2.1 hp.1) (inBall_mul hr.1 hp.2.2.2.1)) (inBall_mul twoB_in (inBall_mul hr.2.2.1 hp.2.1))
    simpa [mulJR12, j2rMul, liftP12, two_mul, add_assoc] using this
  · have := inBall_add (inBall_add (inBall_mul hr.2.2.2.2.2.2.2.2.1 hp.1) (inBall_mul hr.1 hp.2.2.2.2.1)) (inBall_add (inBall_mul hr.2.2.1 hp.2.2.1) (inBall_mul hr.2.2.2.1 hp.2.1))
    simpa [mulJR12, j2rMul, liftP12, two_mul, add_assoc] using this
  · have := inBall_add (inBall_add (inBall_mul hr.2.2.2.2.2.2.2.2.2 hp.1) (inBall_mul hr.1 hp.2.2.2.2.2)) (inBall_mul twoB_in (inBall_mul hr.2.2.2.1 hp.2.2.1))
    simpa [mulJR12, j2rMul, liftP12, two_mul, add_assoc] using this

-- Legendre & diagonal helpers
noncomputable def id1D : D1R := ⟨fun u => u, fun _ => 1, fun _ => 0⟩
lemma has1D_id : Has1D id1D := ⟨fun u => hasDerivAt_id u, fun u => hasDerivAt_const u (1 : ℝ)⟩
noncomputable def aLin (u : ℝ) : ℝ := (-391 / 500 : ℝ) + (1004001 / 1000000 : ℝ) * u
noncomputable def aLinR : D1R := d1rAdd (d1rConst (-391 / 500 : ℝ)) (d1rSc (1004001 / 1000000 : ℝ) id1D)
lemma has1D_aLinR : Has1D aLinR := has1D_add (has1D_const _) (has1D_sc _ has1D_id)
noncomputable def oR : D1R := d1rSub (d1rConst 1) (d1rMul aLinR aLinR)
lemma has1D_oR : Has1D oR := has1D_sub (has1D_const _) (has1D_mul has1D_aLinR has1D_aLinR)
noncomputable def o0R : D1R := oR

noncomputable def legR : Fin 5 → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun x => x
  | 2 => fun x => (3 / 2 : ℝ) * x ^ 2 - 1 / 2
  | 3 => fun x => (5 / 2 : ℝ) * x ^ 3 - (3 / 2 : ℝ) * x
  | 4 => fun x => (35 / 8 : ℝ) * x ^ 4 - (15 / 4 : ℝ) * x ^ 2 + 3 / 8

noncomputable def legSumR (hv : List ℚ) (x : ℝ) : ℝ :=
  match hv with
  | [c0, c1, c2, c3, c4] =>
    (c0 : ℝ) * legR 0 x + (c1 : ℝ) * legR 1 x + (c2 : ℝ) * legR 2 x + (c3 : ℝ) * legR 3 x + (c4 : ℝ) * legR 4 x
  | _ => 0

noncomputable def pTerm (hv : List ℚ) (a : ℝ) : ℝ :=
  legSumR hv (2 * ((a - (-391 / 500 : ℝ)) / (1004001 / 1000000 : ℝ)) - 1)

noncomputable def leg5R : Leg5 D1R :=
  let x := d1rSub (d1rSc 2 id1D) (d1rConst 1)
  let L0 := d1rConst 1
  let L1 := x
  let L2 := d1rSub (d1rSc (3 / 2 : ℝ) (d1rMul x L1)) (d1rSc (1 / 2 : ℝ) L0)
  let L3 := d1rSub (d1rSc (5 / 3 : ℝ) (d1rMul x L2)) (d1rSc (2 / 3 : ℝ) L1)
  let L4 := d1rSub (d1rSc (7 / 4 : ℝ) (d1rMul x L3)) (d1rSc (3 / 4 : ℝ) L2)
  ⟨L0, L1, L2, L3, L4⟩
noncomputable def legR0 : Leg5 D1R := leg5R

lemma hasLeg1D_leg5R : HasLeg1D leg5R := by
  have hx : Has1D (d1rSub (d1rSc 2 id1D) (d1rConst 1)) := has1D_sub (has1D_sc 2 has1D_id) (has1D_const 1)
  have h0 : Has1D (d1rConst 1) := has1D_const 1
  have h1 : Has1D (d1rSub (d1rSc 2 id1D) (d1rConst 1)) := hx
  have h2 := has1D_sub (has1D_sc (3 / 2) (has1D_mul hx h1)) (has1D_sc (1 / 2) h0)
  have h3 := has1D_sub (has1D_sc (5 / 3) (has1D_mul hx h2)) (has1D_sc (2 / 3) h1)
  have h4 := has1D_sub (has1D_sc (7 / 4) (has1D_mul hx h3)) (has1D_sc (3 / 4) h2)
  exact ⟨h0, h1, h2, h3, h4⟩

lemma leg5R_v (u : ℝ) :
    leg5R.p0.v u = legR 0 (2 * u - 1) ∧ leg5R.p1.v u = legR 1 (2 * u - 1) ∧
    leg5R.p2.v u = legR 2 (2 * u - 1) ∧ leg5R.p3.v u = legR 3 (2 * u - 1) ∧
    leg5R.p4.v u = legR 4 (2 * u - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [leg5R, legR, id1D, d1rSub, d1rSc, d1rMul, d1rConst] <;> ring

lemma pTerm_aLin (hv : List ℚ) (u : ℝ) : pTerm hv (aLin u) = legSumR hv (2 * u - 1) := by
  unfold pTerm aLin
  congr 1; field_simp; ring

def mkLeg1D (u : Ball) : Leg5 D1 :=
  let x : D1 := (bSub (bMul twoB u) oneB, twoB)
  let L0 : D1 := (oneB, zeroB)
  let L1 := x
  let L2 := d1Sub (d1Sc c32 (d1Mul x L1)) (d1Sc c12 L0)
  let L3 := d1Sub (d1Sc c53 (d1Mul x L2)) (d1Sc c23 L1)
  let L4 := d1Sub (d1Sc c74 (d1Mul x L3)) (d1Sc c34 L2)
  ⟨L0, L1, L2, L3, L4⟩

lemma inLeg1_mkLeg1D {u : Ball} {ur : ℝ} (hu : InBall u ur) : InLeg1 (mkLeg1D u) leg5R ur := by
  have hx : InD1 (bSub (bMul twoB u) oneB, twoB) ((d1rSub (d1rSc 2 id1D) (d1rConst 1)).v ur)
      ((d1rSub (d1rSc 2 id1D) (d1rConst 1)).g ur) := by
    refine ⟨inBall_sub (inBall_mul twoB_in hu) oneB_in, ?_⟩
    simpa [d1rSub, d1rSc, d1rConst, id1D] using twoB_in
  have h0 : InD1 (oneB, zeroB) ((d1rConst 1).v ur) ((d1rConst 1).g ur) := ⟨oneB_in, zeroB_in⟩
  have h1 := hx
  have h2 := inD1_sub (inD1_sc c32_in (inD1_mul hx h1)) (inD1_sc c12_in h0)
  have h3 := inD1_sub (inD1_sc c53_in (inD1_mul hx h2)) (inD1_sc c23_in h1)
  have h4 := inD1_sub (inD1_sc c74_in (inD1_mul hx h3)) (inD1_sc c34_in h2)
  exact ⟨h0, h1, h2, h3, h4⟩

def mkLeg2D (u : Ball) : Leg5 D2 :=
  let x : D2 := (bSub (bMul twoB u) oneB, twoB, zeroB)
  let L0 : D2 := (oneB, zeroB, zeroB)
  let L1 := x
  let L2 := d2Sub (d2Sc c32 (d2Mul x L1)) (d2Sc c12 L0)
  let L3 := d2Sub (d2Sc c53 (d2Mul x L2)) (d2Sc c23 L1)
  let L4 := d2Sub (d2Sc c74 (d2Mul x L3)) (d2Sc c34 L2)
  ⟨L0, L1, L2, L3, L4⟩

lemma inLeg2_mkLeg2D {u : Ball} {ur : ℝ} (hu : InBall u ur) : InLeg2 (mkLeg2D u) leg5R ur := by
  have hx : InD2 (bSub (bMul twoB u) oneB, twoB, zeroB)
      ((d1rSub (d1rSc 2 id1D) (d1rConst 1)).v ur) ((d1rSub (d1rSc 2 id1D) (d1rConst 1)).g ur)
      ((d1rSub (d1rSc 2 id1D) (d1rConst 1)).h ur) := by
    refine ⟨inBall_sub (inBall_mul twoB_in hu) oneB_in, ?_, ?_⟩
    · simpa [d1rSub, d1rSc, d1rConst, id1D] using twoB_in
    · simpa [d1rSub, d1rSc, d1rConst, id1D] using zeroB_in
  have h0 : InD2 (oneB, zeroB, zeroB) ((d1rConst 1).v ur) ((d1rConst 1).g ur) ((d1rConst 1).h ur) :=
    ⟨oneB_in, zeroB_in, zeroB_in⟩
  have h1 := hx
  have h2 := inD2_sub (inD2_sc c32_in (inD2_mul hx h1)) (inD2_sc c12_in h0)
  have h3 := inD2_sub (inD2_sc c53_in (inD2_mul hx h2)) (inD2_sc c23_in h1)
  have h4 := inD2_sub (inD2_sc c74_in (inD2_mul hx h3)) (inD2_sc c34_in h2)
  exact ⟨h0, h1, h2, h3, h4⟩

@[inline] def linP1D (L : Leg5 D1) (c0 c1 c2 c3 c4 : Ball) : D1 :=
  d1Add (d1Sc c0 L.p0) (d1Add (d1Add (d1Sc c1 L.p1) (d1Sc c2 L.p2)) (d1Add (d1Sc c3 L.p3) (d1Sc c4 L.p4)))
@[inline] def linP2D (L : Leg5 D2) (c0 c1 c2 c3 c4 : Ball) : D2 :=
  d2Add (d2Sc c0 L.p0) (d2Add (d2Add (d2Sc c1 L.p1) (d2Sc c2 L.p2)) (d2Add (d2Sc c3 L.p3) (d2Sc c4 L.p4)))
noncomputable def linPR (L : Leg5 D1R) (c0 c1 c2 c3 c4 : ℝ) : D1R :=
  d1rAdd (d1rSc c0 L.p0) (d1rAdd (d1rAdd (d1rSc c1 L.p1) (d1rSc c2 L.p2)) (d1rAdd (d1rSc c3 L.p3) (d1rSc c4 L.p4)))

lemma has1D_linPR {L : Leg5 D1R} (hL : HasLeg1D L) (c0 c1 c2 c3 c4 : ℝ) : Has1D (linPR L c0 c1 c2 c3 c4) :=
  has1D_add (has1D_sc c0 hL.1) (has1D_add (has1D_add (has1D_sc c1 hL.2.1) (has1D_sc c2 hL.2.2.1))
    (has1D_add (has1D_sc c3 hL.2.2.2.1) (has1D_sc c4 hL.2.2.2.2)))

lemma inD1_linP1D {L : Leg5 D1} {lr : Leg5 D1R} {u : ℝ} (hL : InLeg1 L lr u)
    {b0 b1 b2 b3 b4 : Ball} {c0 c1 c2 c3 c4 : ℝ}
    (hb0 : InBall b0 c0) (hb1 : InBall b1 c1) (hb2 : InBall b2 c2) (hb3 : InBall b3 c3) (hb4 : InBall b4 c4) :
    InD1 (linP1D L b0 b1 b2 b3 b4) ((linPR lr c0 c1 c2 c3 c4).v u) ((linPR lr c0 c1 c2 c3 c4).g u) :=
  inD1_add (inD1_sc hb0 hL.1) (inD1_add (inD1_add (inD1_sc hb1 hL.2.1) (inD1_sc hb2 hL.2.2.1))
    (inD1_add (inD1_sc hb3 hL.2.2.2.1) (inD1_sc hb4 hL.2.2.2.2)))

lemma inD2_linP2D {L : Leg5 D2} {lr : Leg5 D1R} {u : ℝ} (hL : InLeg2 L lr u)
    {b0 b1 b2 b3 b4 : Ball} {c0 c1 c2 c3 c4 : ℝ}
    (hb0 : InBall b0 c0) (hb1 : InBall b1 c1) (hb2 : InBall b2 c2) (hb3 : InBall b3 c3) (hb4 : InBall b4 c4) :
    InD2 (linP2D L b0 b1 b2 b3 b4) ((linPR lr c0 c1 c2 c3 c4).v u) ((linPR lr c0 c1 c2 c3 c4).g u)
      ((linPR lr c0 c1 c2 c3 c4).h u) :=
  inD2_add (inD2_sc hb0 hL.1) (inD2_add (inD2_add (inD2_sc hb1 hL.2.1) (inD2_sc hb2 hL.2.2.1))
    (inD2_add (inD2_sc hb3 hL.2.2.2.1) (inD2_sc hb4 hL.2.2.2.2)))

lemma pTerm_eq_linPR (c0 c1 c2 c3 c4 : ℚ) (u : ℝ) :
    pTerm [c0, c1, c2, c3, c4] (aLin u) = (linPR leg5R (c0 : ℝ) (c1 : ℝ) (c2 : ℝ) (c3 : ℝ) (c4 : ℝ)).v u := by
  rw [pTerm_aLin]; have h5 := leg5R_v u
  simp only [legSumR, linPR, d1rAdd, d1rSc, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2]; ring

noncomputable def jsRD (d q : D1R) (c2 : ℝ) : D1R := d1rAdd (d1rMul d (d1rMul q q)) (d1rSc c2 q)
lemma has1D_jsRD {d q : D1R} (hd : Has1D d) (hq : Has1D q) (c2 : ℝ) : Has1D (jsRD d q c2) :=
  has1D_add (has1D_mul hd (has1D_mul hq hq)) (has1D_sc c2 hq)

@[inline] def js1D (d q : D1) (c2 : Ball) : D1 := d1Add (d1Mul d (d1Mul q q)) (d1Sc c2 q)
lemma inD1_js1D {d q : D1} {dr qr : D1R} {u : ℝ} {c2b : Ball} {c2 : ℝ}
    (hd : InD1 d (dr.v u) (dr.g u)) (hq : InD1 q (qr.v u) (qr.g u)) (hc2 : InBall c2b c2) :
    InD1 (js1D d q c2b) ((jsRD dr qr c2).v u) ((jsRD dr qr c2).g u) :=
  inD1_add (inD1_mul hd (inD1_mul hq hq)) (inD1_sc hc2 hq)

@[inline] def pDiag (w : Ball) (q d : D2) (c2 : Ball) : Ball :=
  let q2 := d2Mul q q
  let t1 := d2Mul d q2
  let h := bAdd t1.2.2 (bMul c2 q.2.2)
  bMul w h
lemma inD2_pDiag {w : Ball} {wv : ℝ} (hw : InBall w wv) {q d : D2} {qr dr : D1R} {u : ℝ} {c2b : Ball} {c2 : ℝ}
    (hq : InD2 q (qr.v u) (qr.g u) (qr.h u)) (hd : InD2 d (dr.v u) (dr.g u) (dr.h u)) (hc2 : InBall c2b c2) :
    InBall (pDiag w q d c2b) ((d1rSc wv (jsRD dr qr c2)).h u) := by
  have h1 := inD2_add (inD2_mul hd (inD2_mul hq hq)) (inD2_sc hc2 hq)
  exact inBall_mul hw h1.2.2

-- D6 and R6
def mkJD6 (x : D1) : Pow7 D1 :=
  let a0 := (oneB, zeroB); let a1 := x; let a2 := d1Mul a1 x; let a3 := d1Mul a2 x
  let a4 := d1Mul a3 x; let a5 := d1Mul a4 x; let a6 := d1Mul a5 x; ⟨a0, a1, a2, a3, a4, a5, a6⟩
def mkD6 (x : D2) : Pow7 D2 :=
  let a0 := (oneB, zeroB, zeroB); let a1 := x; let a2 := d2Mul a1 x; let a3 := d2Mul a2 x
  let a4 := d2Mul a3 x; let a5 := d2Mul a4 x; let a6 := d2Mul a5 x; ⟨a0, a1, a2, a3, a4, a5, a6⟩
noncomputable def mkD6R (x : D1R) : Pow7 D1R :=
  let a0 := d1rConst 1; let a1 := x; let a2 := d1rMul a1 x; let a3 := d1rMul a2 x
  let a4 := d1rMul a3 x; let a5 := d1rMul a4 x; let a6 := d1rMul a5 x; ⟨a0, a1, a2, a3, a4, a5, a6⟩
noncomputable def d0R : Pow7 D1R := mkD6R oR

lemma mkD6R_v (u : ℝ) :
    d0R.p0.v u = (1 - (aLin u) ^ 2) ^ 0 ∧ d0R.p1.v u = (1 - (aLin u) ^ 2) ^ 1 ∧
    d0R.p2.v u = (1 - (aLin u) ^ 2) ^ 2 ∧ d0R.p3.v u = (1 - (aLin u) ^ 2) ^ 3 ∧
    d0R.p4.v u = (1 - (aLin u) ^ 2) ^ 4 ∧ d0R.p5.v u = (1 - (aLin u) ^ 2) ^ 5 ∧
    d0R.p6.v u = (1 - (aLin u) ^ 2) ^ 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [d0R, mkD6R, oR, aLinR, aLin, id1D, d1rConst, d1rSub, d1rSc, d1rAdd, d1rMul] <;> ring

def mkJR6 (o0 o1 zma : J1) : Pow7 J1 :=
  let r0 : J1 := ⟨oneB, zeroB, zeroB, zeroB⟩; let r1 := zma; let tz := j1Sc twoB zma; let pr := j1Mul o0 o1
  let r2 := j1Sub (j1Mul tz r1) (j1Mul pr r0); let r3 := j1Sub (j1Mul tz r2) (j1Mul pr r1)
  let r4 := j1Sub (j1Mul tz r3) (j1Mul pr r2); let r5 := j1Sub (j1Mul tz r4) (j1Mul pr r3)
  let r6 := j1Sub (j1Mul tz r5) (j1Mul pr r4); ⟨r0, r1, r2, r3, r4, r5, r6⟩
def mkR6_2 (o0 o1 zma : J2) : Pow7 J2 :=
  let r0 : J2 := ⟨oneB, zeroB, zeroB, zeroB, zeroB, zeroB, zeroB, zeroB, zeroB, zeroB⟩
  let r1 := zma; let tz := j2Sc twoB zma; let pr := j2Mul o0 o1
  let r2 := j2Sub (j2Mul tz r1) (j2Mul pr r0); let r3 := j2Sub (j2Mul tz r2) (j2Mul pr r1)
  let r4 := j2Sub (j2Mul tz r3) (j2Mul pr r2); let r5 := j2Sub (j2Mul tz r4) (j2Mul pr r3)
  let r6 := j2Sub (j2Mul tz r5) (j2Mul pr r4); ⟨r0, r1, r2, r3, r4, r5, r6⟩
noncomputable def mkR6R (o0 o1 zma : J2R) : Pow7 J2R :=
  let r0 := j2rConst 1; let r1 := zma; let tz := j2rScale 2 zma; let pr := j2rMul o0 o1
  let r2 := j2rSub (j2rMul tz r1) (j2rMul pr r0); let r3 := j2rSub (j2rMul tz r2) (j2rMul pr r1)
  let r4 := j2rSub (j2rMul tz r3) (j2rMul pr r2); let r5 := j2rSub (j2rMul tz r4) (j2rMul pr r3)
  let r6 := j2rSub (j2rMul tz r5) (j2rMul pr r4); ⟨r0, r1, r2, r3, r4, r5, r6⟩

noncomputable def zma01R : J2R := j2rSub (liftD2 aLinR) (j2rMul (liftD0 aLinR) (liftD1 aLinR))
noncomputable def zma02R : J2R := j2rSub (liftD1 aLinR) (j2rMul (liftD0 aLinR) (liftD2 aLinR))
noncomputable def zma12R : J2R := j2rSub (liftD0 aLinR) (j2rMul (liftD1 aLinR) (liftD2 aLinR))

lemma mkR6R_v_gen (oa ob zma : J2R) (x : ℝ × ℝ × ℝ) (u v t : ℝ)
    (hua : oa.v x = 1 - u ^ 2) (hub : ob.v x = 1 - v ^ 2) (hz : zma.v x = t - u * v) :
    (mkR6R oa ob zma).p1.v x = projectedPower u v t 1 ∧
    (mkR6R oa ob zma).p2.v x = projectedPower u v t 2 ∧
    (mkR6R oa ob zma).p3.v x = projectedPower u v t 3 ∧
    (mkR6R oa ob zma).p4.v x = projectedPower u v t 4 ∧
    (mkR6R oa ob zma).p5.v x = projectedPower u v t 5 ∧
    (mkR6R oa ob zma).p6.v x = projectedPower u v t 6 := by
  have hp0 : (j2rConst 1).v x = projectedPower u v t 0 := rfl
  have hp1 : zma.v x = projectedPower u v t 1 := by simp [projectedPower, hz]
  have step : ∀ (k : ℕ) (rp rc : J2R), rp.v x = projectedPower u v t k → rc.v x = projectedPower u v t (k + 1) →
      (j2rSub (j2rMul (j2rScale 2 zma) rc) (j2rMul (j2rMul oa ob) rp)).v x = projectedPower u v t (k + 2) := by
    intro k rp rc hrp hrc
    simp only [j2rSub, j2rMul, j2rScale, projectedPower, hua, hub, hz, hrp, hrc]
  have hp2 := step 0 _ _ hp0 hp1
  have hp3 := step 1 _ _ hp1 hp2
  have hp4 := step 2 _ _ hp2 hp3
  have hp5 := step 3 _ _ hp3 hp4
  have hp6 := step 4 _ _ hp4 hp5
  exact ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩

lemma mkR6R_v_01 (x : ℝ × ℝ × ℝ) :
    (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p1.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 1 ∧
    (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p2.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 2 ∧
    (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p3.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 3 ∧
    (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p4.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 4 ∧
    (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p5.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 5 ∧
    (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p6.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 6 :=
  mkR6R_v_gen _ _ _ x _ _ _ (by dsimp [liftD0, oR, aLinR, aLin, id1D, d1rSub, d1rConst, d1rAdd, d1rSc, d1rMul]; ring)
    (by dsimp [liftD1, oR, aLinR, aLin, id1D, d1rSub, d1rConst, d1rAdd, d1rSc, d1rMul]; ring)
    (by dsimp [zma01R, j2rSub, j2rMul, liftD0, liftD1, liftD2, aLinR, aLin, id1D, d1rAdd, d1rConst, d1rSc])

lemma mkR6R_v_02 (x : ℝ × ℝ × ℝ) :
    (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p1.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 1 ∧
    (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p2.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 2 ∧
    (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p3.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 3 ∧
    (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p4.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 4 ∧
    (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p5.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 5 ∧
    (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p6.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 6 :=
  mkR6R_v_gen _ _ _ x _ _ _ (by dsimp [liftD0, oR, aLinR, aLin, id1D, d1rSub, d1rConst, d1rAdd, d1rSc, d1rMul]; ring)
    (by dsimp [liftD2, oR, aLinR, aLin, id1D, d1rSub, d1rConst, d1rAdd, d1rSc, d1rMul]; ring)
    (by dsimp [zma02R, j2rSub, j2rMul, liftD0, liftD1, liftD2, aLinR, aLin, id1D, d1rAdd, d1rConst, d1rSc])

lemma mkR6R_v_12 (x : ℝ × ℝ × ℝ) :
    (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p1.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 1 ∧
    (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p2.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 2 ∧
    (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p3.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 3 ∧
    (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p4.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 4 ∧
    (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p5.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 5 ∧
    (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p6.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 6 :=
  mkR6R_v_gen _ _ _ x _ _ _ (by dsimp [liftD1, oR, aLinR, aLin, id1D, d1rSub, d1rConst, d1rAdd, d1rSc, d1rMul]; ring)
    (by dsimp [liftD2, oR, aLinR, aLin, id1D, d1rSub, d1rConst, d1rAdd, d1rSc, d1rMul]; ring)
    (by dsimp [zma12R, j2rSub, j2rMul, liftD0, liftD1, liftD2, aLinR, aLin, id1D, d1rAdd, d1rConst, d1rSc])

lemma has1D_mkD6R {d : D1R} (hd : Has1D d) :
    Has1D (mkD6R d).p0 ∧ Has1D (mkD6R d).p1 ∧ Has1D (mkD6R d).p2 ∧
    Has1D (mkD6R d).p3 ∧ Has1D (mkD6R d).p4 ∧ Has1D (mkD6R d).p5 ∧ Has1D (mkD6R d).p6 := by
  have h0 : Has1D (mkD6R d).p0 := has1D_const 1
  have h1 : Has1D (mkD6R d).p1 := hd
  have h2 : Has1D (mkD6R d).p2 := has1D_mul h1 hd
  have h3 : Has1D (mkD6R d).p3 := has1D_mul h2 hd
  have h4 : Has1D (mkD6R d).p4 := has1D_mul h3 hd
  have h5 : Has1D (mkD6R d).p5 := has1D_mul h4 hd
  have h6 : Has1D (mkD6R d).p6 := has1D_mul h5 hd
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

lemma hasJ2_mkR6R {o0 o1 zma : J2R} {c δ : ℝ × ℝ × ℝ}
    (ho0 : HasJ2 o0 c δ) (ho1 : HasJ2 o1 c δ) (hz : HasJ2 zma c δ) :
    HasJ2 (mkR6R o0 o1 zma).p1 c δ ∧ HasJ2 (mkR6R o0 o1 zma).p2 c δ ∧
    HasJ2 (mkR6R o0 o1 zma).p3 c δ ∧ HasJ2 (mkR6R o0 o1 zma).p4 c δ ∧
    HasJ2 (mkR6R o0 o1 zma).p5 c δ ∧ HasJ2 (mkR6R o0 o1 zma).p6 c δ := by
  have hr0 : HasJ2 (j2rConst 1) c δ := hasJ2_const 1 c δ
  have hr1 : HasJ2 zma c δ := hz
  have htz : HasJ2 (j2rScale 2 zma) c δ := hasJ2_scale 2 hz
  have hpr : HasJ2 (j2rMul o0 o1) c δ := hasJ2_mul ho0 ho1
  have hr2 : HasJ2 (j2rSub (j2rMul (j2rScale 2 zma) zma) (j2rMul (j2rMul o0 o1) (j2rConst 1))) c δ :=
    hasJ2_sub (hasJ2_mul htz hr1) (hasJ2_mul hpr hr0)
  have hr3 := hasJ2_sub (hasJ2_mul htz hr2) (hasJ2_mul hpr hr1)
  have hr4 := hasJ2_sub (hasJ2_mul htz hr3) (hasJ2_mul hpr hr2)
  have hr5 := hasJ2_sub (hasJ2_mul htz hr4) (hasJ2_mul hpr hr3)
  have hr6 := hasJ2_sub (hasJ2_mul htz hr5) (hasJ2_mul hpr hr4)
  exact ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩

lemma inD1_mkJD6 {b : D1} {d : D1R} {u : ℝ} (hb : InD1 b (d.v u) (d.g u)) :
    InD1 (mkJD6 b).p0 ((mkD6R d).p0.v u) ((mkD6R d).p0.g u) ∧
    InD1 (mkJD6 b).p1 ((mkD6R d).p1.v u) ((mkD6R d).p1.g u) ∧
    InD1 (mkJD6 b).p2 ((mkD6R d).p2.v u) ((mkD6R d).p2.g u) ∧
    InD1 (mkJD6 b).p3 ((mkD6R d).p3.v u) ((mkD6R d).p3.g u) ∧
    InD1 (mkJD6 b).p4 ((mkD6R d).p4.v u) ((mkD6R d).p4.g u) ∧
    InD1 (mkJD6 b).p5 ((mkD6R d).p5.v u) ((mkD6R d).p5.g u) ∧
    InD1 (mkJD6 b).p6 ((mkD6R d).p6.v u) ((mkD6R d).p6.g u) := by
  have h0 : InD1 (oneB, zeroB) ((d1rConst 1).v u) ((d1rConst 1).g u) := ⟨oneB_in, zeroB_in⟩
  have h1 := hb
  have h2 := inD1_mul h1 hb
  have h3 := inD1_mul h2 hb
  have h4 := inD1_mul h3 hb
  have h5 := inD1_mul h4 hb
  have h6 := inD1_mul h5 hb
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

lemma inD2_mkD6 {b : D2} {d : D1R} {u : ℝ} (hb : InD2 b (d.v u) (d.g u) (d.h u)) :
    InD2 (mkD6 b).p0 ((mkD6R d).p0.v u) ((mkD6R d).p0.g u) ((mkD6R d).p0.h u) ∧
    InD2 (mkD6 b).p1 ((mkD6R d).p1.v u) ((mkD6R d).p1.g u) ((mkD6R d).p1.h u) ∧
    InD2 (mkD6 b).p2 ((mkD6R d).p2.v u) ((mkD6R d).p2.g u) ((mkD6R d).p2.h u) ∧
    InD2 (mkD6 b).p3 ((mkD6R d).p3.v u) ((mkD6R d).p3.g u) ((mkD6R d).p3.h u) ∧
    InD2 (mkD6 b).p4 ((mkD6R d).p4.v u) ((mkD6R d).p4.g u) ((mkD6R d).p4.h u) ∧
    InD2 (mkD6 b).p5 ((mkD6R d).p5.v u) ((mkD6R d).p5.g u) ((mkD6R d).p5.h u) ∧
    InD2 (mkD6 b).p6 ((mkD6R d).p6.v u) ((mkD6R d).p6.g u) ((mkD6R d).p6.h u) := by
  have h0 : InD2 (oneB, zeroB, zeroB) ((d1rConst 1).v u) ((d1rConst 1).g u) ((d1rConst 1).h u) :=
    ⟨oneB_in, zeroB_in, zeroB_in⟩
  have h1 := hb
  have h2 := inD2_mul h1 hb
  have h3 := inD2_mul h2 hb
  have h4 := inD2_mul h3 hb
  have h5 := inD2_mul h4 hb
  have h6 := inD2_mul h5 hb
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

lemma inJ1_mkJR6 {o0 o1 zma : J1} {O0 O1 Z : J2R} {x : ℝ × ℝ × ℝ}
    (ho0 : InJ1 o0 O0 x) (ho1 : InJ1 o1 O1 x) (hz : InJ1 zma Z x) :
    InJ1 (mkJR6 o0 o1 zma).p1 (mkR6R O0 O1 Z).p1 x ∧
    InJ1 (mkJR6 o0 o1 zma).p2 (mkR6R O0 O1 Z).p2 x ∧
    InJ1 (mkJR6 o0 o1 zma).p3 (mkR6R O0 O1 Z).p3 x ∧
    InJ1 (mkJR6 o0 o1 zma).p4 (mkR6R O0 O1 Z).p4 x ∧
    InJ1 (mkJR6 o0 o1 zma).p5 (mkR6R O0 O1 Z).p5 x ∧
    InJ1 (mkJR6 o0 o1 zma).p6 (mkR6R O0 O1 Z).p6 x := by
  have hr0 : InJ1 ⟨oneB, zeroB, zeroB, zeroB⟩ (j2rConst 1) x := ⟨oneB_in, zeroB_in, zeroB_in, zeroB_in⟩
  have hr1 := hz
  have htz := inJ1_sc twoB_in hz
  have hpr := inJ1_mul ho0 ho1
  have hr2 := inJ1_sub (inJ1_mul htz hr1) (inJ1_mul hpr hr0)
  have hr3 := inJ1_sub (inJ1_mul htz hr2) (inJ1_mul hpr hr1)
  have hr4 := inJ1_sub (inJ1_mul htz hr3) (inJ1_mul hpr hr2)
  have hr5 := inJ1_sub (inJ1_mul htz hr4) (inJ1_mul hpr hr3)
  have hr6 := inJ1_sub (inJ1_mul htz hr5) (inJ1_mul hpr hr4)
  exact ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩

lemma inJ2_mkR6_2 {o0 o1 zma : J2} {O0 O1 Z : J2R} {x : ℝ × ℝ × ℝ}
    (ho0 : InJ2 o0 O0 x) (ho1 : InJ2 o1 O1 x) (hz : InJ2 zma Z x) :
    InJ2 (mkR6_2 o0 o1 zma).p1 (mkR6R O0 O1 Z).p1 x ∧
    InJ2 (mkR6_2 o0 o1 zma).p2 (mkR6R O0 O1 Z).p2 x ∧
    InJ2 (mkR6_2 o0 o1 zma).p3 (mkR6R O0 O1 Z).p3 x ∧
    InJ2 (mkR6_2 o0 o1 zma).p4 (mkR6R O0 O1 Z).p4 x ∧
    InJ2 (mkR6_2 o0 o1 zma).p5 (mkR6R O0 O1 Z).p5 x ∧
    InJ2 (mkR6_2 o0 o1 zma).p6 (mkR6R O0 O1 Z).p6 x := by
  have hr0 : InJ2 ⟨oneB, zeroB, zeroB, zeroB, zeroB, zeroB, zeroB, zeroB, zeroB, zeroB⟩ (j2rConst 1) x :=
    ⟨oneB_in, zeroB_in, zeroB_in, zeroB_in, zeroB_in, zeroB_in, zeroB_in, zeroB_in, zeroB_in, zeroB_in⟩
  have hr1 := hz
  have htz := inJ2_sc twoB_in hz
  have hpr := inJ2_mul ho0 ho1
  have hr2 := inJ2_sub (inJ2_mul htz hr1) (inJ2_mul hpr hr0)
  have hr3 := inJ2_sub (inJ2_mul htz hr2) (inJ2_mul hpr hr1)
  have hr4 := inJ2_sub (inJ2_mul htz hr3) (inJ2_mul hpr hr2)
  have hr5 := inJ2_sub (inJ2_mul htz hr4) (inJ2_mul hpr hr3)
  have hr6 := inJ2_sub (inJ2_mul htz hr5) (inJ2_mul hpr hr4)
  exact ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩

def b1group0 (L0 L1 L2 : Leg5 D1) (d0 d1 d2 : D1) : J1 :=
  let s0_0 := linP1D L0 q3_0 q3_1 q3_2 q3_3 q3_4
  let s1_0 := linP1D L1 q3_0 q3_1 q3_2 q3_3 q3_4
  let s2_0 := linP1D L2 q3_0 q3_1 q3_2 q3_3 q3_4
  let a0 := (d1Sc tw5_3 (js1D d0 s0_0 tc2_3))
  let a1 := (d1Sc tw5_3 (js1D d1 s1_0 tc2_3))
  let a2 := (d1Sc tw5_3 (js1D d2 s2_0 tc2_3))
  let base : J1 := ⟨bAdd tcAcc0 (bAdd a0.1 (bAdd a1.1 a2.1)), a0.2, a1.2, a2.2⟩
  j1Add base (j1Add (liftP1_01 ((p1Sc tw3 (mkJS01 s0_0 s1_0)))) (j1Add (liftP1_02 ((p1Sc tw3 (mkJS01 s0_0 s2_0)))) (liftP1_12 ((p1Sc tw3 (mkJS01 s1_0 s2_0))))))
def b1group1 (r01 r02 r12 : J1) (L0 L1 L2 : Leg5 D1) (d0 d1 d2 : D1) : J1 :=
  let s0_0 := linP1D L0 q4_0 q4_1 q4_2 q4_3 q4_4
  let s1_0 := linP1D L1 q4_0 q4_1 q4_2 q4_3 q4_4
  let s2_0 := linP1D L2 q4_0 q4_1 q4_2 q4_3 q4_4
  let s0_1 := linP1D L0 q5_0 q5_1 q5_2 q5_3 q5_4
  let s1_1 := linP1D L1 q5_0 q5_1 q5_2 q5_3 q5_4
  let s2_1 := linP1D L2 q5_0 q5_1 q5_2 q5_3 q5_4
  let s0_2 := linP1D L0 q9_0 q9_1 q9_2 q9_3 q9_4
  let s1_2 := linP1D L1 q9_0 q9_1 q9_2 q9_3 q9_4
  let s2_2 := linP1D L2 q9_0 q9_1 q9_2 q9_3 q9_4
  let a0 := (d1Add (d1Add (d1Sc tw5_4 (js1D d0 s0_0 tc2_4)) (d1Sc tw5_5 (js1D d0 s0_1 tc2_5))) (d1Sc tw5_9 (js1D d0 s0_2 tc2_9)))
  let a1 := (d1Add (d1Add (d1Sc tw5_4 (js1D d1 s1_0 tc2_4)) (d1Sc tw5_5 (js1D d1 s1_1 tc2_5))) (d1Sc tw5_9 (js1D d1 s1_2 tc2_9)))
  let a2 := (d1Add (d1Add (d1Sc tw5_4 (js1D d2 s2_0 tc2_4)) (d1Sc tw5_5 (js1D d2 s2_1 tc2_5))) (d1Sc tw5_9 (js1D d2 s2_2 tc2_9)))
  let base : J1 := ⟨bAdd a0.1 (bAdd a1.1 a2.1), a0.2, a1.2, a2.2⟩
  let cr := j1Add (mulJ1_01 r01 ((p1Add (p1Add (p1Sc tw4 (mkJS01 s0_0 s1_0)) (p1Sc tw5 (mkJS01 s0_1 s1_1))) (p1Sc tw9 (mkJS01 s0_2 s1_2))))) (j1Add (mulJ1_02 r02 ((p1Add (p1Add (p1Sc tw4 (mkJS01 s0_0 s2_0)) (p1Sc tw5 (mkJS01 s0_1 s2_1))) (p1Sc tw9 (mkJS01 s0_2 s2_2))))) (mulJ1_12 r12 ((p1Add (p1Add (p1Sc tw4 (mkJS01 s1_0 s2_0)) (p1Sc tw5 (mkJS01 s1_1 s2_1))) (p1Sc tw9 (mkJS01 s1_2 s2_2))))))
  j1Add base cr
def b1group2 (r01 r02 r12 : J1) (L0 L1 L2 : Leg5 D1) (d0 d1 d2 : D1) : J1 :=
  let s0_0 := linP1D L0 q6_0 q6_1 q6_2 q6_3 q6_4
  let s1_0 := linP1D L1 q6_0 q6_1 q6_2 q6_3 q6_4
  let s2_0 := linP1D L2 q6_0 q6_1 q6_2 q6_3 q6_4
  let s0_1 := linP1D L0 q10_0 q10_1 q10_2 q10_3 q10_4
  let s1_1 := linP1D L1 q10_0 q10_1 q10_2 q10_3 q10_4
  let s2_1 := linP1D L2 q10_0 q10_1 q10_2 q10_3 q10_4
  let a0 := (d1Add (d1Sc tw5_6 (js1D d0 s0_0 tc2_6)) (d1Sc tw5_10 (js1D d0 s0_1 tc2_10)))
  let a1 := (d1Add (d1Sc tw5_6 (js1D d1 s1_0 tc2_6)) (d1Sc tw5_10 (js1D d1 s1_1 tc2_10)))
  let a2 := (d1Add (d1Sc tw5_6 (js1D d2 s2_0 tc2_6)) (d1Sc tw5_10 (js1D d2 s2_1 tc2_10)))
  let base : J1 := ⟨bAdd a0.1 (bAdd a1.1 a2.1), a0.2, a1.2, a2.2⟩
  let cr := j1Add (mulJ1_01 r01 ((p1Add (p1Sc tw6 (mkJS01 s0_0 s1_0)) (p1Sc tw10 (mkJS01 s0_1 s1_1))))) (j1Add (mulJ1_02 r02 ((p1Add (p1Sc tw6 (mkJS01 s0_0 s2_0)) (p1Sc tw10 (mkJS01 s0_1 s2_1))))) (mulJ1_12 r12 ((p1Add (p1Sc tw6 (mkJS01 s1_0 s2_0)) (p1Sc tw10 (mkJS01 s1_1 s2_1))))))
  j1Add base cr
def b1group3 (r01 r02 r12 : J1) (L0 L1 L2 : Leg5 D1) (d0 d1 d2 : D1) : J1 :=
  let s0_0 := linP1D L0 q7_0 q7_1 q7_2 q7_3 q7_4
  let s1_0 := linP1D L1 q7_0 q7_1 q7_2 q7_3 q7_4
  let s2_0 := linP1D L2 q7_0 q7_1 q7_2 q7_3 q7_4
  let s0_1 := linP1D L0 q11_0 q11_1 q11_2 q11_3 q11_4
  let s1_1 := linP1D L1 q11_0 q11_1 q11_2 q11_3 q11_4
  let s2_1 := linP1D L2 q11_0 q11_1 q11_2 q11_3 q11_4
  let a0 := (d1Add (d1Sc tw5_7 (js1D d0 s0_0 tc2_7)) (d1Sc tw5_11 (js1D d0 s0_1 tc2_11)))
  let a1 := (d1Add (d1Sc tw5_7 (js1D d1 s1_0 tc2_7)) (d1Sc tw5_11 (js1D d1 s1_1 tc2_11)))
  let a2 := (d1Add (d1Sc tw5_7 (js1D d2 s2_0 tc2_7)) (d1Sc tw5_11 (js1D d2 s2_1 tc2_11)))
  let base : J1 := ⟨bAdd a0.1 (bAdd a1.1 a2.1), a0.2, a1.2, a2.2⟩
  let cr := j1Add (mulJ1_01 r01 ((p1Add (p1Sc tw7 (mkJS01 s0_0 s1_0)) (p1Sc tw11 (mkJS01 s0_1 s1_1))))) (j1Add (mulJ1_02 r02 ((p1Add (p1Sc tw7 (mkJS01 s0_0 s2_0)) (p1Sc tw11 (mkJS01 s0_1 s2_1))))) (mulJ1_12 r12 ((p1Add (p1Sc tw7 (mkJS01 s1_0 s2_0)) (p1Sc tw11 (mkJS01 s1_1 s2_1))))))
  j1Add base cr
def b1group4 (r01 r02 r12 : J1) (L0 L1 L2 : Leg5 D1) (d0 d1 d2 : D1) : J1 :=
  let s0_0 := linP1D L0 q1_0 q1_1 q1_2 q1_3 q1_4
  let s1_0 := linP1D L1 q1_0 q1_1 q1_2 q1_3 q1_4
  let s2_0 := linP1D L2 q1_0 q1_1 q1_2 q1_3 q1_4
  let s0_1 := linP1D L0 q12_0 q12_1 q12_2 q12_3 q12_4
  let s1_1 := linP1D L1 q12_0 q12_1 q12_2 q12_3 q12_4
  let s2_1 := linP1D L2 q12_0 q12_1 q12_2 q12_3 q12_4
  let a0 := (d1Add (d1Sc tw5_1 (js1D d0 s0_0 tc2_1)) (d1Sc tw5_12 (js1D d0 s0_1 tc2_12)))
  let a1 := (d1Add (d1Sc tw5_1 (js1D d1 s1_0 tc2_1)) (d1Sc tw5_12 (js1D d1 s1_1 tc2_12)))
  let a2 := (d1Add (d1Sc tw5_1 (js1D d2 s2_0 tc2_1)) (d1Sc tw5_12 (js1D d2 s2_1 tc2_12)))
  let base : J1 := ⟨bAdd a0.1 (bAdd a1.1 a2.1), a0.2, a1.2, a2.2⟩
  let cr := j1Add (mulJ1_01 r01 ((p1Add (p1Sc tw1 (mkJS01 s0_0 s1_0)) (p1Sc tw12 (mkJS01 s0_1 s1_1))))) (j1Add (mulJ1_02 r02 ((p1Add (p1Sc tw1 (mkJS01 s0_0 s2_0)) (p1Sc tw12 (mkJS01 s0_1 s2_1))))) (mulJ1_12 r12 ((p1Add (p1Sc tw1 (mkJS01 s1_0 s2_0)) (p1Sc tw12 (mkJS01 s1_1 s2_1))))))
  j1Add base cr
def b1group5 (r01 r02 r12 : J1) (L0 L1 L2 : Leg5 D1) (d0 d1 d2 : D1) : J1 :=
  let s0_0 := linP1D L0 q2_0 q2_1 q2_2 q2_3 q2_4
  let s1_0 := linP1D L1 q2_0 q2_1 q2_2 q2_3 q2_4
  let s2_0 := linP1D L2 q2_0 q2_1 q2_2 q2_3 q2_4
  let s0_1 := linP1D L0 q8_0 q8_1 q8_2 q8_3 q8_4
  let s1_1 := linP1D L1 q8_0 q8_1 q8_2 q8_3 q8_4
  let s2_1 := linP1D L2 q8_0 q8_1 q8_2 q8_3 q8_4
  let s0_2 := linP1D L0 q13_0 q13_1 q13_2 q13_3 q13_4
  let s1_2 := linP1D L1 q13_0 q13_1 q13_2 q13_3 q13_4
  let s2_2 := linP1D L2 q13_0 q13_1 q13_2 q13_3 q13_4
  let a0 := (d1Add (d1Add (d1Sc tw5_2 (js1D d0 s0_0 tc2_2)) (d1Sc tw5_8 (js1D d0 s0_1 tc2_8))) (d1Sc tw5_13 (js1D d0 s0_2 tc2_13)))
  let a1 := (d1Add (d1Add (d1Sc tw5_2 (js1D d1 s1_0 tc2_2)) (d1Sc tw5_8 (js1D d1 s1_1 tc2_8))) (d1Sc tw5_13 (js1D d1 s1_2 tc2_13)))
  let a2 := (d1Add (d1Add (d1Sc tw5_2 (js1D d2 s2_0 tc2_2)) (d1Sc tw5_8 (js1D d2 s2_1 tc2_8))) (d1Sc tw5_13 (js1D d2 s2_2 tc2_13)))
  let base : J1 := ⟨bAdd a0.1 (bAdd a1.1 a2.1), a0.2, a1.2, a2.2⟩
  let cr := j1Add (mulJ1_01 r01 ((p1Add (p1Add (p1Sc tw2 (mkJS01 s0_0 s1_0)) (p1Sc tw8 (mkJS01 s0_1 s1_1))) (p1Sc tw13 (mkJS01 s0_2 s1_2))))) (j1Add (mulJ1_02 r02 ((p1Add (p1Add (p1Sc tw2 (mkJS01 s0_0 s2_0)) (p1Sc tw8 (mkJS01 s0_1 s2_1))) (p1Sc tw13 (mkJS01 s0_2 s2_2))))) (mulJ1_12 r12 ((p1Add (p1Add (p1Sc tw2 (mkJS01 s1_0 s2_0)) (p1Sc tw8 (mkJS01 s1_1 s2_1))) (p1Sc tw13 (mkJS01 s1_2 s2_2))))))
  j1Add base cr
def b1group6 (r01 r02 r12 : J1) (L0 L1 L2 : Leg5 D1) (d0 d1 d2 : D1) : J1 :=
  let s0_0 := linP1D L0 q0_0 q0_1 q0_2 q0_3 q0_4
  let s1_0 := linP1D L1 q0_0 q0_1 q0_2 q0_3 q0_4
  let s2_0 := linP1D L2 q0_0 q0_1 q0_2 q0_3 q0_4
  let s0_1 := linP1D L0 q14_0 q14_1 q14_2 q14_3 q14_4
  let s1_1 := linP1D L1 q14_0 q14_1 q14_2 q14_3 q14_4
  let s2_1 := linP1D L2 q14_0 q14_1 q14_2 q14_3 q14_4
  let a0 := (d1Add (d1Sc tw5_0 (js1D d0 s0_0 tc2_0)) (d1Sc tw5_14 (js1D d0 s0_1 tc2_14)))
  let a1 := (d1Add (d1Sc tw5_0 (js1D d1 s1_0 tc2_0)) (d1Sc tw5_14 (js1D d1 s1_1 tc2_14)))
  let a2 := (d1Add (d1Sc tw5_0 (js1D d2 s2_0 tc2_0)) (d1Sc tw5_14 (js1D d2 s2_1 tc2_14)))
  let base : J1 := ⟨bAdd a0.1 (bAdd a1.1 a2.1), a0.2, a1.2, a2.2⟩
  let cr := j1Add (mulJ1_01 r01 ((p1Add (p1Sc tw0 (mkJS01 s0_0 s1_0)) (p1Sc tw14 (mkJS01 s0_1 s1_1))))) (j1Add (mulJ1_02 r02 ((p1Add (p1Sc tw0 (mkJS01 s0_0 s2_0)) (p1Sc tw14 (mkJS01 s0_1 s2_1))))) (mulJ1_12 r12 ((p1Add (p1Sc tw0 (mkJS01 s1_0 s2_0)) (p1Sc tw14 (mkJS01 s1_1 s2_1))))))
  j1Add base cr
def b2group0 (L0 L1 L2 : Leg5 D2) (d0 d1 d2 : D2) : HMat :=
  let s0_0 := linP2D L0 q3_0 q3_1 q3_2 q3_3 q3_4
  let s1_0 := linP2D L1 q3_0 q3_1 q3_2 q3_3 q3_4
  let s2_0 := linP2D L2 q3_0 q3_1 q3_2 q3_3 q3_4
  let p01 := (p2Sc tw3 (mkP01 s0_0 s1_0))
  let p02 := (p2Sc tw3 (mkP01 s0_0 s2_0))
  let p12 := (p2Sc tw3 (mkP01 s1_0 s2_0))
  ⟨bAdd ((pDiag tw5_3 s0_0 d0 tc2_3)) (bAdd p01.haa p02.haa), p01.hab, p02.hab,
   bAdd ((pDiag tw5_3 s1_0 d1 tc2_3)) (bAdd p01.hbb p12.haa), p12.hab, bAdd ((pDiag tw5_3 s2_0 d2 tc2_3)) (bAdd p02.hbb p12.hbb)⟩
def b2group1 (r01 r02 r12 : J2) (L0 L1 L2 : Leg5 D2) (d0 d1 d2 : D2) : HMat :=
  let s0_0 := linP2D L0 q4_0 q4_1 q4_2 q4_3 q4_4
  let s1_0 := linP2D L1 q4_0 q4_1 q4_2 q4_3 q4_4
  let s2_0 := linP2D L2 q4_0 q4_1 q4_2 q4_3 q4_4
  let s0_1 := linP2D L0 q5_0 q5_1 q5_2 q5_3 q5_4
  let s1_1 := linP2D L1 q5_0 q5_1 q5_2 q5_3 q5_4
  let s2_1 := linP2D L2 q5_0 q5_1 q5_2 q5_3 q5_4
  let s0_2 := linP2D L0 q9_0 q9_1 q9_2 q9_3 q9_4
  let s1_2 := linP2D L1 q9_0 q9_1 q9_2 q9_3 q9_4
  let s2_2 := linP2D L2 q9_0 q9_1 q9_2 q9_3 q9_4
  let m01 := mulR01 r01 ((p2Add (p2Add (p2Sc tw4 (mkP01 s0_0 s1_0)) (p2Sc tw5 (mkP01 s0_1 s1_1))) (p2Sc tw9 (mkP01 s0_2 s1_2))))
  let m02 := mulR02 r02 ((p2Add (p2Add (p2Sc tw4 (mkP01 s0_0 s2_0)) (p2Sc tw5 (mkP01 s0_1 s2_1))) (p2Sc tw9 (mkP01 s0_2 s2_2))))
  let m12 := mulR12 r12 ((p2Add (p2Add (p2Sc tw4 (mkP01 s1_0 s2_0)) (p2Sc tw5 (mkP01 s1_1 s2_1))) (p2Sc tw9 (mkP01 s1_2 s2_2))))
  let h := hAdd m01 (hAdd m02 m12)
  ⟨bAdd h.h00 ((bAdd (bAdd (pDiag tw5_4 s0_0 d0 tc2_4) (pDiag tw5_5 s0_1 d0 tc2_5)) (pDiag tw5_9 s0_2 d0 tc2_9))), h.h01, h.h02,
   bAdd h.h11 ((bAdd (bAdd (pDiag tw5_4 s1_0 d1 tc2_4) (pDiag tw5_5 s1_1 d1 tc2_5)) (pDiag tw5_9 s1_2 d1 tc2_9))), h.h12, bAdd h.h22 ((bAdd (bAdd (pDiag tw5_4 s2_0 d2 tc2_4) (pDiag tw5_5 s2_1 d2 tc2_5)) (pDiag tw5_9 s2_2 d2 tc2_9)))⟩
def b2group2 (r01 r02 r12 : J2) (L0 L1 L2 : Leg5 D2) (d0 d1 d2 : D2) : HMat :=
  let s0_0 := linP2D L0 q6_0 q6_1 q6_2 q6_3 q6_4
  let s1_0 := linP2D L1 q6_0 q6_1 q6_2 q6_3 q6_4
  let s2_0 := linP2D L2 q6_0 q6_1 q6_2 q6_3 q6_4
  let s0_1 := linP2D L0 q10_0 q10_1 q10_2 q10_3 q10_4
  let s1_1 := linP2D L1 q10_0 q10_1 q10_2 q10_3 q10_4
  let s2_1 := linP2D L2 q10_0 q10_1 q10_2 q10_3 q10_4
  let m01 := mulR01 r01 ((p2Add (p2Sc tw6 (mkP01 s0_0 s1_0)) (p2Sc tw10 (mkP01 s0_1 s1_1))))
  let m02 := mulR02 r02 ((p2Add (p2Sc tw6 (mkP01 s0_0 s2_0)) (p2Sc tw10 (mkP01 s0_1 s2_1))))
  let m12 := mulR12 r12 ((p2Add (p2Sc tw6 (mkP01 s1_0 s2_0)) (p2Sc tw10 (mkP01 s1_1 s2_1))))
  let h := hAdd m01 (hAdd m02 m12)
  ⟨bAdd h.h00 ((bAdd (pDiag tw5_6 s0_0 d0 tc2_6) (pDiag tw5_10 s0_1 d0 tc2_10))), h.h01, h.h02,
   bAdd h.h11 ((bAdd (pDiag tw5_6 s1_0 d1 tc2_6) (pDiag tw5_10 s1_1 d1 tc2_10))), h.h12, bAdd h.h22 ((bAdd (pDiag tw5_6 s2_0 d2 tc2_6) (pDiag tw5_10 s2_1 d2 tc2_10)))⟩
def b2group3 (r01 r02 r12 : J2) (L0 L1 L2 : Leg5 D2) (d0 d1 d2 : D2) : HMat :=
  let s0_0 := linP2D L0 q7_0 q7_1 q7_2 q7_3 q7_4
  let s1_0 := linP2D L1 q7_0 q7_1 q7_2 q7_3 q7_4
  let s2_0 := linP2D L2 q7_0 q7_1 q7_2 q7_3 q7_4
  let s0_1 := linP2D L0 q11_0 q11_1 q11_2 q11_3 q11_4
  let s1_1 := linP2D L1 q11_0 q11_1 q11_2 q11_3 q11_4
  let s2_1 := linP2D L2 q11_0 q11_1 q11_2 q11_3 q11_4
  let m01 := mulR01 r01 ((p2Add (p2Sc tw7 (mkP01 s0_0 s1_0)) (p2Sc tw11 (mkP01 s0_1 s1_1))))
  let m02 := mulR02 r02 ((p2Add (p2Sc tw7 (mkP01 s0_0 s2_0)) (p2Sc tw11 (mkP01 s0_1 s2_1))))
  let m12 := mulR12 r12 ((p2Add (p2Sc tw7 (mkP01 s1_0 s2_0)) (p2Sc tw11 (mkP01 s1_1 s2_1))))
  let h := hAdd m01 (hAdd m02 m12)
  ⟨bAdd h.h00 ((bAdd (pDiag tw5_7 s0_0 d0 tc2_7) (pDiag tw5_11 s0_1 d0 tc2_11))), h.h01, h.h02,
   bAdd h.h11 ((bAdd (pDiag tw5_7 s1_0 d1 tc2_7) (pDiag tw5_11 s1_1 d1 tc2_11))), h.h12, bAdd h.h22 ((bAdd (pDiag tw5_7 s2_0 d2 tc2_7) (pDiag tw5_11 s2_1 d2 tc2_11)))⟩
def b2group4 (r01 r02 r12 : J2) (L0 L1 L2 : Leg5 D2) (d0 d1 d2 : D2) : HMat :=
  let s0_0 := linP2D L0 q1_0 q1_1 q1_2 q1_3 q1_4
  let s1_0 := linP2D L1 q1_0 q1_1 q1_2 q1_3 q1_4
  let s2_0 := linP2D L2 q1_0 q1_1 q1_2 q1_3 q1_4
  let s0_1 := linP2D L0 q12_0 q12_1 q12_2 q12_3 q12_4
  let s1_1 := linP2D L1 q12_0 q12_1 q12_2 q12_3 q12_4
  let s2_1 := linP2D L2 q12_0 q12_1 q12_2 q12_3 q12_4
  let m01 := mulR01 r01 ((p2Add (p2Sc tw1 (mkP01 s0_0 s1_0)) (p2Sc tw12 (mkP01 s0_1 s1_1))))
  let m02 := mulR02 r02 ((p2Add (p2Sc tw1 (mkP01 s0_0 s2_0)) (p2Sc tw12 (mkP01 s0_1 s2_1))))
  let m12 := mulR12 r12 ((p2Add (p2Sc tw1 (mkP01 s1_0 s2_0)) (p2Sc tw12 (mkP01 s1_1 s2_1))))
  let h := hAdd m01 (hAdd m02 m12)
  ⟨bAdd h.h00 ((bAdd (pDiag tw5_1 s0_0 d0 tc2_1) (pDiag tw5_12 s0_1 d0 tc2_12))), h.h01, h.h02,
   bAdd h.h11 ((bAdd (pDiag tw5_1 s1_0 d1 tc2_1) (pDiag tw5_12 s1_1 d1 tc2_12))), h.h12, bAdd h.h22 ((bAdd (pDiag tw5_1 s2_0 d2 tc2_1) (pDiag tw5_12 s2_1 d2 tc2_12)))⟩
def b2group5 (r01 r02 r12 : J2) (L0 L1 L2 : Leg5 D2) (d0 d1 d2 : D2) : HMat :=
  let s0_0 := linP2D L0 q2_0 q2_1 q2_2 q2_3 q2_4
  let s1_0 := linP2D L1 q2_0 q2_1 q2_2 q2_3 q2_4
  let s2_0 := linP2D L2 q2_0 q2_1 q2_2 q2_3 q2_4
  let s0_1 := linP2D L0 q8_0 q8_1 q8_2 q8_3 q8_4
  let s1_1 := linP2D L1 q8_0 q8_1 q8_2 q8_3 q8_4
  let s2_1 := linP2D L2 q8_0 q8_1 q8_2 q8_3 q8_4
  let s0_2 := linP2D L0 q13_0 q13_1 q13_2 q13_3 q13_4
  let s1_2 := linP2D L1 q13_0 q13_1 q13_2 q13_3 q13_4
  let s2_2 := linP2D L2 q13_0 q13_1 q13_2 q13_3 q13_4
  let m01 := mulR01 r01 ((p2Add (p2Add (p2Sc tw2 (mkP01 s0_0 s1_0)) (p2Sc tw8 (mkP01 s0_1 s1_1))) (p2Sc tw13 (mkP01 s0_2 s1_2))))
  let m02 := mulR02 r02 ((p2Add (p2Add (p2Sc tw2 (mkP01 s0_0 s2_0)) (p2Sc tw8 (mkP01 s0_1 s2_1))) (p2Sc tw13 (mkP01 s0_2 s2_2))))
  let m12 := mulR12 r12 ((p2Add (p2Add (p2Sc tw2 (mkP01 s1_0 s2_0)) (p2Sc tw8 (mkP01 s1_1 s2_1))) (p2Sc tw13 (mkP01 s1_2 s2_2))))
  let h := hAdd m01 (hAdd m02 m12)
  ⟨bAdd h.h00 ((bAdd (bAdd (pDiag tw5_2 s0_0 d0 tc2_2) (pDiag tw5_8 s0_1 d0 tc2_8)) (pDiag tw5_13 s0_2 d0 tc2_13))), h.h01, h.h02,
   bAdd h.h11 ((bAdd (bAdd (pDiag tw5_2 s1_0 d1 tc2_2) (pDiag tw5_8 s1_1 d1 tc2_8)) (pDiag tw5_13 s1_2 d1 tc2_13))), h.h12, bAdd h.h22 ((bAdd (bAdd (pDiag tw5_2 s2_0 d2 tc2_2) (pDiag tw5_8 s2_1 d2 tc2_8)) (pDiag tw5_13 s2_2 d2 tc2_13)))⟩
def b2group6 (r01 r02 r12 : J2) (L0 L1 L2 : Leg5 D2) (d0 d1 d2 : D2) : HMat :=
  let s0_0 := linP2D L0 q0_0 q0_1 q0_2 q0_3 q0_4
  let s1_0 := linP2D L1 q0_0 q0_1 q0_2 q0_3 q0_4
  let s2_0 := linP2D L2 q0_0 q0_1 q0_2 q0_3 q0_4
  let s0_1 := linP2D L0 q14_0 q14_1 q14_2 q14_3 q14_4
  let s1_1 := linP2D L1 q14_0 q14_1 q14_2 q14_3 q14_4
  let s2_1 := linP2D L2 q14_0 q14_1 q14_2 q14_3 q14_4
  let m01 := mulR01 r01 ((p2Add (p2Sc tw0 (mkP01 s0_0 s1_0)) (p2Sc tw14 (mkP01 s0_1 s1_1))))
  let m02 := mulR02 r02 ((p2Add (p2Sc tw0 (mkP01 s0_0 s2_0)) (p2Sc tw14 (mkP01 s0_1 s2_1))))
  let m12 := mulR12 r12 ((p2Add (p2Sc tw0 (mkP01 s1_0 s2_0)) (p2Sc tw14 (mkP01 s1_1 s2_1))))
  let h := hAdd m01 (hAdd m02 m12)
  ⟨bAdd h.h00 ((bAdd (pDiag tw5_0 s0_0 d0 tc2_0) (pDiag tw5_14 s0_1 d0 tc2_14))), h.h01, h.h02,
   bAdd h.h11 ((bAdd (pDiag tw5_0 s1_0 d1 tc2_0) (pDiag tw5_14 s1_1 d1 tc2_14))), h.h12, bAdd h.h22 ((bAdd (pDiag tw5_0 s2_0 d2 tc2_0) (pDiag tw5_14 s2_1 d2 tc2_14)))⟩
noncomputable def groupR0 (leg0 leg1 leg2 : Leg5 D1R) (d0 d1 d2 : D1R) : J2R :=
  let s0_0 := linPR leg0 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  let s1_0 := linPR leg1 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  let s2_0 := linPR leg2 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  let a0 := (d1rSc (((83391 : ℚ) / 1000000000) : ℝ) (jsRD d0 s0_0 (((3797737 : ℚ) / 62500000) : ℝ)))
  let a1 := (d1rSc (((83391 : ℚ) / 1000000000) : ℝ) (jsRD d1 s1_0 (((3797737 : ℚ) / 62500000) : ℝ)))
  let a2 := (d1rSc (((83391 : ℚ) / 1000000000) : ℝ) (jsRD d2 s2_0 (((3797737 : ℚ) / 62500000) : ℝ)))
  let base := j2rAdd (j2rConst (((1202732241928604079 : ℚ) / 31250000000000000000000000) : ℝ)) (j2rAdd (liftD0 a0) (j2rAdd (liftD1 a1) (liftD2 a2)))
  j2rAdd base (j2rAdd (liftP01 ((p2rSc (((83391 : ℚ) / 200000000) : ℝ) (mkP2R s0_0 s1_0)))) (j2rAdd (liftP02 ((p2rSc (((83391 : ℚ) / 200000000) : ℝ) (mkP2R s0_0 s2_0)))) (liftP12 ((p2rSc (((83391 : ℚ) / 200000000) : ℝ) (mkP2R s1_0 s2_0))))))
noncomputable def groupR1 (r01 r02 r12 : J2R) (leg0 leg1 leg2 : Leg5 D1R) (d0 d1 d2 : D1R) : J2R :=
  let s0_0 := linPR leg0 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  let s1_0 := linPR leg1 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  let s2_0 := linPR leg2 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  let s0_1 := linPR leg0 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  let s1_1 := linPR leg1 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  let s2_1 := linPR leg2 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  let s0_2 := linPR leg0 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  let s1_2 := linPR leg1 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  let s2_2 := linPR leg2 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  let a0 := (d1rAdd (d1rAdd (d1rSc (((54844083 : ℚ) / 2500000000) : ℝ) (jsRD d0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((147609 : ℚ) / 2500000000) : ℝ) (jsRD d0 s0_1 ((0 : ℚ) : ℝ)))) (d1rSc (((12903219 : ℚ) / 1000000000) : ℝ) (jsRD d0 s0_2 ((0 : ℚ) : ℝ))))
  let a1 := (d1rAdd (d1rAdd (d1rSc (((54844083 : ℚ) / 2500000000) : ℝ) (jsRD d1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((147609 : ℚ) / 2500000000) : ℝ) (jsRD d1 s1_1 ((0 : ℚ) : ℝ)))) (d1rSc (((12903219 : ℚ) / 1000000000) : ℝ) (jsRD d1 s1_2 ((0 : ℚ) : ℝ))))
  let a2 := (d1rAdd (d1rAdd (d1rSc (((54844083 : ℚ) / 2500000000) : ℝ) (jsRD d2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((147609 : ℚ) / 2500000000) : ℝ) (jsRD d2 s2_1 ((0 : ℚ) : ℝ)))) (d1rSc (((12903219 : ℚ) / 1000000000) : ℝ) (jsRD d2 s2_2 ((0 : ℚ) : ℝ))))
  let base := j2rAdd (liftD0 a0) (j2rAdd (liftD1 a1) (liftD2 a2))
  let cr := j2rAdd (mulJR01 r01 ((p2rAdd (p2rAdd (p2rSc (((54844083 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((147609 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s1_1))) (p2rSc (((12903219 : ℚ) / 200000000) : ℝ) (mkP2R s0_2 s1_2))))) (j2rAdd (mulJR02 r02 ((p2rAdd (p2rAdd (p2rSc (((54844083 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((147609 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s2_1))) (p2rSc (((12903219 : ℚ) / 200000000) : ℝ) (mkP2R s0_2 s2_2))))) (mulJR12 r12 ((p2rAdd (p2rAdd (p2rSc (((54844083 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((147609 : ℚ) / 500000000) : ℝ) (mkP2R s1_1 s2_1))) (p2rSc (((12903219 : ℚ) / 200000000) : ℝ) (mkP2R s1_2 s2_2))))))
  j2rAdd base cr
noncomputable def groupR2 (r01 r02 r12 : J2R) (leg0 leg1 leg2 : Leg5 D1R) (d0 d1 d2 : D1R) : J2R :=
  let s0_0 := linPR leg0 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  let s1_0 := linPR leg1 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  let s2_0 := linPR leg2 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  let s0_1 := linPR leg0 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  let s1_1 := linPR leg1 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  let s2_1 := linPR leg2 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  let a0 := (d1rAdd (d1rSc (((37298363 : ℚ) / 2500000000) : ℝ) (jsRD d0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((64676041 : ℚ) / 5000000000) : ℝ) (jsRD d0 s0_1 ((0 : ℚ) : ℝ))))
  let a1 := (d1rAdd (d1rSc (((37298363 : ℚ) / 2500000000) : ℝ) (jsRD d1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((64676041 : ℚ) / 5000000000) : ℝ) (jsRD d1 s1_1 ((0 : ℚ) : ℝ))))
  let a2 := (d1rAdd (d1rSc (((37298363 : ℚ) / 2500000000) : ℝ) (jsRD d2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((64676041 : ℚ) / 5000000000) : ℝ) (jsRD d2 s2_1 ((0 : ℚ) : ℝ))))
  let base := j2rAdd (liftD0 a0) (j2rAdd (liftD1 a1) (liftD2 a2))
  let cr := j2rAdd (mulJR01 r01 ((p2rAdd (p2rSc (((37298363 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((64676041 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s1_1))))) (j2rAdd (mulJR02 r02 ((p2rAdd (p2rSc (((37298363 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((64676041 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s2_1))))) (mulJR12 r12 ((p2rAdd (p2rSc (((37298363 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((64676041 : ℚ) / 1000000000) : ℝ) (mkP2R s1_1 s2_1))))))
  j2rAdd base cr
noncomputable def groupR3 (r01 r02 r12 : J2R) (leg0 leg1 leg2 : Leg5 D1R) (d0 d1 d2 : D1R) : J2R :=
  let s0_0 := linPR leg0 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  let s1_0 := linPR leg1 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  let s2_0 := linPR leg2 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  let s0_1 := linPR leg0 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  let s1_1 := linPR leg1 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  let s2_1 := linPR leg2 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  let a0 := (d1rAdd (d1rSc (((68328371 : ℚ) / 2500000000) : ℝ) (jsRD d0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((2320989 : ℚ) / 2500000000) : ℝ) (jsRD d0 s0_1 ((0 : ℚ) : ℝ))))
  let a1 := (d1rAdd (d1rSc (((68328371 : ℚ) / 2500000000) : ℝ) (jsRD d1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((2320989 : ℚ) / 2500000000) : ℝ) (jsRD d1 s1_1 ((0 : ℚ) : ℝ))))
  let a2 := (d1rAdd (d1rSc (((68328371 : ℚ) / 2500000000) : ℝ) (jsRD d2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((2320989 : ℚ) / 2500000000) : ℝ) (jsRD d2 s2_1 ((0 : ℚ) : ℝ))))
  let base := j2rAdd (liftD0 a0) (j2rAdd (liftD1 a1) (liftD2 a2))
  let cr := j2rAdd (mulJR01 r01 ((p2rAdd (p2rSc (((68328371 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((2320989 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s1_1))))) (j2rAdd (mulJR02 r02 ((p2rAdd (p2rSc (((68328371 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((2320989 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s2_1))))) (mulJR12 r12 ((p2rAdd (p2rSc (((68328371 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((2320989 : ℚ) / 500000000) : ℝ) (mkP2R s1_1 s2_1))))))
  j2rAdd base cr
noncomputable def groupR4 (r01 r02 r12 : J2R) (leg0 leg1 leg2 : Leg5 D1R) (d0 d1 d2 : D1R) : J2R :=
  let s0_0 := linPR leg0 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  let s1_0 := linPR leg1 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  let s2_0 := linPR leg2 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  let s0_1 := linPR leg0 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  let s1_1 := linPR leg1 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  let s2_1 := linPR leg2 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  let a0 := (d1rAdd (d1rSc (((20242407 : ℚ) / 5000000000) : ℝ) (jsRD d0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((303728649 : ℚ) / 5000000000) : ℝ) (jsRD d0 s0_1 ((0 : ℚ) : ℝ))))
  let a1 := (d1rAdd (d1rSc (((20242407 : ℚ) / 5000000000) : ℝ) (jsRD d1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((303728649 : ℚ) / 5000000000) : ℝ) (jsRD d1 s1_1 ((0 : ℚ) : ℝ))))
  let a2 := (d1rAdd (d1rSc (((20242407 : ℚ) / 5000000000) : ℝ) (jsRD d2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((303728649 : ℚ) / 5000000000) : ℝ) (jsRD d2 s2_1 ((0 : ℚ) : ℝ))))
  let base := j2rAdd (liftD0 a0) (j2rAdd (liftD1 a1) (liftD2 a2))
  let cr := j2rAdd (mulJR01 r01 ((p2rAdd (p2rSc (((20242407 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((303728649 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s1_1))))) (j2rAdd (mulJR02 r02 ((p2rAdd (p2rSc (((20242407 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((303728649 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s2_1))))) (mulJR12 r12 ((p2rAdd (p2rSc (((20242407 : ℚ) / 1000000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((303728649 : ℚ) / 1000000000) : ℝ) (mkP2R s1_1 s2_1))))))
  j2rAdd base cr
noncomputable def groupR5 (r01 r02 r12 : J2R) (leg0 leg1 leg2 : Leg5 D1R) (d0 d1 d2 : D1R) : J2R :=
  let s0_0 := linPR leg0 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  let s1_0 := linPR leg1 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  let s2_0 := linPR leg2 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  let s0_1 := linPR leg0 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  let s1_1 := linPR leg1 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  let s2_1 := linPR leg2 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  let s0_2 := linPR leg0 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  let s1_2 := linPR leg1 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  let s2_2 := linPR leg2 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  let a0 := (d1rAdd (d1rAdd (d1rSc (((3252431 : ℚ) / 5000000000) : ℝ) (jsRD d0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((6409741 : ℚ) / 500000000) : ℝ) (jsRD d0 s0_1 ((0 : ℚ) : ℝ)))) (d1rSc (((49803731 : ℚ) / 5000000000) : ℝ) (jsRD d0 s0_2 ((0 : ℚ) : ℝ))))
  let a1 := (d1rAdd (d1rAdd (d1rSc (((3252431 : ℚ) / 5000000000) : ℝ) (jsRD d1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((6409741 : ℚ) / 500000000) : ℝ) (jsRD d1 s1_1 ((0 : ℚ) : ℝ)))) (d1rSc (((49803731 : ℚ) / 5000000000) : ℝ) (jsRD d1 s1_2 ((0 : ℚ) : ℝ))))
  let a2 := (d1rAdd (d1rAdd (d1rSc (((3252431 : ℚ) / 5000000000) : ℝ) (jsRD d2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((6409741 : ℚ) / 500000000) : ℝ) (jsRD d2 s2_1 ((0 : ℚ) : ℝ)))) (d1rSc (((49803731 : ℚ) / 5000000000) : ℝ) (jsRD d2 s2_2 ((0 : ℚ) : ℝ))))
  let base := j2rAdd (liftD0 a0) (j2rAdd (liftD1 a1) (liftD2 a2))
  let cr := j2rAdd (mulJR01 r01 ((p2rAdd (p2rAdd (p2rSc (((3252431 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((6409741 : ℚ) / 100000000) : ℝ) (mkP2R s0_1 s1_1))) (p2rSc (((49803731 : ℚ) / 1000000000) : ℝ) (mkP2R s0_2 s1_2))))) (j2rAdd (mulJR02 r02 ((p2rAdd (p2rAdd (p2rSc (((3252431 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((6409741 : ℚ) / 100000000) : ℝ) (mkP2R s0_1 s2_1))) (p2rSc (((49803731 : ℚ) / 1000000000) : ℝ) (mkP2R s0_2 s2_2))))) (mulJR12 r12 ((p2rAdd (p2rAdd (p2rSc (((3252431 : ℚ) / 1000000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((6409741 : ℚ) / 100000000) : ℝ) (mkP2R s1_1 s2_1))) (p2rSc (((49803731 : ℚ) / 1000000000) : ℝ) (mkP2R s1_2 s2_2))))))
  j2rAdd base cr
noncomputable def groupR6 (r01 r02 r12 : J2R) (leg0 leg1 leg2 : Leg5 D1R) (d0 d1 d2 : D1R) : J2R :=
  let s0_0 := linPR leg0 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  let s1_0 := linPR leg1 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  let s2_0 := linPR leg2 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  let s0_1 := linPR leg0 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  let s1_1 := linPR leg1 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  let s2_1 := linPR leg2 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  let a0 := (d1rAdd (d1rSc (((39792903 : ℚ) / 2500000000) : ℝ) (jsRD d0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((23801647 : ℚ) / 5000000000) : ℝ) (jsRD d0 s0_1 ((0 : ℚ) : ℝ))))
  let a1 := (d1rAdd (d1rSc (((39792903 : ℚ) / 2500000000) : ℝ) (jsRD d1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((23801647 : ℚ) / 5000000000) : ℝ) (jsRD d1 s1_1 ((0 : ℚ) : ℝ))))
  let a2 := (d1rAdd (d1rSc (((39792903 : ℚ) / 2500000000) : ℝ) (jsRD d2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((23801647 : ℚ) / 5000000000) : ℝ) (jsRD d2 s2_1 ((0 : ℚ) : ℝ))))
  let base := j2rAdd (liftD0 a0) (j2rAdd (liftD1 a1) (liftD2 a2))
  let cr := j2rAdd (mulJR01 r01 ((p2rAdd (p2rSc (((39792903 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((23801647 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s1_1))))) (j2rAdd (mulJR02 r02 ((p2rAdd (p2rSc (((39792903 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((23801647 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s2_1))))) (mulJR12 r12 ((p2rAdd (p2rSc (((39792903 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((23801647 : ℚ) / 1000000000) : ℝ) (mkP2R s1_1 s2_1))))))
  j2rAdd base cr
lemma inJ1_b1group0 {L0 L1 L2 : Leg5 D1} {d0 d1 d2 : D1}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hL0 : InLeg1 L0 leg0 x.1) (hL1 : InLeg1 L1 leg1 x.2.1) (hL2 : InLeg1 L2 leg2 x.2.2)
    (hd0 : InD1 d0 (dr0.v x.1) (dr0.g x.1)) (hd1 : InD1 d1 (dr1.v x.2.1) (dr1.g x.2.1))
    (hd2 : InD1 d2 (dr2.v x.2.2) (dr2.g x.2.2)) :
    InJ1 (b1group0 L0 L1 L2 d0 d1 d2) (groupR0 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD1_linP1D hL0 q3_0_in q3_1_in q3_2_in q3_3_in q3_4_in
  have hq1_0 := inD1_linP1D hL1 q3_0_in q3_1_in q3_2_in q3_3_in q3_4_in
  have hq2_0 := inD1_linP1D hL2 q3_0_in q3_1_in q3_2_in q3_3_in q3_4_in
  let s0_0 := linPR leg0 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  let s1_0 := linPR leg1 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  let s2_0 := linPR leg2 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  let ra0 := (d1rSc (((83391 : ℚ) / 1000000000) : ℝ) (jsRD dr0 s0_0 (((3797737 : ℚ) / 62500000) : ℝ)))
  let ra1 := (d1rSc (((83391 : ℚ) / 1000000000) : ℝ) (jsRD dr1 s1_0 (((3797737 : ℚ) / 62500000) : ℝ)))
  let ra2 := (d1rSc (((83391 : ℚ) / 1000000000) : ℝ) (jsRD dr2 s2_0 (((3797737 : ℚ) / 62500000) : ℝ)))
  let rp01 := (p2rSc (((83391 : ℚ) / 200000000) : ℝ) (mkP2R s0_0 s1_0))
  let rp02 := (p2rSc (((83391 : ℚ) / 200000000) : ℝ) (mkP2R s0_0 s2_0))
  let rp12 := (p2rSc (((83391 : ℚ) / 200000000) : ℝ) (mkP2R s1_0 s2_0))
  have ha0 : InD1 _ (ra0.v x.1) (ra0.g x.1) := (inD1_sc tw5_3_in (inD1_js1D hd0 hq0_0 tc2_3_in))
  have ha1 : InD1 _ (ra1.v x.2.1) (ra1.g x.2.1) := (inD1_sc tw5_3_in (inD1_js1D hd1 hq1_0 tc2_3_in))
  have ha2 : InD1 _ (ra2.v x.2.2) (ra2.g x.2.2) := (inD1_sc tw5_3_in (inD1_js1D hd2 hq2_0 tc2_3_in))
  have hp01 : InP12 _ rp01 x.1 x.2.1 := (inP12_sc tw3_in (inP12_mkJS01 hq0_0 hq1_0))
  have hp02 : InP12 _ rp02 x.1 x.2.2 := (inP12_sc tw3_in (inP12_mkJS01 hq0_0 hq2_0))
  have hp12 : InP12 _ rp12 x.2.1 x.2.2 := (inP12_sc tw3_in (inP12_mkJS01 hq1_0 hq2_0))
  dsimp only [b1group0, groupR0]
  exact @inJ1_base0 tcAcc0 (((1202732241928604079 : ℚ) / 31250000000000000000000000) : ℝ) tcAcc0_in _ _ _ ra0 ra1 ra2 x ha0 ha1 ha2 _ _ _ rp01 rp02 rp12 hp01 hp02 hp12
lemma inJ1_b1group1 {r01 r02 r12 : J1} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D1} {d0 d1 d2 : D1}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ1 r01 rr01 x) (hr02 : InJ1 r02 rr02 x) (hr12 : InJ1 r12 rr12 x)
    (hL0 : InLeg1 L0 leg0 x.1) (hL1 : InLeg1 L1 leg1 x.2.1) (hL2 : InLeg1 L2 leg2 x.2.2)
    (hd0 : InD1 d0 (dr0.v x.1) (dr0.g x.1)) (hd1 : InD1 d1 (dr1.v x.2.1) (dr1.g x.2.1))
    (hd2 : InD1 d2 (dr2.v x.2.2) (dr2.g x.2.2)) :
    InJ1 (b1group1 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR1 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD1_linP1D hL0 q4_0_in q4_1_in q4_2_in q4_3_in q4_4_in
  have hq1_0 := inD1_linP1D hL1 q4_0_in q4_1_in q4_2_in q4_3_in q4_4_in
  have hq2_0 := inD1_linP1D hL2 q4_0_in q4_1_in q4_2_in q4_3_in q4_4_in
  have hq0_1 := inD1_linP1D hL0 q5_0_in q5_1_in q5_2_in q5_3_in q5_4_in
  have hq1_1 := inD1_linP1D hL1 q5_0_in q5_1_in q5_2_in q5_3_in q5_4_in
  have hq2_1 := inD1_linP1D hL2 q5_0_in q5_1_in q5_2_in q5_3_in q5_4_in
  have hq0_2 := inD1_linP1D hL0 q9_0_in q9_1_in q9_2_in q9_3_in q9_4_in
  have hq1_2 := inD1_linP1D hL1 q9_0_in q9_1_in q9_2_in q9_3_in q9_4_in
  have hq2_2 := inD1_linP1D hL2 q9_0_in q9_1_in q9_2_in q9_3_in q9_4_in
  let s0_0 := linPR leg0 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  let s1_0 := linPR leg1 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  let s2_0 := linPR leg2 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  let s0_1 := linPR leg0 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  let s1_1 := linPR leg1 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  let s2_1 := linPR leg2 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  let s0_2 := linPR leg0 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  let s1_2 := linPR leg1 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  let s2_2 := linPR leg2 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  let ra0 := (d1rAdd (d1rAdd (d1rSc (((54844083 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((147609 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ)))) (d1rSc (((12903219 : ℚ) / 1000000000) : ℝ) (jsRD dr0 s0_2 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rAdd (d1rSc (((54844083 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((147609 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ)))) (d1rSc (((12903219 : ℚ) / 1000000000) : ℝ) (jsRD dr1 s1_2 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rAdd (d1rSc (((54844083 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((147609 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ)))) (d1rSc (((12903219 : ℚ) / 1000000000) : ℝ) (jsRD dr2 s2_2 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rAdd (p2rSc (((54844083 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((147609 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s1_1))) (p2rSc (((12903219 : ℚ) / 200000000) : ℝ) (mkP2R s0_2 s1_2)))
  let rp02 := (p2rAdd (p2rAdd (p2rSc (((54844083 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((147609 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s2_1))) (p2rSc (((12903219 : ℚ) / 200000000) : ℝ) (mkP2R s0_2 s2_2)))
  let rp12 := (p2rAdd (p2rAdd (p2rSc (((54844083 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((147609 : ℚ) / 500000000) : ℝ) (mkP2R s1_1 s2_1))) (p2rSc (((12903219 : ℚ) / 200000000) : ℝ) (mkP2R s1_2 s2_2)))
  have ha0 : InD1 _ (ra0.v x.1) (ra0.g x.1) := (inD1_add (inD1_add (inD1_sc tw5_4_in (inD1_js1D hd0 hq0_0 tc2_4_in)) (inD1_sc tw5_5_in (inD1_js1D hd0 hq0_1 tc2_5_in))) (inD1_sc tw5_9_in (inD1_js1D hd0 hq0_2 tc2_9_in)))
  have ha1 : InD1 _ (ra1.v x.2.1) (ra1.g x.2.1) := (inD1_add (inD1_add (inD1_sc tw5_4_in (inD1_js1D hd1 hq1_0 tc2_4_in)) (inD1_sc tw5_5_in (inD1_js1D hd1 hq1_1 tc2_5_in))) (inD1_sc tw5_9_in (inD1_js1D hd1 hq1_2 tc2_9_in)))
  have ha2 : InD1 _ (ra2.v x.2.2) (ra2.g x.2.2) := (inD1_add (inD1_add (inD1_sc tw5_4_in (inD1_js1D hd2 hq2_0 tc2_4_in)) (inD1_sc tw5_5_in (inD1_js1D hd2 hq2_1 tc2_5_in))) (inD1_sc tw5_9_in (inD1_js1D hd2 hq2_2 tc2_9_in)))
  have hp01 : InP12 _ rp01 x.1 x.2.1 := (inP12_add (inP12_add (inP12_sc tw4_in (inP12_mkJS01 hq0_0 hq1_0)) (inP12_sc tw5_in (inP12_mkJS01 hq0_1 hq1_1))) (inP12_sc tw9_in (inP12_mkJS01 hq0_2 hq1_2)))
  have hp02 : InP12 _ rp02 x.1 x.2.2 := (inP12_add (inP12_add (inP12_sc tw4_in (inP12_mkJS01 hq0_0 hq2_0)) (inP12_sc tw5_in (inP12_mkJS01 hq0_1 hq2_1))) (inP12_sc tw9_in (inP12_mkJS01 hq0_2 hq2_2)))
  have hp12 : InP12 _ rp12 x.2.1 x.2.2 := (inP12_add (inP12_add (inP12_sc tw4_in (inP12_mkJS01 hq1_0 hq2_0)) (inP12_sc tw5_in (inP12_mkJS01 hq1_1 hq2_1))) (inP12_sc tw9_in (inP12_mkJS01 hq1_2 hq2_2)))
  dsimp only [b1group1, groupR1]
  exact inJ1_add (@inJ1_base3 _ _ _ ra0 ra1 ra2 x ha0 ha1 ha2) (inJ1_add (@inJ1_mul01 _ rr01 _ rp01 x hr01 hp01) (inJ1_add (@inJ1_mul02 _ rr02 _ rp02 x hr02 hp02) (@inJ1_mul12 _ rr12 _ rp12 x hr12 hp12)))
lemma inJ1_b1group2 {r01 r02 r12 : J1} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D1} {d0 d1 d2 : D1}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ1 r01 rr01 x) (hr02 : InJ1 r02 rr02 x) (hr12 : InJ1 r12 rr12 x)
    (hL0 : InLeg1 L0 leg0 x.1) (hL1 : InLeg1 L1 leg1 x.2.1) (hL2 : InLeg1 L2 leg2 x.2.2)
    (hd0 : InD1 d0 (dr0.v x.1) (dr0.g x.1)) (hd1 : InD1 d1 (dr1.v x.2.1) (dr1.g x.2.1))
    (hd2 : InD1 d2 (dr2.v x.2.2) (dr2.g x.2.2)) :
    InJ1 (b1group2 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR2 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD1_linP1D hL0 q6_0_in q6_1_in q6_2_in q6_3_in q6_4_in
  have hq1_0 := inD1_linP1D hL1 q6_0_in q6_1_in q6_2_in q6_3_in q6_4_in
  have hq2_0 := inD1_linP1D hL2 q6_0_in q6_1_in q6_2_in q6_3_in q6_4_in
  have hq0_1 := inD1_linP1D hL0 q10_0_in q10_1_in q10_2_in q10_3_in q10_4_in
  have hq1_1 := inD1_linP1D hL1 q10_0_in q10_1_in q10_2_in q10_3_in q10_4_in
  have hq2_1 := inD1_linP1D hL2 q10_0_in q10_1_in q10_2_in q10_3_in q10_4_in
  let s0_0 := linPR leg0 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  let s1_0 := linPR leg1 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  let s2_0 := linPR leg2 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  let s0_1 := linPR leg0 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  let s1_1 := linPR leg1 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  let s2_1 := linPR leg2 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  let ra0 := (d1rAdd (d1rSc (((37298363 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((64676041 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rSc (((37298363 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((64676041 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rSc (((37298363 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((64676041 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rSc (((37298363 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((64676041 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s1_1)))
  let rp02 := (p2rAdd (p2rSc (((37298363 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((64676041 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s2_1)))
  let rp12 := (p2rAdd (p2rSc (((37298363 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((64676041 : ℚ) / 1000000000) : ℝ) (mkP2R s1_1 s2_1)))
  have ha0 : InD1 _ (ra0.v x.1) (ra0.g x.1) := (inD1_add (inD1_sc tw5_6_in (inD1_js1D hd0 hq0_0 tc2_6_in)) (inD1_sc tw5_10_in (inD1_js1D hd0 hq0_1 tc2_10_in)))
  have ha1 : InD1 _ (ra1.v x.2.1) (ra1.g x.2.1) := (inD1_add (inD1_sc tw5_6_in (inD1_js1D hd1 hq1_0 tc2_6_in)) (inD1_sc tw5_10_in (inD1_js1D hd1 hq1_1 tc2_10_in)))
  have ha2 : InD1 _ (ra2.v x.2.2) (ra2.g x.2.2) := (inD1_add (inD1_sc tw5_6_in (inD1_js1D hd2 hq2_0 tc2_6_in)) (inD1_sc tw5_10_in (inD1_js1D hd2 hq2_1 tc2_10_in)))
  have hp01 : InP12 _ rp01 x.1 x.2.1 := (inP12_add (inP12_sc tw6_in (inP12_mkJS01 hq0_0 hq1_0)) (inP12_sc tw10_in (inP12_mkJS01 hq0_1 hq1_1)))
  have hp02 : InP12 _ rp02 x.1 x.2.2 := (inP12_add (inP12_sc tw6_in (inP12_mkJS01 hq0_0 hq2_0)) (inP12_sc tw10_in (inP12_mkJS01 hq0_1 hq2_1)))
  have hp12 : InP12 _ rp12 x.2.1 x.2.2 := (inP12_add (inP12_sc tw6_in (inP12_mkJS01 hq1_0 hq2_0)) (inP12_sc tw10_in (inP12_mkJS01 hq1_1 hq2_1)))
  dsimp only [b1group2, groupR2]
  exact inJ1_add (@inJ1_base3 _ _ _ ra0 ra1 ra2 x ha0 ha1 ha2) (inJ1_add (@inJ1_mul01 _ rr01 _ rp01 x hr01 hp01) (inJ1_add (@inJ1_mul02 _ rr02 _ rp02 x hr02 hp02) (@inJ1_mul12 _ rr12 _ rp12 x hr12 hp12)))
lemma inJ1_b1group3 {r01 r02 r12 : J1} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D1} {d0 d1 d2 : D1}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ1 r01 rr01 x) (hr02 : InJ1 r02 rr02 x) (hr12 : InJ1 r12 rr12 x)
    (hL0 : InLeg1 L0 leg0 x.1) (hL1 : InLeg1 L1 leg1 x.2.1) (hL2 : InLeg1 L2 leg2 x.2.2)
    (hd0 : InD1 d0 (dr0.v x.1) (dr0.g x.1)) (hd1 : InD1 d1 (dr1.v x.2.1) (dr1.g x.2.1))
    (hd2 : InD1 d2 (dr2.v x.2.2) (dr2.g x.2.2)) :
    InJ1 (b1group3 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR3 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD1_linP1D hL0 q7_0_in q7_1_in q7_2_in q7_3_in q7_4_in
  have hq1_0 := inD1_linP1D hL1 q7_0_in q7_1_in q7_2_in q7_3_in q7_4_in
  have hq2_0 := inD1_linP1D hL2 q7_0_in q7_1_in q7_2_in q7_3_in q7_4_in
  have hq0_1 := inD1_linP1D hL0 q11_0_in q11_1_in q11_2_in q11_3_in q11_4_in
  have hq1_1 := inD1_linP1D hL1 q11_0_in q11_1_in q11_2_in q11_3_in q11_4_in
  have hq2_1 := inD1_linP1D hL2 q11_0_in q11_1_in q11_2_in q11_3_in q11_4_in
  let s0_0 := linPR leg0 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  let s1_0 := linPR leg1 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  let s2_0 := linPR leg2 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  let s0_1 := linPR leg0 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  let s1_1 := linPR leg1 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  let s2_1 := linPR leg2 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  let ra0 := (d1rAdd (d1rSc (((68328371 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((2320989 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rSc (((68328371 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((2320989 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rSc (((68328371 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((2320989 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rSc (((68328371 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((2320989 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s1_1)))
  let rp02 := (p2rAdd (p2rSc (((68328371 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((2320989 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s2_1)))
  let rp12 := (p2rAdd (p2rSc (((68328371 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((2320989 : ℚ) / 500000000) : ℝ) (mkP2R s1_1 s2_1)))
  have ha0 : InD1 _ (ra0.v x.1) (ra0.g x.1) := (inD1_add (inD1_sc tw5_7_in (inD1_js1D hd0 hq0_0 tc2_7_in)) (inD1_sc tw5_11_in (inD1_js1D hd0 hq0_1 tc2_11_in)))
  have ha1 : InD1 _ (ra1.v x.2.1) (ra1.g x.2.1) := (inD1_add (inD1_sc tw5_7_in (inD1_js1D hd1 hq1_0 tc2_7_in)) (inD1_sc tw5_11_in (inD1_js1D hd1 hq1_1 tc2_11_in)))
  have ha2 : InD1 _ (ra2.v x.2.2) (ra2.g x.2.2) := (inD1_add (inD1_sc tw5_7_in (inD1_js1D hd2 hq2_0 tc2_7_in)) (inD1_sc tw5_11_in (inD1_js1D hd2 hq2_1 tc2_11_in)))
  have hp01 : InP12 _ rp01 x.1 x.2.1 := (inP12_add (inP12_sc tw7_in (inP12_mkJS01 hq0_0 hq1_0)) (inP12_sc tw11_in (inP12_mkJS01 hq0_1 hq1_1)))
  have hp02 : InP12 _ rp02 x.1 x.2.2 := (inP12_add (inP12_sc tw7_in (inP12_mkJS01 hq0_0 hq2_0)) (inP12_sc tw11_in (inP12_mkJS01 hq0_1 hq2_1)))
  have hp12 : InP12 _ rp12 x.2.1 x.2.2 := (inP12_add (inP12_sc tw7_in (inP12_mkJS01 hq1_0 hq2_0)) (inP12_sc tw11_in (inP12_mkJS01 hq1_1 hq2_1)))
  dsimp only [b1group3, groupR3]
  exact inJ1_add (@inJ1_base3 _ _ _ ra0 ra1 ra2 x ha0 ha1 ha2) (inJ1_add (@inJ1_mul01 _ rr01 _ rp01 x hr01 hp01) (inJ1_add (@inJ1_mul02 _ rr02 _ rp02 x hr02 hp02) (@inJ1_mul12 _ rr12 _ rp12 x hr12 hp12)))
lemma inJ1_b1group4 {r01 r02 r12 : J1} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D1} {d0 d1 d2 : D1}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ1 r01 rr01 x) (hr02 : InJ1 r02 rr02 x) (hr12 : InJ1 r12 rr12 x)
    (hL0 : InLeg1 L0 leg0 x.1) (hL1 : InLeg1 L1 leg1 x.2.1) (hL2 : InLeg1 L2 leg2 x.2.2)
    (hd0 : InD1 d0 (dr0.v x.1) (dr0.g x.1)) (hd1 : InD1 d1 (dr1.v x.2.1) (dr1.g x.2.1))
    (hd2 : InD1 d2 (dr2.v x.2.2) (dr2.g x.2.2)) :
    InJ1 (b1group4 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR4 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD1_linP1D hL0 q1_0_in q1_1_in q1_2_in q1_3_in q1_4_in
  have hq1_0 := inD1_linP1D hL1 q1_0_in q1_1_in q1_2_in q1_3_in q1_4_in
  have hq2_0 := inD1_linP1D hL2 q1_0_in q1_1_in q1_2_in q1_3_in q1_4_in
  have hq0_1 := inD1_linP1D hL0 q12_0_in q12_1_in q12_2_in q12_3_in q12_4_in
  have hq1_1 := inD1_linP1D hL1 q12_0_in q12_1_in q12_2_in q12_3_in q12_4_in
  have hq2_1 := inD1_linP1D hL2 q12_0_in q12_1_in q12_2_in q12_3_in q12_4_in
  let s0_0 := linPR leg0 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  let s1_0 := linPR leg1 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  let s2_0 := linPR leg2 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  let s0_1 := linPR leg0 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  let s1_1 := linPR leg1 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  let s2_1 := linPR leg2 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  let ra0 := (d1rAdd (d1rSc (((20242407 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((303728649 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rSc (((20242407 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((303728649 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rSc (((20242407 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((303728649 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rSc (((20242407 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((303728649 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s1_1)))
  let rp02 := (p2rAdd (p2rSc (((20242407 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((303728649 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s2_1)))
  let rp12 := (p2rAdd (p2rSc (((20242407 : ℚ) / 1000000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((303728649 : ℚ) / 1000000000) : ℝ) (mkP2R s1_1 s2_1)))
  have ha0 : InD1 _ (ra0.v x.1) (ra0.g x.1) := (inD1_add (inD1_sc tw5_1_in (inD1_js1D hd0 hq0_0 tc2_1_in)) (inD1_sc tw5_12_in (inD1_js1D hd0 hq0_1 tc2_12_in)))
  have ha1 : InD1 _ (ra1.v x.2.1) (ra1.g x.2.1) := (inD1_add (inD1_sc tw5_1_in (inD1_js1D hd1 hq1_0 tc2_1_in)) (inD1_sc tw5_12_in (inD1_js1D hd1 hq1_1 tc2_12_in)))
  have ha2 : InD1 _ (ra2.v x.2.2) (ra2.g x.2.2) := (inD1_add (inD1_sc tw5_1_in (inD1_js1D hd2 hq2_0 tc2_1_in)) (inD1_sc tw5_12_in (inD1_js1D hd2 hq2_1 tc2_12_in)))
  have hp01 : InP12 _ rp01 x.1 x.2.1 := (inP12_add (inP12_sc tw1_in (inP12_mkJS01 hq0_0 hq1_0)) (inP12_sc tw12_in (inP12_mkJS01 hq0_1 hq1_1)))
  have hp02 : InP12 _ rp02 x.1 x.2.2 := (inP12_add (inP12_sc tw1_in (inP12_mkJS01 hq0_0 hq2_0)) (inP12_sc tw12_in (inP12_mkJS01 hq0_1 hq2_1)))
  have hp12 : InP12 _ rp12 x.2.1 x.2.2 := (inP12_add (inP12_sc tw1_in (inP12_mkJS01 hq1_0 hq2_0)) (inP12_sc tw12_in (inP12_mkJS01 hq1_1 hq2_1)))
  dsimp only [b1group4, groupR4]
  exact inJ1_add (@inJ1_base3 _ _ _ ra0 ra1 ra2 x ha0 ha1 ha2) (inJ1_add (@inJ1_mul01 _ rr01 _ rp01 x hr01 hp01) (inJ1_add (@inJ1_mul02 _ rr02 _ rp02 x hr02 hp02) (@inJ1_mul12 _ rr12 _ rp12 x hr12 hp12)))
lemma inJ1_b1group5 {r01 r02 r12 : J1} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D1} {d0 d1 d2 : D1}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ1 r01 rr01 x) (hr02 : InJ1 r02 rr02 x) (hr12 : InJ1 r12 rr12 x)
    (hL0 : InLeg1 L0 leg0 x.1) (hL1 : InLeg1 L1 leg1 x.2.1) (hL2 : InLeg1 L2 leg2 x.2.2)
    (hd0 : InD1 d0 (dr0.v x.1) (dr0.g x.1)) (hd1 : InD1 d1 (dr1.v x.2.1) (dr1.g x.2.1))
    (hd2 : InD1 d2 (dr2.v x.2.2) (dr2.g x.2.2)) :
    InJ1 (b1group5 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR5 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD1_linP1D hL0 q2_0_in q2_1_in q2_2_in q2_3_in q2_4_in
  have hq1_0 := inD1_linP1D hL1 q2_0_in q2_1_in q2_2_in q2_3_in q2_4_in
  have hq2_0 := inD1_linP1D hL2 q2_0_in q2_1_in q2_2_in q2_3_in q2_4_in
  have hq0_1 := inD1_linP1D hL0 q8_0_in q8_1_in q8_2_in q8_3_in q8_4_in
  have hq1_1 := inD1_linP1D hL1 q8_0_in q8_1_in q8_2_in q8_3_in q8_4_in
  have hq2_1 := inD1_linP1D hL2 q8_0_in q8_1_in q8_2_in q8_3_in q8_4_in
  have hq0_2 := inD1_linP1D hL0 q13_0_in q13_1_in q13_2_in q13_3_in q13_4_in
  have hq1_2 := inD1_linP1D hL1 q13_0_in q13_1_in q13_2_in q13_3_in q13_4_in
  have hq2_2 := inD1_linP1D hL2 q13_0_in q13_1_in q13_2_in q13_3_in q13_4_in
  let s0_0 := linPR leg0 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  let s1_0 := linPR leg1 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  let s2_0 := linPR leg2 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  let s0_1 := linPR leg0 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  let s1_1 := linPR leg1 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  let s2_1 := linPR leg2 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  let s0_2 := linPR leg0 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  let s1_2 := linPR leg1 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  let s2_2 := linPR leg2 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  let ra0 := (d1rAdd (d1rAdd (d1rSc (((3252431 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((6409741 : ℚ) / 500000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ)))) (d1rSc (((49803731 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_2 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rAdd (d1rSc (((3252431 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((6409741 : ℚ) / 500000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ)))) (d1rSc (((49803731 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_2 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rAdd (d1rSc (((3252431 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((6409741 : ℚ) / 500000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ)))) (d1rSc (((49803731 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_2 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rAdd (p2rSc (((3252431 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((6409741 : ℚ) / 100000000) : ℝ) (mkP2R s0_1 s1_1))) (p2rSc (((49803731 : ℚ) / 1000000000) : ℝ) (mkP2R s0_2 s1_2)))
  let rp02 := (p2rAdd (p2rAdd (p2rSc (((3252431 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((6409741 : ℚ) / 100000000) : ℝ) (mkP2R s0_1 s2_1))) (p2rSc (((49803731 : ℚ) / 1000000000) : ℝ) (mkP2R s0_2 s2_2)))
  let rp12 := (p2rAdd (p2rAdd (p2rSc (((3252431 : ℚ) / 1000000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((6409741 : ℚ) / 100000000) : ℝ) (mkP2R s1_1 s2_1))) (p2rSc (((49803731 : ℚ) / 1000000000) : ℝ) (mkP2R s1_2 s2_2)))
  have ha0 : InD1 _ (ra0.v x.1) (ra0.g x.1) := (inD1_add (inD1_add (inD1_sc tw5_2_in (inD1_js1D hd0 hq0_0 tc2_2_in)) (inD1_sc tw5_8_in (inD1_js1D hd0 hq0_1 tc2_8_in))) (inD1_sc tw5_13_in (inD1_js1D hd0 hq0_2 tc2_13_in)))
  have ha1 : InD1 _ (ra1.v x.2.1) (ra1.g x.2.1) := (inD1_add (inD1_add (inD1_sc tw5_2_in (inD1_js1D hd1 hq1_0 tc2_2_in)) (inD1_sc tw5_8_in (inD1_js1D hd1 hq1_1 tc2_8_in))) (inD1_sc tw5_13_in (inD1_js1D hd1 hq1_2 tc2_13_in)))
  have ha2 : InD1 _ (ra2.v x.2.2) (ra2.g x.2.2) := (inD1_add (inD1_add (inD1_sc tw5_2_in (inD1_js1D hd2 hq2_0 tc2_2_in)) (inD1_sc tw5_8_in (inD1_js1D hd2 hq2_1 tc2_8_in))) (inD1_sc tw5_13_in (inD1_js1D hd2 hq2_2 tc2_13_in)))
  have hp01 : InP12 _ rp01 x.1 x.2.1 := (inP12_add (inP12_add (inP12_sc tw2_in (inP12_mkJS01 hq0_0 hq1_0)) (inP12_sc tw8_in (inP12_mkJS01 hq0_1 hq1_1))) (inP12_sc tw13_in (inP12_mkJS01 hq0_2 hq1_2)))
  have hp02 : InP12 _ rp02 x.1 x.2.2 := (inP12_add (inP12_add (inP12_sc tw2_in (inP12_mkJS01 hq0_0 hq2_0)) (inP12_sc tw8_in (inP12_mkJS01 hq0_1 hq2_1))) (inP12_sc tw13_in (inP12_mkJS01 hq0_2 hq2_2)))
  have hp12 : InP12 _ rp12 x.2.1 x.2.2 := (inP12_add (inP12_add (inP12_sc tw2_in (inP12_mkJS01 hq1_0 hq2_0)) (inP12_sc tw8_in (inP12_mkJS01 hq1_1 hq2_1))) (inP12_sc tw13_in (inP12_mkJS01 hq1_2 hq2_2)))
  dsimp only [b1group5, groupR5]
  exact inJ1_add (@inJ1_base3 _ _ _ ra0 ra1 ra2 x ha0 ha1 ha2) (inJ1_add (@inJ1_mul01 _ rr01 _ rp01 x hr01 hp01) (inJ1_add (@inJ1_mul02 _ rr02 _ rp02 x hr02 hp02) (@inJ1_mul12 _ rr12 _ rp12 x hr12 hp12)))
lemma inJ1_b1group6 {r01 r02 r12 : J1} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D1} {d0 d1 d2 : D1}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ1 r01 rr01 x) (hr02 : InJ1 r02 rr02 x) (hr12 : InJ1 r12 rr12 x)
    (hL0 : InLeg1 L0 leg0 x.1) (hL1 : InLeg1 L1 leg1 x.2.1) (hL2 : InLeg1 L2 leg2 x.2.2)
    (hd0 : InD1 d0 (dr0.v x.1) (dr0.g x.1)) (hd1 : InD1 d1 (dr1.v x.2.1) (dr1.g x.2.1))
    (hd2 : InD1 d2 (dr2.v x.2.2) (dr2.g x.2.2)) :
    InJ1 (b1group6 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR6 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD1_linP1D hL0 q0_0_in q0_1_in q0_2_in q0_3_in q0_4_in
  have hq1_0 := inD1_linP1D hL1 q0_0_in q0_1_in q0_2_in q0_3_in q0_4_in
  have hq2_0 := inD1_linP1D hL2 q0_0_in q0_1_in q0_2_in q0_3_in q0_4_in
  have hq0_1 := inD1_linP1D hL0 q14_0_in q14_1_in q14_2_in q14_3_in q14_4_in
  have hq1_1 := inD1_linP1D hL1 q14_0_in q14_1_in q14_2_in q14_3_in q14_4_in
  have hq2_1 := inD1_linP1D hL2 q14_0_in q14_1_in q14_2_in q14_3_in q14_4_in
  let s0_0 := linPR leg0 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  let s1_0 := linPR leg1 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  let s2_0 := linPR leg2 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  let s0_1 := linPR leg0 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  let s1_1 := linPR leg1 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  let s2_1 := linPR leg2 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  let ra0 := (d1rAdd (d1rSc (((39792903 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((23801647 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rSc (((39792903 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((23801647 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rSc (((39792903 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((23801647 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rSc (((39792903 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((23801647 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s1_1)))
  let rp02 := (p2rAdd (p2rSc (((39792903 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((23801647 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s2_1)))
  let rp12 := (p2rAdd (p2rSc (((39792903 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((23801647 : ℚ) / 1000000000) : ℝ) (mkP2R s1_1 s2_1)))
  have ha0 : InD1 _ (ra0.v x.1) (ra0.g x.1) := (inD1_add (inD1_sc tw5_0_in (inD1_js1D hd0 hq0_0 tc2_0_in)) (inD1_sc tw5_14_in (inD1_js1D hd0 hq0_1 tc2_14_in)))
  have ha1 : InD1 _ (ra1.v x.2.1) (ra1.g x.2.1) := (inD1_add (inD1_sc tw5_0_in (inD1_js1D hd1 hq1_0 tc2_0_in)) (inD1_sc tw5_14_in (inD1_js1D hd1 hq1_1 tc2_14_in)))
  have ha2 : InD1 _ (ra2.v x.2.2) (ra2.g x.2.2) := (inD1_add (inD1_sc tw5_0_in (inD1_js1D hd2 hq2_0 tc2_0_in)) (inD1_sc tw5_14_in (inD1_js1D hd2 hq2_1 tc2_14_in)))
  have hp01 : InP12 _ rp01 x.1 x.2.1 := (inP12_add (inP12_sc tw0_in (inP12_mkJS01 hq0_0 hq1_0)) (inP12_sc tw14_in (inP12_mkJS01 hq0_1 hq1_1)))
  have hp02 : InP12 _ rp02 x.1 x.2.2 := (inP12_add (inP12_sc tw0_in (inP12_mkJS01 hq0_0 hq2_0)) (inP12_sc tw14_in (inP12_mkJS01 hq0_1 hq2_1)))
  have hp12 : InP12 _ rp12 x.2.1 x.2.2 := (inP12_add (inP12_sc tw0_in (inP12_mkJS01 hq1_0 hq2_0)) (inP12_sc tw14_in (inP12_mkJS01 hq1_1 hq2_1)))
  dsimp only [b1group6, groupR6]
  exact inJ1_add (@inJ1_base3 _ _ _ ra0 ra1 ra2 x ha0 ha1 ha2) (inJ1_add (@inJ1_mul01 _ rr01 _ rp01 x hr01 hp01) (inJ1_add (@inJ1_mul02 _ rr02 _ rp02 x hr02 hp02) (@inJ1_mul12 _ rr12 _ rp12 x hr12 hp12)))
lemma inHMat_b2group0 {L0 L1 L2 : Leg5 D2} {d0 d1 d2 : D2}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hL0 : InLeg2 L0 leg0 x.1) (hL1 : InLeg2 L1 leg1 x.2.1) (hL2 : InLeg2 L2 leg2 x.2.2)
    (hd0 : InD2 d0 (dr0.v x.1) (dr0.g x.1) (dr0.h x.1))
    (hd1 : InD2 d1 (dr1.v x.2.1) (dr1.g x.2.1) (dr1.h x.2.1))
    (hd2 : InD2 d2 (dr2.v x.2.2) (dr2.g x.2.2) (dr2.h x.2.2)) :
    InHMat (b2group0 L0 L1 L2 d0 d1 d2) (groupR0 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD2_linP2D hL0 q3_0_in q3_1_in q3_2_in q3_3_in q3_4_in
  have hq1_0 := inD2_linP2D hL1 q3_0_in q3_1_in q3_2_in q3_3_in q3_4_in
  have hq2_0 := inD2_linP2D hL2 q3_0_in q3_1_in q3_2_in q3_3_in q3_4_in
  let s0_0 := linPR leg0 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  let s1_0 := linPR leg1 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  let s2_0 := linPR leg2 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  let ra0 := (d1rSc (((83391 : ℚ) / 1000000000) : ℝ) (jsRD dr0 s0_0 (((3797737 : ℚ) / 62500000) : ℝ)))
  let ra1 := (d1rSc (((83391 : ℚ) / 1000000000) : ℝ) (jsRD dr1 s1_0 (((3797737 : ℚ) / 62500000) : ℝ)))
  let ra2 := (d1rSc (((83391 : ℚ) / 1000000000) : ℝ) (jsRD dr2 s2_0 (((3797737 : ℚ) / 62500000) : ℝ)))
  let rp01 := (p2rSc (((83391 : ℚ) / 200000000) : ℝ) (mkP2R s0_0 s1_0))
  let rp02 := (p2rSc (((83391 : ℚ) / 200000000) : ℝ) (mkP2R s0_0 s2_0))
  let rp12 := (p2rSc (((83391 : ℚ) / 200000000) : ℝ) (mkP2R s1_0 s2_0))
  have hp01 : InP2 _ rp01 x.1 x.2.1 := (inP2_sc tw3_in (inP2_mkP01 hq0_0 hq1_0))
  have hp02 : InP2 _ rp02 x.1 x.2.2 := (inP2_sc tw3_in (inP2_mkP01 hq0_0 hq2_0))
  have hp12 : InP2 _ rp12 x.2.1 x.2.2 := (inP2_sc tw3_in (inP2_mkP01 hq1_0 hq2_0))
  dsimp only [b2group0, groupR0]
  exact @inHMat_diagAdd0 (((1202732241928604079 : ℚ) / 31250000000000000000000000) : ℝ) ra0 ra1 ra2 rp01 rp02 rp12 _ _ _ _ _ _ x ((inD2_pDiag tw5_3_in hq0_0 hd0 tc2_3_in)) ((inD2_pDiag tw5_3_in hq1_0 hd1 tc2_3_in)) ((inD2_pDiag tw5_3_in hq2_0 hd2 tc2_3_in)) hp01 hp02 hp12
lemma inHMat_b2group1 {r01 r02 r12 : J2} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D2} {d0 d1 d2 : D2}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ2 r01 rr01 x) (hr02 : InJ2 r02 rr02 x) (hr12 : InJ2 r12 rr12 x)
    (hL0 : InLeg2 L0 leg0 x.1) (hL1 : InLeg2 L1 leg1 x.2.1) (hL2 : InLeg2 L2 leg2 x.2.2)
    (hd0 : InD2 d0 (dr0.v x.1) (dr0.g x.1) (dr0.h x.1))
    (hd1 : InD2 d1 (dr1.v x.2.1) (dr1.g x.2.1) (dr1.h x.2.1))
    (hd2 : InD2 d2 (dr2.v x.2.2) (dr2.g x.2.2) (dr2.h x.2.2)) :
    InHMat (b2group1 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR1 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD2_linP2D hL0 q4_0_in q4_1_in q4_2_in q4_3_in q4_4_in
  have hq1_0 := inD2_linP2D hL1 q4_0_in q4_1_in q4_2_in q4_3_in q4_4_in
  have hq2_0 := inD2_linP2D hL2 q4_0_in q4_1_in q4_2_in q4_3_in q4_4_in
  have hq0_1 := inD2_linP2D hL0 q5_0_in q5_1_in q5_2_in q5_3_in q5_4_in
  have hq1_1 := inD2_linP2D hL1 q5_0_in q5_1_in q5_2_in q5_3_in q5_4_in
  have hq2_1 := inD2_linP2D hL2 q5_0_in q5_1_in q5_2_in q5_3_in q5_4_in
  have hq0_2 := inD2_linP2D hL0 q9_0_in q9_1_in q9_2_in q9_3_in q9_4_in
  have hq1_2 := inD2_linP2D hL1 q9_0_in q9_1_in q9_2_in q9_3_in q9_4_in
  have hq2_2 := inD2_linP2D hL2 q9_0_in q9_1_in q9_2_in q9_3_in q9_4_in
  let s0_0 := linPR leg0 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  let s1_0 := linPR leg1 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  let s2_0 := linPR leg2 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  let s0_1 := linPR leg0 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  let s1_1 := linPR leg1 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  let s2_1 := linPR leg2 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  let s0_2 := linPR leg0 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  let s1_2 := linPR leg1 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  let s2_2 := linPR leg2 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  let ra0 := (d1rAdd (d1rAdd (d1rSc (((54844083 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((147609 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ)))) (d1rSc (((12903219 : ℚ) / 1000000000) : ℝ) (jsRD dr0 s0_2 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rAdd (d1rSc (((54844083 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((147609 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ)))) (d1rSc (((12903219 : ℚ) / 1000000000) : ℝ) (jsRD dr1 s1_2 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rAdd (d1rSc (((54844083 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((147609 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ)))) (d1rSc (((12903219 : ℚ) / 1000000000) : ℝ) (jsRD dr2 s2_2 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rAdd (p2rSc (((54844083 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((147609 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s1_1))) (p2rSc (((12903219 : ℚ) / 200000000) : ℝ) (mkP2R s0_2 s1_2)))
  let rp02 := (p2rAdd (p2rAdd (p2rSc (((54844083 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((147609 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s2_1))) (p2rSc (((12903219 : ℚ) / 200000000) : ℝ) (mkP2R s0_2 s2_2)))
  let rp12 := (p2rAdd (p2rAdd (p2rSc (((54844083 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((147609 : ℚ) / 500000000) : ℝ) (mkP2R s1_1 s2_1))) (p2rSc (((12903219 : ℚ) / 200000000) : ℝ) (mkP2R s1_2 s2_2)))
  have hp01 : InP2 _ rp01 x.1 x.2.1 := (inP2_add (inP2_add (inP2_sc tw4_in (inP2_mkP01 hq0_0 hq1_0)) (inP2_sc tw5_in (inP2_mkP01 hq0_1 hq1_1))) (inP2_sc tw9_in (inP2_mkP01 hq0_2 hq1_2)))
  have hp02 : InP2 _ rp02 x.1 x.2.2 := (inP2_add (inP2_add (inP2_sc tw4_in (inP2_mkP01 hq0_0 hq2_0)) (inP2_sc tw5_in (inP2_mkP01 hq0_1 hq2_1))) (inP2_sc tw9_in (inP2_mkP01 hq0_2 hq2_2)))
  have hp12 : InP2 _ rp12 x.2.1 x.2.2 := (inP2_add (inP2_add (inP2_sc tw4_in (inP2_mkP01 hq1_0 hq2_0)) (inP2_sc tw5_in (inP2_mkP01 hq1_1 hq2_1))) (inP2_sc tw9_in (inP2_mkP01 hq1_2 hq2_2)))
  dsimp only [b2group1, groupR1]
  have hm := inHMat_add (@inHMat_mulR01 _ rr01 _ rp01 x hr01 hp01) (inHMat_add (@inHMat_mulR02 _ rr02 _ rp02 x hr02 hp02) (@inHMat_mulR12 _ rr12 _ rp12 x hr12 hp12))
  exact @inHMat_diagAdd _ _ ra0 ra1 ra2 _ _ _ x hm ((inBall_add (inBall_add (inD2_pDiag tw5_4_in hq0_0 hd0 tc2_4_in) (inD2_pDiag tw5_5_in hq0_1 hd0 tc2_5_in)) (inD2_pDiag tw5_9_in hq0_2 hd0 tc2_9_in))) ((inBall_add (inBall_add (inD2_pDiag tw5_4_in hq1_0 hd1 tc2_4_in) (inD2_pDiag tw5_5_in hq1_1 hd1 tc2_5_in)) (inD2_pDiag tw5_9_in hq1_2 hd1 tc2_9_in))) ((inBall_add (inBall_add (inD2_pDiag tw5_4_in hq2_0 hd2 tc2_4_in) (inD2_pDiag tw5_5_in hq2_1 hd2 tc2_5_in)) (inD2_pDiag tw5_9_in hq2_2 hd2 tc2_9_in)))
lemma inHMat_b2group2 {r01 r02 r12 : J2} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D2} {d0 d1 d2 : D2}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ2 r01 rr01 x) (hr02 : InJ2 r02 rr02 x) (hr12 : InJ2 r12 rr12 x)
    (hL0 : InLeg2 L0 leg0 x.1) (hL1 : InLeg2 L1 leg1 x.2.1) (hL2 : InLeg2 L2 leg2 x.2.2)
    (hd0 : InD2 d0 (dr0.v x.1) (dr0.g x.1) (dr0.h x.1))
    (hd1 : InD2 d1 (dr1.v x.2.1) (dr1.g x.2.1) (dr1.h x.2.1))
    (hd2 : InD2 d2 (dr2.v x.2.2) (dr2.g x.2.2) (dr2.h x.2.2)) :
    InHMat (b2group2 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR2 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD2_linP2D hL0 q6_0_in q6_1_in q6_2_in q6_3_in q6_4_in
  have hq1_0 := inD2_linP2D hL1 q6_0_in q6_1_in q6_2_in q6_3_in q6_4_in
  have hq2_0 := inD2_linP2D hL2 q6_0_in q6_1_in q6_2_in q6_3_in q6_4_in
  have hq0_1 := inD2_linP2D hL0 q10_0_in q10_1_in q10_2_in q10_3_in q10_4_in
  have hq1_1 := inD2_linP2D hL1 q10_0_in q10_1_in q10_2_in q10_3_in q10_4_in
  have hq2_1 := inD2_linP2D hL2 q10_0_in q10_1_in q10_2_in q10_3_in q10_4_in
  let s0_0 := linPR leg0 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  let s1_0 := linPR leg1 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  let s2_0 := linPR leg2 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  let s0_1 := linPR leg0 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  let s1_1 := linPR leg1 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  let s2_1 := linPR leg2 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  let ra0 := (d1rAdd (d1rSc (((37298363 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((64676041 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rSc (((37298363 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((64676041 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rSc (((37298363 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((64676041 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rSc (((37298363 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((64676041 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s1_1)))
  let rp02 := (p2rAdd (p2rSc (((37298363 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((64676041 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s2_1)))
  let rp12 := (p2rAdd (p2rSc (((37298363 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((64676041 : ℚ) / 1000000000) : ℝ) (mkP2R s1_1 s2_1)))
  have hp01 : InP2 _ rp01 x.1 x.2.1 := (inP2_add (inP2_sc tw6_in (inP2_mkP01 hq0_0 hq1_0)) (inP2_sc tw10_in (inP2_mkP01 hq0_1 hq1_1)))
  have hp02 : InP2 _ rp02 x.1 x.2.2 := (inP2_add (inP2_sc tw6_in (inP2_mkP01 hq0_0 hq2_0)) (inP2_sc tw10_in (inP2_mkP01 hq0_1 hq2_1)))
  have hp12 : InP2 _ rp12 x.2.1 x.2.2 := (inP2_add (inP2_sc tw6_in (inP2_mkP01 hq1_0 hq2_0)) (inP2_sc tw10_in (inP2_mkP01 hq1_1 hq2_1)))
  dsimp only [b2group2, groupR2]
  have hm := inHMat_add (@inHMat_mulR01 _ rr01 _ rp01 x hr01 hp01) (inHMat_add (@inHMat_mulR02 _ rr02 _ rp02 x hr02 hp02) (@inHMat_mulR12 _ rr12 _ rp12 x hr12 hp12))
  exact @inHMat_diagAdd _ _ ra0 ra1 ra2 _ _ _ x hm ((inBall_add (inD2_pDiag tw5_6_in hq0_0 hd0 tc2_6_in) (inD2_pDiag tw5_10_in hq0_1 hd0 tc2_10_in))) ((inBall_add (inD2_pDiag tw5_6_in hq1_0 hd1 tc2_6_in) (inD2_pDiag tw5_10_in hq1_1 hd1 tc2_10_in))) ((inBall_add (inD2_pDiag tw5_6_in hq2_0 hd2 tc2_6_in) (inD2_pDiag tw5_10_in hq2_1 hd2 tc2_10_in)))
lemma inHMat_b2group3 {r01 r02 r12 : J2} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D2} {d0 d1 d2 : D2}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ2 r01 rr01 x) (hr02 : InJ2 r02 rr02 x) (hr12 : InJ2 r12 rr12 x)
    (hL0 : InLeg2 L0 leg0 x.1) (hL1 : InLeg2 L1 leg1 x.2.1) (hL2 : InLeg2 L2 leg2 x.2.2)
    (hd0 : InD2 d0 (dr0.v x.1) (dr0.g x.1) (dr0.h x.1))
    (hd1 : InD2 d1 (dr1.v x.2.1) (dr1.g x.2.1) (dr1.h x.2.1))
    (hd2 : InD2 d2 (dr2.v x.2.2) (dr2.g x.2.2) (dr2.h x.2.2)) :
    InHMat (b2group3 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR3 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD2_linP2D hL0 q7_0_in q7_1_in q7_2_in q7_3_in q7_4_in
  have hq1_0 := inD2_linP2D hL1 q7_0_in q7_1_in q7_2_in q7_3_in q7_4_in
  have hq2_0 := inD2_linP2D hL2 q7_0_in q7_1_in q7_2_in q7_3_in q7_4_in
  have hq0_1 := inD2_linP2D hL0 q11_0_in q11_1_in q11_2_in q11_3_in q11_4_in
  have hq1_1 := inD2_linP2D hL1 q11_0_in q11_1_in q11_2_in q11_3_in q11_4_in
  have hq2_1 := inD2_linP2D hL2 q11_0_in q11_1_in q11_2_in q11_3_in q11_4_in
  let s0_0 := linPR leg0 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  let s1_0 := linPR leg1 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  let s2_0 := linPR leg2 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  let s0_1 := linPR leg0 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  let s1_1 := linPR leg1 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  let s2_1 := linPR leg2 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  let ra0 := (d1rAdd (d1rSc (((68328371 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((2320989 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rSc (((68328371 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((2320989 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rSc (((68328371 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((2320989 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rSc (((68328371 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((2320989 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s1_1)))
  let rp02 := (p2rAdd (p2rSc (((68328371 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((2320989 : ℚ) / 500000000) : ℝ) (mkP2R s0_1 s2_1)))
  let rp12 := (p2rAdd (p2rSc (((68328371 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((2320989 : ℚ) / 500000000) : ℝ) (mkP2R s1_1 s2_1)))
  have hp01 : InP2 _ rp01 x.1 x.2.1 := (inP2_add (inP2_sc tw7_in (inP2_mkP01 hq0_0 hq1_0)) (inP2_sc tw11_in (inP2_mkP01 hq0_1 hq1_1)))
  have hp02 : InP2 _ rp02 x.1 x.2.2 := (inP2_add (inP2_sc tw7_in (inP2_mkP01 hq0_0 hq2_0)) (inP2_sc tw11_in (inP2_mkP01 hq0_1 hq2_1)))
  have hp12 : InP2 _ rp12 x.2.1 x.2.2 := (inP2_add (inP2_sc tw7_in (inP2_mkP01 hq1_0 hq2_0)) (inP2_sc tw11_in (inP2_mkP01 hq1_1 hq2_1)))
  dsimp only [b2group3, groupR3]
  have hm := inHMat_add (@inHMat_mulR01 _ rr01 _ rp01 x hr01 hp01) (inHMat_add (@inHMat_mulR02 _ rr02 _ rp02 x hr02 hp02) (@inHMat_mulR12 _ rr12 _ rp12 x hr12 hp12))
  exact @inHMat_diagAdd _ _ ra0 ra1 ra2 _ _ _ x hm ((inBall_add (inD2_pDiag tw5_7_in hq0_0 hd0 tc2_7_in) (inD2_pDiag tw5_11_in hq0_1 hd0 tc2_11_in))) ((inBall_add (inD2_pDiag tw5_7_in hq1_0 hd1 tc2_7_in) (inD2_pDiag tw5_11_in hq1_1 hd1 tc2_11_in))) ((inBall_add (inD2_pDiag tw5_7_in hq2_0 hd2 tc2_7_in) (inD2_pDiag tw5_11_in hq2_1 hd2 tc2_11_in)))
lemma inHMat_b2group4 {r01 r02 r12 : J2} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D2} {d0 d1 d2 : D2}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ2 r01 rr01 x) (hr02 : InJ2 r02 rr02 x) (hr12 : InJ2 r12 rr12 x)
    (hL0 : InLeg2 L0 leg0 x.1) (hL1 : InLeg2 L1 leg1 x.2.1) (hL2 : InLeg2 L2 leg2 x.2.2)
    (hd0 : InD2 d0 (dr0.v x.1) (dr0.g x.1) (dr0.h x.1))
    (hd1 : InD2 d1 (dr1.v x.2.1) (dr1.g x.2.1) (dr1.h x.2.1))
    (hd2 : InD2 d2 (dr2.v x.2.2) (dr2.g x.2.2) (dr2.h x.2.2)) :
    InHMat (b2group4 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR4 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD2_linP2D hL0 q1_0_in q1_1_in q1_2_in q1_3_in q1_4_in
  have hq1_0 := inD2_linP2D hL1 q1_0_in q1_1_in q1_2_in q1_3_in q1_4_in
  have hq2_0 := inD2_linP2D hL2 q1_0_in q1_1_in q1_2_in q1_3_in q1_4_in
  have hq0_1 := inD2_linP2D hL0 q12_0_in q12_1_in q12_2_in q12_3_in q12_4_in
  have hq1_1 := inD2_linP2D hL1 q12_0_in q12_1_in q12_2_in q12_3_in q12_4_in
  have hq2_1 := inD2_linP2D hL2 q12_0_in q12_1_in q12_2_in q12_3_in q12_4_in
  let s0_0 := linPR leg0 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  let s1_0 := linPR leg1 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  let s2_0 := linPR leg2 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  let s0_1 := linPR leg0 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  let s1_1 := linPR leg1 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  let s2_1 := linPR leg2 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  let ra0 := (d1rAdd (d1rSc (((20242407 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((303728649 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rSc (((20242407 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((303728649 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rSc (((20242407 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((303728649 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rSc (((20242407 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((303728649 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s1_1)))
  let rp02 := (p2rAdd (p2rSc (((20242407 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((303728649 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s2_1)))
  let rp12 := (p2rAdd (p2rSc (((20242407 : ℚ) / 1000000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((303728649 : ℚ) / 1000000000) : ℝ) (mkP2R s1_1 s2_1)))
  have hp01 : InP2 _ rp01 x.1 x.2.1 := (inP2_add (inP2_sc tw1_in (inP2_mkP01 hq0_0 hq1_0)) (inP2_sc tw12_in (inP2_mkP01 hq0_1 hq1_1)))
  have hp02 : InP2 _ rp02 x.1 x.2.2 := (inP2_add (inP2_sc tw1_in (inP2_mkP01 hq0_0 hq2_0)) (inP2_sc tw12_in (inP2_mkP01 hq0_1 hq2_1)))
  have hp12 : InP2 _ rp12 x.2.1 x.2.2 := (inP2_add (inP2_sc tw1_in (inP2_mkP01 hq1_0 hq2_0)) (inP2_sc tw12_in (inP2_mkP01 hq1_1 hq2_1)))
  dsimp only [b2group4, groupR4]
  have hm := inHMat_add (@inHMat_mulR01 _ rr01 _ rp01 x hr01 hp01) (inHMat_add (@inHMat_mulR02 _ rr02 _ rp02 x hr02 hp02) (@inHMat_mulR12 _ rr12 _ rp12 x hr12 hp12))
  exact @inHMat_diagAdd _ _ ra0 ra1 ra2 _ _ _ x hm ((inBall_add (inD2_pDiag tw5_1_in hq0_0 hd0 tc2_1_in) (inD2_pDiag tw5_12_in hq0_1 hd0 tc2_12_in))) ((inBall_add (inD2_pDiag tw5_1_in hq1_0 hd1 tc2_1_in) (inD2_pDiag tw5_12_in hq1_1 hd1 tc2_12_in))) ((inBall_add (inD2_pDiag tw5_1_in hq2_0 hd2 tc2_1_in) (inD2_pDiag tw5_12_in hq2_1 hd2 tc2_12_in)))
lemma inHMat_b2group5 {r01 r02 r12 : J2} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D2} {d0 d1 d2 : D2}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ2 r01 rr01 x) (hr02 : InJ2 r02 rr02 x) (hr12 : InJ2 r12 rr12 x)
    (hL0 : InLeg2 L0 leg0 x.1) (hL1 : InLeg2 L1 leg1 x.2.1) (hL2 : InLeg2 L2 leg2 x.2.2)
    (hd0 : InD2 d0 (dr0.v x.1) (dr0.g x.1) (dr0.h x.1))
    (hd1 : InD2 d1 (dr1.v x.2.1) (dr1.g x.2.1) (dr1.h x.2.1))
    (hd2 : InD2 d2 (dr2.v x.2.2) (dr2.g x.2.2) (dr2.h x.2.2)) :
    InHMat (b2group5 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR5 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD2_linP2D hL0 q2_0_in q2_1_in q2_2_in q2_3_in q2_4_in
  have hq1_0 := inD2_linP2D hL1 q2_0_in q2_1_in q2_2_in q2_3_in q2_4_in
  have hq2_0 := inD2_linP2D hL2 q2_0_in q2_1_in q2_2_in q2_3_in q2_4_in
  have hq0_1 := inD2_linP2D hL0 q8_0_in q8_1_in q8_2_in q8_3_in q8_4_in
  have hq1_1 := inD2_linP2D hL1 q8_0_in q8_1_in q8_2_in q8_3_in q8_4_in
  have hq2_1 := inD2_linP2D hL2 q8_0_in q8_1_in q8_2_in q8_3_in q8_4_in
  have hq0_2 := inD2_linP2D hL0 q13_0_in q13_1_in q13_2_in q13_3_in q13_4_in
  have hq1_2 := inD2_linP2D hL1 q13_0_in q13_1_in q13_2_in q13_3_in q13_4_in
  have hq2_2 := inD2_linP2D hL2 q13_0_in q13_1_in q13_2_in q13_3_in q13_4_in
  let s0_0 := linPR leg0 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  let s1_0 := linPR leg1 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  let s2_0 := linPR leg2 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  let s0_1 := linPR leg0 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  let s1_1 := linPR leg1 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  let s2_1 := linPR leg2 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  let s0_2 := linPR leg0 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  let s1_2 := linPR leg1 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  let s2_2 := linPR leg2 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  let ra0 := (d1rAdd (d1rAdd (d1rSc (((3252431 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((6409741 : ℚ) / 500000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ)))) (d1rSc (((49803731 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_2 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rAdd (d1rSc (((3252431 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((6409741 : ℚ) / 500000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ)))) (d1rSc (((49803731 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_2 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rAdd (d1rSc (((3252431 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((6409741 : ℚ) / 500000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ)))) (d1rSc (((49803731 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_2 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rAdd (p2rSc (((3252431 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((6409741 : ℚ) / 100000000) : ℝ) (mkP2R s0_1 s1_1))) (p2rSc (((49803731 : ℚ) / 1000000000) : ℝ) (mkP2R s0_2 s1_2)))
  let rp02 := (p2rAdd (p2rAdd (p2rSc (((3252431 : ℚ) / 1000000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((6409741 : ℚ) / 100000000) : ℝ) (mkP2R s0_1 s2_1))) (p2rSc (((49803731 : ℚ) / 1000000000) : ℝ) (mkP2R s0_2 s2_2)))
  let rp12 := (p2rAdd (p2rAdd (p2rSc (((3252431 : ℚ) / 1000000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((6409741 : ℚ) / 100000000) : ℝ) (mkP2R s1_1 s2_1))) (p2rSc (((49803731 : ℚ) / 1000000000) : ℝ) (mkP2R s1_2 s2_2)))
  have hp01 : InP2 _ rp01 x.1 x.2.1 := (inP2_add (inP2_add (inP2_sc tw2_in (inP2_mkP01 hq0_0 hq1_0)) (inP2_sc tw8_in (inP2_mkP01 hq0_1 hq1_1))) (inP2_sc tw13_in (inP2_mkP01 hq0_2 hq1_2)))
  have hp02 : InP2 _ rp02 x.1 x.2.2 := (inP2_add (inP2_add (inP2_sc tw2_in (inP2_mkP01 hq0_0 hq2_0)) (inP2_sc tw8_in (inP2_mkP01 hq0_1 hq2_1))) (inP2_sc tw13_in (inP2_mkP01 hq0_2 hq2_2)))
  have hp12 : InP2 _ rp12 x.2.1 x.2.2 := (inP2_add (inP2_add (inP2_sc tw2_in (inP2_mkP01 hq1_0 hq2_0)) (inP2_sc tw8_in (inP2_mkP01 hq1_1 hq2_1))) (inP2_sc tw13_in (inP2_mkP01 hq1_2 hq2_2)))
  dsimp only [b2group5, groupR5]
  have hm := inHMat_add (@inHMat_mulR01 _ rr01 _ rp01 x hr01 hp01) (inHMat_add (@inHMat_mulR02 _ rr02 _ rp02 x hr02 hp02) (@inHMat_mulR12 _ rr12 _ rp12 x hr12 hp12))
  exact @inHMat_diagAdd _ _ ra0 ra1 ra2 _ _ _ x hm ((inBall_add (inBall_add (inD2_pDiag tw5_2_in hq0_0 hd0 tc2_2_in) (inD2_pDiag tw5_8_in hq0_1 hd0 tc2_8_in)) (inD2_pDiag tw5_13_in hq0_2 hd0 tc2_13_in))) ((inBall_add (inBall_add (inD2_pDiag tw5_2_in hq1_0 hd1 tc2_2_in) (inD2_pDiag tw5_8_in hq1_1 hd1 tc2_8_in)) (inD2_pDiag tw5_13_in hq1_2 hd1 tc2_13_in))) ((inBall_add (inBall_add (inD2_pDiag tw5_2_in hq2_0 hd2 tc2_2_in) (inD2_pDiag tw5_8_in hq2_1 hd2 tc2_8_in)) (inD2_pDiag tw5_13_in hq2_2 hd2 tc2_13_in)))
lemma inHMat_b2group6 {r01 r02 r12 : J2} {rr01 rr02 rr12 : J2R}
    {L0 L1 L2 : Leg5 D2} {d0 d1 d2 : D2}
    {leg0 leg1 leg2 : Leg5 D1R} {dr0 dr1 dr2 : D1R} {x : ℝ × ℝ × ℝ}
    (hr01 : InJ2 r01 rr01 x) (hr02 : InJ2 r02 rr02 x) (hr12 : InJ2 r12 rr12 x)
    (hL0 : InLeg2 L0 leg0 x.1) (hL1 : InLeg2 L1 leg1 x.2.1) (hL2 : InLeg2 L2 leg2 x.2.2)
    (hd0 : InD2 d0 (dr0.v x.1) (dr0.g x.1) (dr0.h x.1))
    (hd1 : InD2 d1 (dr1.v x.2.1) (dr1.g x.2.1) (dr1.h x.2.1))
    (hd2 : InD2 d2 (dr2.v x.2.2) (dr2.g x.2.2) (dr2.h x.2.2)) :
    InHMat (b2group6 r01 r02 r12 L0 L1 L2 d0 d1 d2) (groupR6 rr01 rr02 rr12 leg0 leg1 leg2 dr0 dr1 dr2) x := by
  have hq0_0 := inD2_linP2D hL0 q0_0_in q0_1_in q0_2_in q0_3_in q0_4_in
  have hq1_0 := inD2_linP2D hL1 q0_0_in q0_1_in q0_2_in q0_3_in q0_4_in
  have hq2_0 := inD2_linP2D hL2 q0_0_in q0_1_in q0_2_in q0_3_in q0_4_in
  have hq0_1 := inD2_linP2D hL0 q14_0_in q14_1_in q14_2_in q14_3_in q14_4_in
  have hq1_1 := inD2_linP2D hL1 q14_0_in q14_1_in q14_2_in q14_3_in q14_4_in
  have hq2_1 := inD2_linP2D hL2 q14_0_in q14_1_in q14_2_in q14_3_in q14_4_in
  let s0_0 := linPR leg0 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  let s1_0 := linPR leg1 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  let s2_0 := linPR leg2 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  let s0_1 := linPR leg0 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  let s1_1 := linPR leg1 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  let s2_1 := linPR leg2 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  let ra0 := (d1rAdd (d1rSc (((39792903 : ℚ) / 2500000000) : ℝ) (jsRD dr0 s0_0 ((0 : ℚ) : ℝ))) (d1rSc (((23801647 : ℚ) / 5000000000) : ℝ) (jsRD dr0 s0_1 ((0 : ℚ) : ℝ))))
  let ra1 := (d1rAdd (d1rSc (((39792903 : ℚ) / 2500000000) : ℝ) (jsRD dr1 s1_0 ((0 : ℚ) : ℝ))) (d1rSc (((23801647 : ℚ) / 5000000000) : ℝ) (jsRD dr1 s1_1 ((0 : ℚ) : ℝ))))
  let ra2 := (d1rAdd (d1rSc (((39792903 : ℚ) / 2500000000) : ℝ) (jsRD dr2 s2_0 ((0 : ℚ) : ℝ))) (d1rSc (((23801647 : ℚ) / 5000000000) : ℝ) (jsRD dr2 s2_1 ((0 : ℚ) : ℝ))))
  let rp01 := (p2rAdd (p2rSc (((39792903 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s1_0)) (p2rSc (((23801647 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s1_1)))
  let rp02 := (p2rAdd (p2rSc (((39792903 : ℚ) / 500000000) : ℝ) (mkP2R s0_0 s2_0)) (p2rSc (((23801647 : ℚ) / 1000000000) : ℝ) (mkP2R s0_1 s2_1)))
  let rp12 := (p2rAdd (p2rSc (((39792903 : ℚ) / 500000000) : ℝ) (mkP2R s1_0 s2_0)) (p2rSc (((23801647 : ℚ) / 1000000000) : ℝ) (mkP2R s1_1 s2_1)))
  have hp01 : InP2 _ rp01 x.1 x.2.1 := (inP2_add (inP2_sc tw0_in (inP2_mkP01 hq0_0 hq1_0)) (inP2_sc tw14_in (inP2_mkP01 hq0_1 hq1_1)))
  have hp02 : InP2 _ rp02 x.1 x.2.2 := (inP2_add (inP2_sc tw0_in (inP2_mkP01 hq0_0 hq2_0)) (inP2_sc tw14_in (inP2_mkP01 hq0_1 hq2_1)))
  have hp12 : InP2 _ rp12 x.2.1 x.2.2 := (inP2_add (inP2_sc tw0_in (inP2_mkP01 hq1_0 hq2_0)) (inP2_sc tw14_in (inP2_mkP01 hq1_1 hq2_1)))
  dsimp only [b2group6, groupR6]
  have hm := inHMat_add (@inHMat_mulR01 _ rr01 _ rp01 x hr01 hp01) (inHMat_add (@inHMat_mulR02 _ rr02 _ rp02 x hr02 hp02) (@inHMat_mulR12 _ rr12 _ rp12 x hr12 hp12))
  exact @inHMat_diagAdd _ _ ra0 ra1 ra2 _ _ _ x hm ((inBall_add (inD2_pDiag tw5_0_in hq0_0 hd0 tc2_0_in) (inD2_pDiag tw5_14_in hq0_1 hd0 tc2_14_in))) ((inBall_add (inD2_pDiag tw5_0_in hq1_0 hd1 tc2_0_in) (inD2_pDiag tw5_14_in hq1_1 hd1 tc2_14_in))) ((inBall_add (inD2_pDiag tw5_0_in hq2_0 hd2 tc2_0_in) (inD2_pDiag tw5_14_in hq2_1 hd2 tc2_14_in)))
lemma hasJ2_groupR0 {leg0 leg1 leg2 : Leg5 D1R} {d0 d1 d2 : D1R} {c δ : ℝ × ℝ × ℝ}
    (hL0 : HasLeg1D leg0) (hL1 : HasLeg1D leg1) (hL2 : HasLeg1D leg2)
    (hd0 : Has1D d0) (hd1 : Has1D d1) (hd2 : Has1D d2) :
    HasJ2 (groupR0 leg0 leg1 leg2 d0 d1 d2) c δ := by
  have hq0_0 := has1D_linPR hL0 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  have hq1_0 := has1D_linPR hL1 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  have hq2_0 := has1D_linPR hL2 (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)
  refine hasJ2_add (hasJ2_add (hasJ2_const _ c δ) (hasJ2_add (hasJ2_liftD0 ((has1D_sc _ (has1D_jsRD hd0 hq0_0 _)))) (hasJ2_add (hasJ2_liftD1 ((has1D_sc _ (has1D_jsRD hd1 hq1_0 _)))) (hasJ2_liftD2 ((has1D_sc _ (has1D_jsRD hd2 hq2_0 _))))))) ?_
  exact hasJ2_add ((hasJ2_liftP01_sc _ hq0_0 hq1_0)) (hasJ2_add ((hasJ2_liftP02_sc _ hq0_0 hq2_0)) ((hasJ2_liftP12_sc _ hq1_0 hq2_0)))
lemma hasJ2_groupR1 {r01 r02 r12 : J2R} {leg0 leg1 leg2 : Leg5 D1R} {d0 d1 d2 : D1R} {c δ : ℝ × ℝ × ℝ}
    (hr01 : HasJ2 r01 c δ) (hr02 : HasJ2 r02 c δ) (hr12 : HasJ2 r12 c δ)
    (hL0 : HasLeg1D leg0) (hL1 : HasLeg1D leg1) (hL2 : HasLeg1D leg2)
    (hd0 : Has1D d0) (hd1 : Has1D d1) (hd2 : Has1D d2) :
    HasJ2 (groupR1 r01 r02 r12 leg0 leg1 leg2 d0 d1 d2) c δ := by
  have hq0_0 := has1D_linPR hL0 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  have hq1_0 := has1D_linPR hL1 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  have hq2_0 := has1D_linPR hL2 (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)
  have hq0_1 := has1D_linPR hL0 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  have hq1_1 := has1D_linPR hL1 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  have hq2_1 := has1D_linPR hL2 (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)
  have hq0_2 := has1D_linPR hL0 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  have hq1_2 := has1D_linPR hL1 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  have hq2_2 := has1D_linPR hL2 (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)
  refine hasJ2_add (hasJ2_add (hasJ2_liftD0 ((has1D_add (has1D_add (has1D_sc _ (has1D_jsRD hd0 hq0_0 _)) (has1D_sc _ (has1D_jsRD hd0 hq0_1 _))) (has1D_sc _ (has1D_jsRD hd0 hq0_2 _))))) (hasJ2_add (hasJ2_liftD1 ((has1D_add (has1D_add (has1D_sc _ (has1D_jsRD hd1 hq1_0 _)) (has1D_sc _ (has1D_jsRD hd1 hq1_1 _))) (has1D_sc _ (has1D_jsRD hd1 hq1_2 _))))) (hasJ2_liftD2 ((has1D_add (has1D_add (has1D_sc _ (has1D_jsRD hd2 hq2_0 _)) (has1D_sc _ (has1D_jsRD hd2 hq2_1 _))) (has1D_sc _ (has1D_jsRD hd2 hq2_2 _))))))) ?_
  exact hasJ2_add (hasJ2_mul hr01 ((hasJ2_liftP01_add (hasJ2_liftP01_add (hasJ2_liftP01_sc _ hq0_0 hq1_0) (hasJ2_liftP01_sc _ hq0_1 hq1_1)) (hasJ2_liftP01_sc _ hq0_2 hq1_2)))) (hasJ2_add (hasJ2_mul hr02 ((hasJ2_liftP02_add (hasJ2_liftP02_add (hasJ2_liftP02_sc _ hq0_0 hq2_0) (hasJ2_liftP02_sc _ hq0_1 hq2_1)) (hasJ2_liftP02_sc _ hq0_2 hq2_2)))) (hasJ2_mul hr12 ((hasJ2_liftP12_add (hasJ2_liftP12_add (hasJ2_liftP12_sc _ hq1_0 hq2_0) (hasJ2_liftP12_sc _ hq1_1 hq2_1)) (hasJ2_liftP12_sc _ hq1_2 hq2_2)))))
lemma hasJ2_groupR2 {r01 r02 r12 : J2R} {leg0 leg1 leg2 : Leg5 D1R} {d0 d1 d2 : D1R} {c δ : ℝ × ℝ × ℝ}
    (hr01 : HasJ2 r01 c δ) (hr02 : HasJ2 r02 c δ) (hr12 : HasJ2 r12 c δ)
    (hL0 : HasLeg1D leg0) (hL1 : HasLeg1D leg1) (hL2 : HasLeg1D leg2)
    (hd0 : Has1D d0) (hd1 : Has1D d1) (hd2 : Has1D d2) :
    HasJ2 (groupR2 r01 r02 r12 leg0 leg1 leg2 d0 d1 d2) c δ := by
  have hq0_0 := has1D_linPR hL0 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  have hq1_0 := has1D_linPR hL1 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  have hq2_0 := has1D_linPR hL2 (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)
  have hq0_1 := has1D_linPR hL0 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  have hq1_1 := has1D_linPR hL1 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  have hq2_1 := has1D_linPR hL2 (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)
  refine hasJ2_add (hasJ2_add (hasJ2_liftD0 ((has1D_add (has1D_sc _ (has1D_jsRD hd0 hq0_0 _)) (has1D_sc _ (has1D_jsRD hd0 hq0_1 _))))) (hasJ2_add (hasJ2_liftD1 ((has1D_add (has1D_sc _ (has1D_jsRD hd1 hq1_0 _)) (has1D_sc _ (has1D_jsRD hd1 hq1_1 _))))) (hasJ2_liftD2 ((has1D_add (has1D_sc _ (has1D_jsRD hd2 hq2_0 _)) (has1D_sc _ (has1D_jsRD hd2 hq2_1 _))))))) ?_
  exact hasJ2_add (hasJ2_mul hr01 ((hasJ2_liftP01_add (hasJ2_liftP01_sc _ hq0_0 hq1_0) (hasJ2_liftP01_sc _ hq0_1 hq1_1)))) (hasJ2_add (hasJ2_mul hr02 ((hasJ2_liftP02_add (hasJ2_liftP02_sc _ hq0_0 hq2_0) (hasJ2_liftP02_sc _ hq0_1 hq2_1)))) (hasJ2_mul hr12 ((hasJ2_liftP12_add (hasJ2_liftP12_sc _ hq1_0 hq2_0) (hasJ2_liftP12_sc _ hq1_1 hq2_1)))))
lemma hasJ2_groupR3 {r01 r02 r12 : J2R} {leg0 leg1 leg2 : Leg5 D1R} {d0 d1 d2 : D1R} {c δ : ℝ × ℝ × ℝ}
    (hr01 : HasJ2 r01 c δ) (hr02 : HasJ2 r02 c δ) (hr12 : HasJ2 r12 c δ)
    (hL0 : HasLeg1D leg0) (hL1 : HasLeg1D leg1) (hL2 : HasLeg1D leg2)
    (hd0 : Has1D d0) (hd1 : Has1D d1) (hd2 : Has1D d2) :
    HasJ2 (groupR3 r01 r02 r12 leg0 leg1 leg2 d0 d1 d2) c δ := by
  have hq0_0 := has1D_linPR hL0 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  have hq1_0 := has1D_linPR hL1 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  have hq2_0 := has1D_linPR hL2 (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)
  have hq0_1 := has1D_linPR hL0 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  have hq1_1 := has1D_linPR hL1 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  have hq2_1 := has1D_linPR hL2 (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)
  refine hasJ2_add (hasJ2_add (hasJ2_liftD0 ((has1D_add (has1D_sc _ (has1D_jsRD hd0 hq0_0 _)) (has1D_sc _ (has1D_jsRD hd0 hq0_1 _))))) (hasJ2_add (hasJ2_liftD1 ((has1D_add (has1D_sc _ (has1D_jsRD hd1 hq1_0 _)) (has1D_sc _ (has1D_jsRD hd1 hq1_1 _))))) (hasJ2_liftD2 ((has1D_add (has1D_sc _ (has1D_jsRD hd2 hq2_0 _)) (has1D_sc _ (has1D_jsRD hd2 hq2_1 _))))))) ?_
  exact hasJ2_add (hasJ2_mul hr01 ((hasJ2_liftP01_add (hasJ2_liftP01_sc _ hq0_0 hq1_0) (hasJ2_liftP01_sc _ hq0_1 hq1_1)))) (hasJ2_add (hasJ2_mul hr02 ((hasJ2_liftP02_add (hasJ2_liftP02_sc _ hq0_0 hq2_0) (hasJ2_liftP02_sc _ hq0_1 hq2_1)))) (hasJ2_mul hr12 ((hasJ2_liftP12_add (hasJ2_liftP12_sc _ hq1_0 hq2_0) (hasJ2_liftP12_sc _ hq1_1 hq2_1)))))
lemma hasJ2_groupR4 {r01 r02 r12 : J2R} {leg0 leg1 leg2 : Leg5 D1R} {d0 d1 d2 : D1R} {c δ : ℝ × ℝ × ℝ}
    (hr01 : HasJ2 r01 c δ) (hr02 : HasJ2 r02 c δ) (hr12 : HasJ2 r12 c δ)
    (hL0 : HasLeg1D leg0) (hL1 : HasLeg1D leg1) (hL2 : HasLeg1D leg2)
    (hd0 : Has1D d0) (hd1 : Has1D d1) (hd2 : Has1D d2) :
    HasJ2 (groupR4 r01 r02 r12 leg0 leg1 leg2 d0 d1 d2) c δ := by
  have hq0_0 := has1D_linPR hL0 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  have hq1_0 := has1D_linPR hL1 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  have hq2_0 := has1D_linPR hL2 (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)
  have hq0_1 := has1D_linPR hL0 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  have hq1_1 := has1D_linPR hL1 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  have hq2_1 := has1D_linPR hL2 (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)
  refine hasJ2_add (hasJ2_add (hasJ2_liftD0 ((has1D_add (has1D_sc _ (has1D_jsRD hd0 hq0_0 _)) (has1D_sc _ (has1D_jsRD hd0 hq0_1 _))))) (hasJ2_add (hasJ2_liftD1 ((has1D_add (has1D_sc _ (has1D_jsRD hd1 hq1_0 _)) (has1D_sc _ (has1D_jsRD hd1 hq1_1 _))))) (hasJ2_liftD2 ((has1D_add (has1D_sc _ (has1D_jsRD hd2 hq2_0 _)) (has1D_sc _ (has1D_jsRD hd2 hq2_1 _))))))) ?_
  exact hasJ2_add (hasJ2_mul hr01 ((hasJ2_liftP01_add (hasJ2_liftP01_sc _ hq0_0 hq1_0) (hasJ2_liftP01_sc _ hq0_1 hq1_1)))) (hasJ2_add (hasJ2_mul hr02 ((hasJ2_liftP02_add (hasJ2_liftP02_sc _ hq0_0 hq2_0) (hasJ2_liftP02_sc _ hq0_1 hq2_1)))) (hasJ2_mul hr12 ((hasJ2_liftP12_add (hasJ2_liftP12_sc _ hq1_0 hq2_0) (hasJ2_liftP12_sc _ hq1_1 hq2_1)))))
lemma hasJ2_groupR5 {r01 r02 r12 : J2R} {leg0 leg1 leg2 : Leg5 D1R} {d0 d1 d2 : D1R} {c δ : ℝ × ℝ × ℝ}
    (hr01 : HasJ2 r01 c δ) (hr02 : HasJ2 r02 c δ) (hr12 : HasJ2 r12 c δ)
    (hL0 : HasLeg1D leg0) (hL1 : HasLeg1D leg1) (hL2 : HasLeg1D leg2)
    (hd0 : Has1D d0) (hd1 : Has1D d1) (hd2 : Has1D d2) :
    HasJ2 (groupR5 r01 r02 r12 leg0 leg1 leg2 d0 d1 d2) c δ := by
  have hq0_0 := has1D_linPR hL0 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  have hq1_0 := has1D_linPR hL1 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  have hq2_0 := has1D_linPR hL2 (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)
  have hq0_1 := has1D_linPR hL0 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  have hq1_1 := has1D_linPR hL1 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  have hq2_1 := has1D_linPR hL2 (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)
  have hq0_2 := has1D_linPR hL0 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  have hq1_2 := has1D_linPR hL1 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  have hq2_2 := has1D_linPR hL2 (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)
  refine hasJ2_add (hasJ2_add (hasJ2_liftD0 ((has1D_add (has1D_add (has1D_sc _ (has1D_jsRD hd0 hq0_0 _)) (has1D_sc _ (has1D_jsRD hd0 hq0_1 _))) (has1D_sc _ (has1D_jsRD hd0 hq0_2 _))))) (hasJ2_add (hasJ2_liftD1 ((has1D_add (has1D_add (has1D_sc _ (has1D_jsRD hd1 hq1_0 _)) (has1D_sc _ (has1D_jsRD hd1 hq1_1 _))) (has1D_sc _ (has1D_jsRD hd1 hq1_2 _))))) (hasJ2_liftD2 ((has1D_add (has1D_add (has1D_sc _ (has1D_jsRD hd2 hq2_0 _)) (has1D_sc _ (has1D_jsRD hd2 hq2_1 _))) (has1D_sc _ (has1D_jsRD hd2 hq2_2 _))))))) ?_
  exact hasJ2_add (hasJ2_mul hr01 ((hasJ2_liftP01_add (hasJ2_liftP01_add (hasJ2_liftP01_sc _ hq0_0 hq1_0) (hasJ2_liftP01_sc _ hq0_1 hq1_1)) (hasJ2_liftP01_sc _ hq0_2 hq1_2)))) (hasJ2_add (hasJ2_mul hr02 ((hasJ2_liftP02_add (hasJ2_liftP02_add (hasJ2_liftP02_sc _ hq0_0 hq2_0) (hasJ2_liftP02_sc _ hq0_1 hq2_1)) (hasJ2_liftP02_sc _ hq0_2 hq2_2)))) (hasJ2_mul hr12 ((hasJ2_liftP12_add (hasJ2_liftP12_add (hasJ2_liftP12_sc _ hq1_0 hq2_0) (hasJ2_liftP12_sc _ hq1_1 hq2_1)) (hasJ2_liftP12_sc _ hq1_2 hq2_2)))))
lemma hasJ2_groupR6 {r01 r02 r12 : J2R} {leg0 leg1 leg2 : Leg5 D1R} {d0 d1 d2 : D1R} {c δ : ℝ × ℝ × ℝ}
    (hr01 : HasJ2 r01 c δ) (hr02 : HasJ2 r02 c δ) (hr12 : HasJ2 r12 c δ)
    (hL0 : HasLeg1D leg0) (hL1 : HasLeg1D leg1) (hL2 : HasLeg1D leg2)
    (hd0 : Has1D d0) (hd1 : Has1D d1) (hd2 : Has1D d2) :
    HasJ2 (groupR6 r01 r02 r12 leg0 leg1 leg2 d0 d1 d2) c δ := by
  have hq0_0 := has1D_linPR hL0 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  have hq1_0 := has1D_linPR hL1 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  have hq2_0 := has1D_linPR hL2 (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)
  have hq0_1 := has1D_linPR hL0 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  have hq1_1 := has1D_linPR hL1 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  have hq2_1 := has1D_linPR hL2 (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)
  refine hasJ2_add (hasJ2_add (hasJ2_liftD0 ((has1D_add (has1D_sc _ (has1D_jsRD hd0 hq0_0 _)) (has1D_sc _ (has1D_jsRD hd0 hq0_1 _))))) (hasJ2_add (hasJ2_liftD1 ((has1D_add (has1D_sc _ (has1D_jsRD hd1 hq1_0 _)) (has1D_sc _ (has1D_jsRD hd1 hq1_1 _))))) (hasJ2_liftD2 ((has1D_add (has1D_sc _ (has1D_jsRD hd2 hq2_0 _)) (has1D_sc _ (has1D_jsRD hd2 hq2_1 _))))))) ?_
  exact hasJ2_add (hasJ2_mul hr01 ((hasJ2_liftP01_add (hasJ2_liftP01_sc _ hq0_0 hq1_0) (hasJ2_liftP01_sc _ hq0_1 hq1_1)))) (hasJ2_add (hasJ2_mul hr02 ((hasJ2_liftP02_add (hasJ2_liftP02_sc _ hq0_0 hq2_0) (hasJ2_liftP02_sc _ hq0_1 hq2_1)))) (hasJ2_mul hr12 ((hasJ2_liftP12_add (hasJ2_liftP12_sc _ hq1_0 hq2_0) (hasJ2_liftP12_sc _ hq1_1 hq2_1)))))
private lemma groupR0_v_eq (x : ℝ × ℝ × ℝ) :
    (groupR0 leg5R leg5R leg5R d0R.p0 d0R.p0 d0R.p0).v x = (((83391 : ℚ) / 200000000) : ℝ) * triKernel 7 0 (pTerm hv3) ((((3797737 : ℚ) / 125000000) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) := by
  have hp0_0 : pTerm hv3 (aLin x.1) = (linPR leg5R (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)).v x.1 := by simpa [hv3] using pTerm_eq_linPR ((11393211 : ℚ) / 62500000) ((451737103 : ℚ) / 500000000) ((-227289261 : ℚ) / 1000000000) ((7362107 : ℚ) / 250000000) ((-62306833 : ℚ) / 200000000) x.1
  have hp1_0 : pTerm hv3 (aLin x.2.1) = (linPR leg5R (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)).v x.2.1 := by simpa [hv3] using pTerm_eq_linPR ((11393211 : ℚ) / 62500000) ((451737103 : ℚ) / 500000000) ((-227289261 : ℚ) / 1000000000) ((7362107 : ℚ) / 250000000) ((-62306833 : ℚ) / 200000000) x.2.1
  have hp2_0 : pTerm hv3 (aLin x.2.2) = (linPR leg5R (((11393211 : ℚ) / 62500000) : ℝ) (((451737103 : ℚ) / 500000000) : ℝ) (((-227289261 : ℚ) / 1000000000) : ℝ) (((7362107 : ℚ) / 250000000) : ℝ) (((-62306833 : ℚ) / 200000000) : ℝ)).v x.2.2 := by simpa [hv3] using pTerm_eq_linPR ((11393211 : ℚ) / 62500000) ((451737103 : ℚ) / 500000000) ((-227289261 : ℚ) / 1000000000) ((7362107 : ℚ) / 250000000) ((-62306833 : ℚ) / 200000000) x.2.2
  simp only [triKernel, projectedPower, hp0_0, hp1_0, hp2_0, groupR0, j2rAdd, j2rConst, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12,
    p2rSc, mkP2R, d1rAdd, d1rMul, d1rSc, jsRD, d0R, mkD6R, d1rConst, mul_one, pow_zero]
  push_cast; norm_num; ring
private lemma groupR1_v_eq (x : ℝ × ℝ × ℝ) :
    (groupR1 ((mkR6R (liftD0 oR) (liftD1 oR) zma01R).p1)
               ((mkR6R (liftD0 oR) (liftD2 oR) zma02R).p1)
               ((mkR6R (liftD1 oR) (liftD2 oR) zma12R).p1)
               leg5R leg5R leg5R d0R.p1 d0R.p1 d0R.p1).v x = (((54844083 : ℚ) / 500000000) : ℝ) * triKernel 7 1 (pTerm hv4) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((147609 : ℚ) / 500000000) : ℝ) * triKernel 7 1 (pTerm hv5) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((12903219 : ℚ) / 200000000) : ℝ) * triKernel 7 1 (pTerm hv9) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) := by
  have hp0_0 : pTerm hv4 (aLin x.1) = (linPR leg5R (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)).v x.1 := by simpa [hv4] using pTerm_eq_linPR ((237769591 : ℚ) / 250000000) ((68328999 : ℚ) / 500000000) ((-4890861 : ℚ) / 125000000) ((-68493549 : ℚ) / 500000000) ((-237651339 : ℚ) / 1000000000) x.1
  have hp1_0 : pTerm hv4 (aLin x.2.1) = (linPR leg5R (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)).v x.2.1 := by simpa [hv4] using pTerm_eq_linPR ((237769591 : ℚ) / 250000000) ((68328999 : ℚ) / 500000000) ((-4890861 : ℚ) / 125000000) ((-68493549 : ℚ) / 500000000) ((-237651339 : ℚ) / 1000000000) x.2.1
  have hp2_0 : pTerm hv4 (aLin x.2.2) = (linPR leg5R (((237769591 : ℚ) / 250000000) : ℝ) (((68328999 : ℚ) / 500000000) : ℝ) (((-4890861 : ℚ) / 125000000) : ℝ) (((-68493549 : ℚ) / 500000000) : ℝ) (((-237651339 : ℚ) / 1000000000) : ℝ)).v x.2.2 := by simpa [hv4] using pTerm_eq_linPR ((237769591 : ℚ) / 250000000) ((68328999 : ℚ) / 500000000) ((-4890861 : ℚ) / 125000000) ((-68493549 : ℚ) / 500000000) ((-237651339 : ℚ) / 1000000000) x.2.2
  have hp0_1 : pTerm hv5 (aLin x.1) = (linPR leg5R (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)).v x.1 := by simpa [hv5] using pTerm_eq_linPR ((-78773929 : ℚ) / 1000000000) ((234387763 : ℚ) / 250000000) ((24864593 : ℚ) / 500000000) ((33435413 : ℚ) / 100000000) ((11478413 : ℚ) / 500000000) x.1
  have hp1_1 : pTerm hv5 (aLin x.2.1) = (linPR leg5R (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)).v x.2.1 := by simpa [hv5] using pTerm_eq_linPR ((-78773929 : ℚ) / 1000000000) ((234387763 : ℚ) / 250000000) ((24864593 : ℚ) / 500000000) ((33435413 : ℚ) / 100000000) ((11478413 : ℚ) / 500000000) x.2.1
  have hp2_1 : pTerm hv5 (aLin x.2.2) = (linPR leg5R (((-78773929 : ℚ) / 1000000000) : ℝ) (((234387763 : ℚ) / 250000000) : ℝ) (((24864593 : ℚ) / 500000000) : ℝ) (((33435413 : ℚ) / 100000000) : ℝ) (((11478413 : ℚ) / 500000000) : ℝ)).v x.2.2 := by simpa [hv5] using pTerm_eq_linPR ((-78773929 : ℚ) / 1000000000) ((234387763 : ℚ) / 250000000) ((24864593 : ℚ) / 500000000) ((33435413 : ℚ) / 100000000) ((11478413 : ℚ) / 500000000) x.2.2
  have hp0_2 : pTerm hv9 (aLin x.1) = (linPR leg5R (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)).v x.1 := by simpa [hv9] using pTerm_eq_linPR ((-463825907 : ℚ) / 500000000) ((-5469879 : ℚ) / 100000000) ((5271721 : ℚ) / 20000000) ((-212886341 : ℚ) / 1000000000) ((-18401747 : ℚ) / 125000000) x.1
  have hp1_2 : pTerm hv9 (aLin x.2.1) = (linPR leg5R (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)).v x.2.1 := by simpa [hv9] using pTerm_eq_linPR ((-463825907 : ℚ) / 500000000) ((-5469879 : ℚ) / 100000000) ((5271721 : ℚ) / 20000000) ((-212886341 : ℚ) / 1000000000) ((-18401747 : ℚ) / 125000000) x.2.1
  have hp2_2 : pTerm hv9 (aLin x.2.2) = (linPR leg5R (((-463825907 : ℚ) / 500000000) : ℝ) (((-5469879 : ℚ) / 100000000) : ℝ) (((5271721 : ℚ) / 20000000) : ℝ) (((-212886341 : ℚ) / 1000000000) : ℝ) (((-18401747 : ℚ) / 125000000) : ℝ)).v x.2.2 := by simpa [hv9] using pTerm_eq_linPR ((-463825907 : ℚ) / 500000000) ((-5469879 : ℚ) / 100000000) ((5271721 : ℚ) / 20000000) ((-212886341 : ℚ) / 1000000000) ((-18401747 : ℚ) / 125000000) x.2.2
  have hr01 : (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p1.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 1 := (mkR6R_v_01 x).1
  have hr02 : (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p1.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 1 := (mkR6R_v_02 x).1
  have hr12 : (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p1.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 1 := (mkR6R_v_12 x).1
  have hd0 : d0R.p1.v x.1 = (1 - (aLin x.1) ^ 2) ^ 1 := (mkD6R_v x.1).2.1
  have hd1 : d0R.p1.v x.2.1 = (1 - (aLin x.2.1) ^ 2) ^ 1 := (mkD6R_v x.2.1).2.1
  have hd2 : d0R.p1.v x.2.2 = (1 - (aLin x.2.2) ^ 2) ^ 1 := (mkD6R_v x.2.2).2.1
  simp only [groupR1, j2rAdd, mulJR01, mulJR02, mulJR12, j2rMul, hr01, hr02, hr12]
  simp only [triKernel, hp0_0, hp1_0, hp2_0, hp0_1, hp1_1, hp2_1, hp0_2, hp1_2, hp2_2, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12,
    p2rAdd, p2rSc, mkP2R, d1rAdd, d1rMul, d1rSc, jsRD, hd0, hd1, hd2, Rat.cast_zero, mul_zero, add_zero, zero_mul]
  push_cast; norm_num; ring
private lemma groupR2_v_eq (x : ℝ × ℝ × ℝ) :
    (groupR2 ((mkR6R (liftD0 oR) (liftD1 oR) zma01R).p2)
               ((mkR6R (liftD0 oR) (liftD2 oR) zma02R).p2)
               ((mkR6R (liftD1 oR) (liftD2 oR) zma12R).p2)
               leg5R leg5R leg5R d0R.p2 d0R.p2 d0R.p2).v x = (((37298363 : ℚ) / 500000000) : ℝ) * triKernel 7 2 (pTerm hv6) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((64676041 : ℚ) / 1000000000) : ℝ) * triKernel 7 2 (pTerm hv10) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) := by
  have hp0_0 : pTerm hv6 (aLin x.1) = (linPR leg5R (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)).v x.1 := by simpa [hv6] using pTerm_eq_linPR ((409004047 : ℚ) / 500000000) ((-202103763 : ℚ) / 500000000) ((6882437 : ℚ) / 250000000) ((203670929 : ℚ) / 500000000) ((-704343 : ℚ) / 25000000) x.1
  have hp1_0 : pTerm hv6 (aLin x.2.1) = (linPR leg5R (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)).v x.2.1 := by simpa [hv6] using pTerm_eq_linPR ((409004047 : ℚ) / 500000000) ((-202103763 : ℚ) / 500000000) ((6882437 : ℚ) / 250000000) ((203670929 : ℚ) / 500000000) ((-704343 : ℚ) / 25000000) x.2.1
  have hp2_0 : pTerm hv6 (aLin x.2.2) = (linPR leg5R (((409004047 : ℚ) / 500000000) : ℝ) (((-202103763 : ℚ) / 500000000) : ℝ) (((6882437 : ℚ) / 250000000) : ℝ) (((203670929 : ℚ) / 500000000) : ℝ) (((-704343 : ℚ) / 25000000) : ℝ)).v x.2.2 := by simpa [hv6] using pTerm_eq_linPR ((409004047 : ℚ) / 500000000) ((-202103763 : ℚ) / 500000000) ((6882437 : ℚ) / 250000000) ((203670929 : ℚ) / 500000000) ((-704343 : ℚ) / 25000000) x.2.2
  have hp0_1 : pTerm hv10 (aLin x.1) = (linPR leg5R (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)).v x.1 := by simpa [hv10] using pTerm_eq_linPR ((115425981 : ℚ) / 125000000) ((63435527 : ℚ) / 1000000000) ((23021323 : ℚ) / 125000000) ((-29925309 : ℚ) / 250000000) ((-19268527 : ℚ) / 62500000) x.1
  have hp1_1 : pTerm hv10 (aLin x.2.1) = (linPR leg5R (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)).v x.2.1 := by simpa [hv10] using pTerm_eq_linPR ((115425981 : ℚ) / 125000000) ((63435527 : ℚ) / 1000000000) ((23021323 : ℚ) / 125000000) ((-29925309 : ℚ) / 250000000) ((-19268527 : ℚ) / 62500000) x.2.1
  have hp2_1 : pTerm hv10 (aLin x.2.2) = (linPR leg5R (((115425981 : ℚ) / 125000000) : ℝ) (((63435527 : ℚ) / 1000000000) : ℝ) (((23021323 : ℚ) / 125000000) : ℝ) (((-29925309 : ℚ) / 250000000) : ℝ) (((-19268527 : ℚ) / 62500000) : ℝ)).v x.2.2 := by simpa [hv10] using pTerm_eq_linPR ((115425981 : ℚ) / 125000000) ((63435527 : ℚ) / 1000000000) ((23021323 : ℚ) / 125000000) ((-29925309 : ℚ) / 250000000) ((-19268527 : ℚ) / 62500000) x.2.2
  have hr01 : (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p2.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 2 := (mkR6R_v_01 x).2.1
  have hr02 : (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p2.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 2 := (mkR6R_v_02 x).2.1
  have hr12 : (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p2.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 2 := (mkR6R_v_12 x).2.1
  have hd0 : d0R.p2.v x.1 = (1 - (aLin x.1) ^ 2) ^ 2 := (mkD6R_v x.1).2.2.1
  have hd1 : d0R.p2.v x.2.1 = (1 - (aLin x.2.1) ^ 2) ^ 2 := (mkD6R_v x.2.1).2.2.1
  have hd2 : d0R.p2.v x.2.2 = (1 - (aLin x.2.2) ^ 2) ^ 2 := (mkD6R_v x.2.2).2.2.1
  simp only [groupR2, j2rAdd, mulJR01, mulJR02, mulJR12, j2rMul, hr01, hr02, hr12]
  simp only [triKernel, hp0_0, hp1_0, hp2_0, hp0_1, hp1_1, hp2_1, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12,
    p2rAdd, p2rSc, mkP2R, d1rAdd, d1rMul, d1rSc, jsRD, hd0, hd1, hd2, Rat.cast_zero, mul_zero, add_zero, zero_mul]
  push_cast; norm_num; ring
private lemma groupR3_v_eq (x : ℝ × ℝ × ℝ) :
    (groupR3 ((mkR6R (liftD0 oR) (liftD1 oR) zma01R).p3)
               ((mkR6R (liftD0 oR) (liftD2 oR) zma02R).p3)
               ((mkR6R (liftD1 oR) (liftD2 oR) zma12R).p3)
               leg5R leg5R leg5R d0R.p3 d0R.p3 d0R.p3).v x = (((68328371 : ℚ) / 500000000) : ℝ) * triKernel 7 3 (pTerm hv7) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((2320989 : ℚ) / 500000000) : ℝ) * triKernel 7 3 (pTerm hv11) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) := by
  have hp0_0 : pTerm hv7 (aLin x.1) = (linPR leg5R (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)).v x.1 := by simpa [hv7] using pTerm_eq_linPR ((-125883559 : ℚ) / 250000000) ((450071683 : ℚ) / 1000000000) ((-110171393 : ℚ) / 200000000) ((385235389 : ℚ) / 1000000000) ((-75844847 : ℚ) / 250000000) x.1
  have hp1_0 : pTerm hv7 (aLin x.2.1) = (linPR leg5R (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)).v x.2.1 := by simpa [hv7] using pTerm_eq_linPR ((-125883559 : ℚ) / 250000000) ((450071683 : ℚ) / 1000000000) ((-110171393 : ℚ) / 200000000) ((385235389 : ℚ) / 1000000000) ((-75844847 : ℚ) / 250000000) x.2.1
  have hp2_0 : pTerm hv7 (aLin x.2.2) = (linPR leg5R (((-125883559 : ℚ) / 250000000) : ℝ) (((450071683 : ℚ) / 1000000000) : ℝ) (((-110171393 : ℚ) / 200000000) : ℝ) (((385235389 : ℚ) / 1000000000) : ℝ) (((-75844847 : ℚ) / 250000000) : ℝ)).v x.2.2 := by simpa [hv7] using pTerm_eq_linPR ((-125883559 : ℚ) / 250000000) ((450071683 : ℚ) / 1000000000) ((-110171393 : ℚ) / 200000000) ((385235389 : ℚ) / 1000000000) ((-75844847 : ℚ) / 250000000) x.2.2
  have hp0_1 : pTerm hv11 (aLin x.1) = (linPR leg5R (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)).v x.1 := by simpa [hv11] using pTerm_eq_linPR ((-338073289 : ℚ) / 500000000) ((20921181 : ℚ) / 40000000) ((-30625041 : ℚ) / 62500000) ((8813963 : ℚ) / 1000000000) ((170550851 : ℚ) / 1000000000) x.1
  have hp1_1 : pTerm hv11 (aLin x.2.1) = (linPR leg5R (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)).v x.2.1 := by simpa [hv11] using pTerm_eq_linPR ((-338073289 : ℚ) / 500000000) ((20921181 : ℚ) / 40000000) ((-30625041 : ℚ) / 62500000) ((8813963 : ℚ) / 1000000000) ((170550851 : ℚ) / 1000000000) x.2.1
  have hp2_1 : pTerm hv11 (aLin x.2.2) = (linPR leg5R (((-338073289 : ℚ) / 500000000) : ℝ) (((20921181 : ℚ) / 40000000) : ℝ) (((-30625041 : ℚ) / 62500000) : ℝ) (((8813963 : ℚ) / 1000000000) : ℝ) (((170550851 : ℚ) / 1000000000) : ℝ)).v x.2.2 := by simpa [hv11] using pTerm_eq_linPR ((-338073289 : ℚ) / 500000000) ((20921181 : ℚ) / 40000000) ((-30625041 : ℚ) / 62500000) ((8813963 : ℚ) / 1000000000) ((170550851 : ℚ) / 1000000000) x.2.2
  have hr01 : (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p3.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 3 := (mkR6R_v_01 x).2.2.1
  have hr02 : (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p3.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 3 := (mkR6R_v_02 x).2.2.1
  have hr12 : (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p3.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 3 := (mkR6R_v_12 x).2.2.1
  have hd0 : d0R.p3.v x.1 = (1 - (aLin x.1) ^ 2) ^ 3 := (mkD6R_v x.1).2.2.2.1
  have hd1 : d0R.p3.v x.2.1 = (1 - (aLin x.2.1) ^ 2) ^ 3 := (mkD6R_v x.2.1).2.2.2.1
  have hd2 : d0R.p3.v x.2.2 = (1 - (aLin x.2.2) ^ 2) ^ 3 := (mkD6R_v x.2.2).2.2.2.1
  simp only [groupR3, j2rAdd, mulJR01, mulJR02, mulJR12, j2rMul, hr01, hr02, hr12]
  simp only [triKernel, hp0_0, hp1_0, hp2_0, hp0_1, hp1_1, hp2_1, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12,
    p2rAdd, p2rSc, mkP2R, d1rAdd, d1rMul, d1rSc, jsRD, hd0, hd1, hd2, Rat.cast_zero, mul_zero, add_zero, zero_mul]
  push_cast; norm_num; ring
private lemma groupR4_v_eq (x : ℝ × ℝ × ℝ) :
    (groupR4 ((mkR6R (liftD0 oR) (liftD1 oR) zma01R).p4)
               ((mkR6R (liftD0 oR) (liftD2 oR) zma02R).p4)
               ((mkR6R (liftD1 oR) (liftD2 oR) zma12R).p4)
               leg5R leg5R leg5R d0R.p4 d0R.p4 d0R.p4).v x = (((20242407 : ℚ) / 1000000000) : ℝ) * triKernel 7 4 (pTerm hv1) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((303728649 : ℚ) / 1000000000) : ℝ) * triKernel 7 4 (pTerm hv12) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) := by
  have hp0_0 : pTerm hv1 (aLin x.1) = (linPR leg5R (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)).v x.1 := by simpa [hv1] using pTerm_eq_linPR ((132840207 : ℚ) / 250000000) ((-45408039 : ℚ) / 125000000) ((38361177 : ℚ) / 125000000) ((-520295111 : ℚ) / 1000000000) ((469900621 : ℚ) / 1000000000) x.1
  have hp1_0 : pTerm hv1 (aLin x.2.1) = (linPR leg5R (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)).v x.2.1 := by simpa [hv1] using pTerm_eq_linPR ((132840207 : ℚ) / 250000000) ((-45408039 : ℚ) / 125000000) ((38361177 : ℚ) / 125000000) ((-520295111 : ℚ) / 1000000000) ((469900621 : ℚ) / 1000000000) x.2.1
  have hp2_0 : pTerm hv1 (aLin x.2.2) = (linPR leg5R (((132840207 : ℚ) / 250000000) : ℝ) (((-45408039 : ℚ) / 125000000) : ℝ) (((38361177 : ℚ) / 125000000) : ℝ) (((-520295111 : ℚ) / 1000000000) : ℝ) (((469900621 : ℚ) / 1000000000) : ℝ)).v x.2.2 := by simpa [hv1] using pTerm_eq_linPR ((132840207 : ℚ) / 250000000) ((-45408039 : ℚ) / 125000000) ((38361177 : ℚ) / 125000000) ((-520295111 : ℚ) / 1000000000) ((469900621 : ℚ) / 1000000000) x.2.2
  have hp0_1 : pTerm hv12 (aLin x.1) = (linPR leg5R (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)).v x.1 := by simpa [hv12] using pTerm_eq_linPR ((-193369549 : ℚ) / 1000000000) ((13321269 : ℚ) / 25000000) ((-772612773 : ℚ) / 1000000000) ((67165929 : ℚ) / 250000000) ((-12226761 : ℚ) / 125000000) x.1
  have hp1_1 : pTerm hv12 (aLin x.2.1) = (linPR leg5R (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)).v x.2.1 := by simpa [hv12] using pTerm_eq_linPR ((-193369549 : ℚ) / 1000000000) ((13321269 : ℚ) / 25000000) ((-772612773 : ℚ) / 1000000000) ((67165929 : ℚ) / 250000000) ((-12226761 : ℚ) / 125000000) x.2.1
  have hp2_1 : pTerm hv12 (aLin x.2.2) = (linPR leg5R (((-193369549 : ℚ) / 1000000000) : ℝ) (((13321269 : ℚ) / 25000000) : ℝ) (((-772612773 : ℚ) / 1000000000) : ℝ) (((67165929 : ℚ) / 250000000) : ℝ) (((-12226761 : ℚ) / 125000000) : ℝ)).v x.2.2 := by simpa [hv12] using pTerm_eq_linPR ((-193369549 : ℚ) / 1000000000) ((13321269 : ℚ) / 25000000) ((-772612773 : ℚ) / 1000000000) ((67165929 : ℚ) / 250000000) ((-12226761 : ℚ) / 125000000) x.2.2
  have hr01 : (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p4.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 4 := (mkR6R_v_01 x).2.2.2.1
  have hr02 : (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p4.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 4 := (mkR6R_v_02 x).2.2.2.1
  have hr12 : (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p4.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 4 := (mkR6R_v_12 x).2.2.2.1
  have hd0 : d0R.p4.v x.1 = (1 - (aLin x.1) ^ 2) ^ 4 := (mkD6R_v x.1).2.2.2.2.1
  have hd1 : d0R.p4.v x.2.1 = (1 - (aLin x.2.1) ^ 2) ^ 4 := (mkD6R_v x.2.1).2.2.2.2.1
  have hd2 : d0R.p4.v x.2.2 = (1 - (aLin x.2.2) ^ 2) ^ 4 := (mkD6R_v x.2.2).2.2.2.2.1
  simp only [groupR4, j2rAdd, mulJR01, mulJR02, mulJR12, j2rMul, hr01, hr02, hr12]
  simp only [triKernel, hp0_0, hp1_0, hp2_0, hp0_1, hp1_1, hp2_1, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12,
    p2rAdd, p2rSc, mkP2R, d1rAdd, d1rMul, d1rSc, jsRD, hd0, hd1, hd2, Rat.cast_zero, mul_zero, add_zero, zero_mul]
  push_cast; norm_num; ring
private lemma groupR5_v_eq (x : ℝ × ℝ × ℝ) :
    (groupR5 ((mkR6R (liftD0 oR) (liftD1 oR) zma01R).p5)
               ((mkR6R (liftD0 oR) (liftD2 oR) zma02R).p5)
               ((mkR6R (liftD1 oR) (liftD2 oR) zma12R).p5)
               leg5R leg5R leg5R d0R.p5 d0R.p5 d0R.p5).v x = (((3252431 : ℚ) / 1000000000) : ℝ) * triKernel 7 5 (pTerm hv2) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((6409741 : ℚ) / 100000000) : ℝ) * triKernel 7 5 (pTerm hv8) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((49803731 : ℚ) / 1000000000) : ℝ) * triKernel 7 5 (pTerm hv13) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) := by
  have hp0_0 : pTerm hv2 (aLin x.1) = (linPR leg5R (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)).v x.1 := by simpa [hv2] using pTerm_eq_linPR ((-55215357 : ℚ) / 250000000) ((237205787 : ℚ) / 500000000) ((435585857 : ℚ) / 1000000000) ((-178173353 : ℚ) / 250000000) ((168780773 : ℚ) / 1000000000) x.1
  have hp1_0 : pTerm hv2 (aLin x.2.1) = (linPR leg5R (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)).v x.2.1 := by simpa [hv2] using pTerm_eq_linPR ((-55215357 : ℚ) / 250000000) ((237205787 : ℚ) / 500000000) ((435585857 : ℚ) / 1000000000) ((-178173353 : ℚ) / 250000000) ((168780773 : ℚ) / 1000000000) x.2.1
  have hp2_0 : pTerm hv2 (aLin x.2.2) = (linPR leg5R (((-55215357 : ℚ) / 250000000) : ℝ) (((237205787 : ℚ) / 500000000) : ℝ) (((435585857 : ℚ) / 1000000000) : ℝ) (((-178173353 : ℚ) / 250000000) : ℝ) (((168780773 : ℚ) / 1000000000) : ℝ)).v x.2.2 := by simpa [hv2] using pTerm_eq_linPR ((-55215357 : ℚ) / 250000000) ((237205787 : ℚ) / 500000000) ((435585857 : ℚ) / 1000000000) ((-178173353 : ℚ) / 250000000) ((168780773 : ℚ) / 1000000000) x.2.2
  have hp0_1 : pTerm hv8 (aLin x.1) = (linPR leg5R (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)).v x.1 := by simpa [hv8] using pTerm_eq_linPR ((-25977049 : ℚ) / 100000000) ((-62616691 : ℚ) / 1000000000) ((136302589 : ℚ) / 250000000) ((-139737483 : ℚ) / 250000000) ((564729213 : ℚ) / 1000000000) x.1
  have hp1_1 : pTerm hv8 (aLin x.2.1) = (linPR leg5R (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)).v x.2.1 := by simpa [hv8] using pTerm_eq_linPR ((-25977049 : ℚ) / 100000000) ((-62616691 : ℚ) / 1000000000) ((136302589 : ℚ) / 250000000) ((-139737483 : ℚ) / 250000000) ((564729213 : ℚ) / 1000000000) x.2.1
  have hp2_1 : pTerm hv8 (aLin x.2.2) = (linPR leg5R (((-25977049 : ℚ) / 100000000) : ℝ) (((-62616691 : ℚ) / 1000000000) : ℝ) (((136302589 : ℚ) / 250000000) : ℝ) (((-139737483 : ℚ) / 250000000) : ℝ) (((564729213 : ℚ) / 1000000000) : ℝ)).v x.2.2 := by simpa [hv8] using pTerm_eq_linPR ((-25977049 : ℚ) / 100000000) ((-62616691 : ℚ) / 1000000000) ((136302589 : ℚ) / 250000000) ((-139737483 : ℚ) / 250000000) ((564729213 : ℚ) / 1000000000) x.2.2
  have hp0_2 : pTerm hv13 (aLin x.1) = (linPR leg5R (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)).v x.1 := by simpa [hv13] using pTerm_eq_linPR ((-654417019 : ℚ) / 1000000000) ((293663173 : ℚ) / 500000000) ((97140857 : ℚ) / 250000000) ((-13335027 : ℚ) / 62500000) ((87008501 : ℚ) / 500000000) x.1
  have hp1_2 : pTerm hv13 (aLin x.2.1) = (linPR leg5R (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)).v x.2.1 := by simpa [hv13] using pTerm_eq_linPR ((-654417019 : ℚ) / 1000000000) ((293663173 : ℚ) / 500000000) ((97140857 : ℚ) / 250000000) ((-13335027 : ℚ) / 62500000) ((87008501 : ℚ) / 500000000) x.2.1
  have hp2_2 : pTerm hv13 (aLin x.2.2) = (linPR leg5R (((-654417019 : ℚ) / 1000000000) : ℝ) (((293663173 : ℚ) / 500000000) : ℝ) (((97140857 : ℚ) / 250000000) : ℝ) (((-13335027 : ℚ) / 62500000) : ℝ) (((87008501 : ℚ) / 500000000) : ℝ)).v x.2.2 := by simpa [hv13] using pTerm_eq_linPR ((-654417019 : ℚ) / 1000000000) ((293663173 : ℚ) / 500000000) ((97140857 : ℚ) / 250000000) ((-13335027 : ℚ) / 62500000) ((87008501 : ℚ) / 500000000) x.2.2
  have hr01 : (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p5.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 5 := (mkR6R_v_01 x).2.2.2.2.1
  have hr02 : (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p5.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 5 := (mkR6R_v_02 x).2.2.2.2.1
  have hr12 : (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p5.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 5 := (mkR6R_v_12 x).2.2.2.2.1
  have hd0 : d0R.p5.v x.1 = (1 - (aLin x.1) ^ 2) ^ 5 := (mkD6R_v x.1).2.2.2.2.2.1
  have hd1 : d0R.p5.v x.2.1 = (1 - (aLin x.2.1) ^ 2) ^ 5 := (mkD6R_v x.2.1).2.2.2.2.2.1
  have hd2 : d0R.p5.v x.2.2 = (1 - (aLin x.2.2) ^ 2) ^ 5 := (mkD6R_v x.2.2).2.2.2.2.2.1
  simp only [groupR5, j2rAdd, mulJR01, mulJR02, mulJR12, j2rMul, hr01, hr02, hr12]
  simp only [triKernel, hp0_0, hp1_0, hp2_0, hp0_1, hp1_1, hp2_1, hp0_2, hp1_2, hp2_2, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12,
    p2rAdd, p2rSc, mkP2R, d1rAdd, d1rMul, d1rSc, jsRD, hd0, hd1, hd2, Rat.cast_zero, mul_zero, add_zero, zero_mul]
  push_cast; norm_num; ring
private lemma groupR6_v_eq (x : ℝ × ℝ × ℝ) :
    (groupR6 ((mkR6R (liftD0 oR) (liftD1 oR) zma01R).p6)
               ((mkR6R (liftD0 oR) (liftD2 oR) zma02R).p6)
               ((mkR6R (liftD1 oR) (liftD2 oR) zma12R).p6)
               leg5R leg5R leg5R d0R.p6 d0R.p6 d0R.p6).v x = (((39792903 : ℚ) / 500000000) : ℝ) * triKernel 7 6 (pTerm hv0) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((23801647 : ℚ) / 1000000000) : ℝ) * triKernel 7 6 (pTerm hv14) (((0 : ℚ) : ℝ)) (aLin x.1) (aLin x.2.1) (aLin x.2.2) := by
  have hp0_0 : pTerm hv0 (aLin x.1) = (linPR leg5R (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)).v x.1 := by simpa [hv0] using pTerm_eq_linPR ((-48347467 : ℚ) / 100000000) ((71799777 : ℚ) / 100000000) ((-79965603 : ℚ) / 250000000) ((-22168053 : ℚ) / 1000000000) ((38461417 : ℚ) / 100000000) x.1
  have hp1_0 : pTerm hv0 (aLin x.2.1) = (linPR leg5R (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)).v x.2.1 := by simpa [hv0] using pTerm_eq_linPR ((-48347467 : ℚ) / 100000000) ((71799777 : ℚ) / 100000000) ((-79965603 : ℚ) / 250000000) ((-22168053 : ℚ) / 1000000000) ((38461417 : ℚ) / 100000000) x.2.1
  have hp2_0 : pTerm hv0 (aLin x.2.2) = (linPR leg5R (((-48347467 : ℚ) / 100000000) : ℝ) (((71799777 : ℚ) / 100000000) : ℝ) (((-79965603 : ℚ) / 250000000) : ℝ) (((-22168053 : ℚ) / 1000000000) : ℝ) (((38461417 : ℚ) / 100000000) : ℝ)).v x.2.2 := by simpa [hv0] using pTerm_eq_linPR ((-48347467 : ℚ) / 100000000) ((71799777 : ℚ) / 100000000) ((-79965603 : ℚ) / 250000000) ((-22168053 : ℚ) / 1000000000) ((38461417 : ℚ) / 100000000) x.2.2
  have hp0_1 : pTerm hv14 (aLin x.1) = (linPR leg5R (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)).v x.1 := by simpa [hv14] using pTerm_eq_linPR ((-30827453 : ℚ) / 200000000) ((918452117 : ℚ) / 1000000000) ((-73621637 : ℚ) / 250000000) ((-63664923 : ℚ) / 1000000000) ((6397621 : ℚ) / 31250000) x.1
  have hp1_1 : pTerm hv14 (aLin x.2.1) = (linPR leg5R (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)).v x.2.1 := by simpa [hv14] using pTerm_eq_linPR ((-30827453 : ℚ) / 200000000) ((918452117 : ℚ) / 1000000000) ((-73621637 : ℚ) / 250000000) ((-63664923 : ℚ) / 1000000000) ((6397621 : ℚ) / 31250000) x.2.1
  have hp2_1 : pTerm hv14 (aLin x.2.2) = (linPR leg5R (((-30827453 : ℚ) / 200000000) : ℝ) (((918452117 : ℚ) / 1000000000) : ℝ) (((-73621637 : ℚ) / 250000000) : ℝ) (((-63664923 : ℚ) / 1000000000) : ℝ) (((6397621 : ℚ) / 31250000) : ℝ)).v x.2.2 := by simpa [hv14] using pTerm_eq_linPR ((-30827453 : ℚ) / 200000000) ((918452117 : ℚ) / 1000000000) ((-73621637 : ℚ) / 250000000) ((-63664923 : ℚ) / 1000000000) ((6397621 : ℚ) / 31250000) x.2.2
  have hr01 : (mkR6R (liftD0 oR) (liftD1 oR) zma01R).p6.v x = projectedPower (aLin x.1) (aLin x.2.1) (aLin x.2.2) 6 := (mkR6R_v_01 x).2.2.2.2.2
  have hr02 : (mkR6R (liftD0 oR) (liftD2 oR) zma02R).p6.v x = projectedPower (aLin x.1) (aLin x.2.2) (aLin x.2.1) 6 := (mkR6R_v_02 x).2.2.2.2.2
  have hr12 : (mkR6R (liftD1 oR) (liftD2 oR) zma12R).p6.v x = projectedPower (aLin x.2.1) (aLin x.2.2) (aLin x.1) 6 := (mkR6R_v_12 x).2.2.2.2.2
  have hd0 : d0R.p6.v x.1 = (1 - (aLin x.1) ^ 2) ^ 6 := (mkD6R_v x.1).2.2.2.2.2.2
  have hd1 : d0R.p6.v x.2.1 = (1 - (aLin x.2.1) ^ 2) ^ 6 := (mkD6R_v x.2.1).2.2.2.2.2.2
  have hd2 : d0R.p6.v x.2.2 = (1 - (aLin x.2.2) ^ 2) ^ 6 := (mkD6R_v x.2.2).2.2.2.2.2.2
  simp only [groupR6, j2rAdd, mulJR01, mulJR02, mulJR12, j2rMul, hr01, hr02, hr12]
  simp only [triKernel, hp0_0, hp1_0, hp2_0, hp0_1, hp1_1, hp2_1, liftD0, liftD1, liftD2, liftP01, liftP02, liftP12,
    p2rAdd, p2rSc, mkP2R, d1rAdd, d1rMul, d1rSc, jsRD, hd0, hd1, hd2, Rat.cast_zero, mul_zero, add_zero, zero_mul]
  push_cast; norm_num; ring

@[inline] def evalTriJ1 (u0 u1 u2 : Ball) : J1 :=
  let a0 := d1Add (loB, zeroB) (d1Sc spanB (u0, oneB))
  let a1 := d1Add (loB, zeroB) (d1Sc spanB (u1, oneB))
  let a2 := d1Add (loB, zeroB) (d1Sc spanB (u2, oneB))
  let o0 := d1Sub (oneB, zeroB) (d1Mul a0 a0)
  let o1 := d1Sub (oneB, zeroB) (d1Mul a1 a1)
  let o2 := d1Sub (oneB, zeroB) (d1Mul a2 a2)
  let zma01 := j1Sub (lift12 a2) (j1Mul (lift10 a0) (lift11 a1))
  let zma02 := j1Sub (lift11 a1) (j1Mul (lift10 a0) (lift12 a2))
  let zma12 := j1Sub (lift10 a0) (j1Mul (lift11 a1) (lift12 a2))
  let R01 := mkJR6 (lift10 o0) (lift11 o1) zma01
  let R02 := mkJR6 (lift10 o0) (lift12 o2) zma02
  let R12 := mkJR6 (lift11 o1) (lift12 o2) zma12
  let L0 := mkLeg1D u0
  let L1 := mkLeg1D u1
  let L2 := mkLeg1D u2
  let D0 := mkJD6 o0
  let D1' := mkJD6 o1
  let D2' := mkJD6 o2
  let g0 := b1group0 L0 L1 L2 D0.p0 D1'.p0 D2'.p0
  let g1 := b1group1 R01.p1 R02.p1 R12.p1 L0 L1 L2 D0.p1 D1'.p1 D2'.p1
  let g2 := b1group2 R01.p2 R02.p2 R12.p2 L0 L1 L2 D0.p2 D1'.p2 D2'.p2
  let g3 := b1group3 R01.p3 R02.p3 R12.p3 L0 L1 L2 D0.p3 D1'.p3 D2'.p3
  let g4 := b1group4 R01.p4 R02.p4 R12.p4 L0 L1 L2 D0.p4 D1'.p4 D2'.p4
  let g5 := b1group5 R01.p5 R02.p5 R12.p5 L0 L1 L2 D0.p5 D1'.p5 D2'.p5
  let g6 := b1group6 R01.p6 R02.p6 R12.p6 L0 L1 L2 D0.p6 D1'.p6 D2'.p6
  j1Add g0 (j1Add (j1Add g1 g2) (j1Add (j1Add g3 g4) (j1Add g5 g6)))

@[inline] def evalFullH (u0 u1 u2 : Ball) : HMat :=
  let a0 := d2Add (loB, zeroB, zeroB) (d2Sc spanB (u0, oneB, zeroB))
  let a1 := d2Add (loB, zeroB, zeroB) (d2Sc spanB (u1, oneB, zeroB))
  let a2 := d2Add (loB, zeroB, zeroB) (d2Sc spanB (u2, oneB, zeroB))
  let o0 := d2Sub (oneB, zeroB, zeroB) (d2Mul a0 a0)
  let o1 := d2Sub (oneB, zeroB, zeroB) (d2Mul a1 a1)
  let o2 := d2Sub (oneB, zeroB, zeroB) (d2Mul a2 a2)
  let zma01 := j2Sub (lift22 a2) (j2Mul (lift20 a0) (lift21 a1))
  let zma02 := j2Sub (lift21 a1) (j2Mul (lift20 a0) (lift22 a2))
  let zma12 := j2Sub (lift20 a0) (j2Mul (lift21 a1) (lift22 a2))
  let R01 := mkR6_2 (lift20 o0) (lift21 o1) zma01
  let R02 := mkR6_2 (lift20 o0) (lift22 o2) zma02
  let R12 := mkR6_2 (lift21 o1) (lift22 o2) zma12
  let L0 := mkLeg2D u0
  let L1 := mkLeg2D u1
  let L2 := mkLeg2D u2
  let D0 := mkD6 o0
  let D1' := mkD6 o1
  let D2' := mkD6 o2
  let g0 := b2group0 L0 L1 L2 D0.p0 D1'.p0 D2'.p0
  let g1 := b2group1 R01.p1 R02.p1 R12.p1 L0 L1 L2 D0.p1 D1'.p1 D2'.p1
  let g2 := b2group2 R01.p2 R02.p2 R12.p2 L0 L1 L2 D0.p2 D1'.p2 D2'.p2
  let g3 := b2group3 R01.p3 R02.p3 R12.p3 L0 L1 L2 D0.p3 D1'.p3 D2'.p3
  let g4 := b2group4 R01.p4 R02.p4 R12.p4 L0 L1 L2 D0.p4 D1'.p4 D2'.p4
  let g5 := b2group5 R01.p5 R02.p5 R12.p5 L0 L1 L2 D0.p5 D1'.p5 D2'.p5
  let g6 := b2group6 R01.p6 R02.p6 R12.p6 L0 L1 L2 D0.p6 D1'.p6 D2'.p6
  hAdd g0 (hAdd (hAdd g1 g2) (hAdd (hAdd g3 g4) (hAdd g5 g6)))

noncomputable def F_j2r : J2R :=
  let R01 := mkR6R (liftD0 oR) (liftD1 oR) zma01R
  let R02 := mkR6R (liftD0 oR) (liftD2 oR) zma02R
  let R12 := mkR6R (liftD1 oR) (liftD2 oR) zma12R
  let g0 := groupR0 leg5R leg5R leg5R d0R.p0 d0R.p0 d0R.p0
  let g1 := groupR1 R01.p1 R02.p1 R12.p1 leg5R leg5R leg5R d0R.p1 d0R.p1 d0R.p1
  let g2 := groupR2 R01.p2 R02.p2 R12.p2 leg5R leg5R leg5R d0R.p2 d0R.p2 d0R.p2
  let g3 := groupR3 R01.p3 R02.p3 R12.p3 leg5R leg5R leg5R d0R.p3 d0R.p3 d0R.p3
  let g4 := groupR4 R01.p4 R02.p4 R12.p4 leg5R leg5R leg5R d0R.p4 d0R.p4 d0R.p4
  let g5 := groupR5 R01.p5 R02.p5 R12.p5 leg5R leg5R leg5R d0R.p5 d0R.p5 d0R.p5
  let g6 := groupR6 R01.p6 R02.p6 R12.p6 leg5R leg5R leg5R d0R.p6 d0R.p6 d0R.p6
  j2rAdd g0 (j2rAdd (j2rAdd g1 g2) (j2rAdd (j2rAdd g3 g4) (j2rAdd g5 g6)))

lemma hasJ2_F_j2r (c δ : ℝ × ℝ × ℝ) : HasJ2 F_j2r c δ := by
  have hz01 : HasJ2 zma01R c δ := hasJ2_sub (hasJ2_liftD2 has1D_aLinR) (hasJ2_mul (hasJ2_liftD0 has1D_aLinR) (hasJ2_liftD1 has1D_aLinR))
  have hz02 : HasJ2 zma02R c δ := hasJ2_sub (hasJ2_liftD1 has1D_aLinR) (hasJ2_mul (hasJ2_liftD0 has1D_aLinR) (hasJ2_liftD2 has1D_aLinR))
  have hz12 : HasJ2 zma12R c δ := hasJ2_sub (hasJ2_liftD0 has1D_aLinR) (hasJ2_mul (hasJ2_liftD1 has1D_aLinR) (hasJ2_liftD2 has1D_aLinR))
  have hR01 := hasJ2_mkR6R (hasJ2_liftD0 has1D_oR) (hasJ2_liftD1 has1D_oR) hz01
  have hR02 := hasJ2_mkR6R (hasJ2_liftD0 has1D_oR) (hasJ2_liftD2 has1D_oR) hz02
  have hR12 := hasJ2_mkR6R (hasJ2_liftD1 has1D_oR) (hasJ2_liftD2 has1D_oR) hz12
  have hd := has1D_mkD6R has1D_oR
  have hg0 := hasJ2_groupR0 hasLeg1D_leg5R hasLeg1D_leg5R hasLeg1D_leg5R hd.1 hd.1 hd.1 (c := c) (δ := δ)
  have hg1 := hasJ2_groupR1 hR01.1 hR02.1 hR12.1 hasLeg1D_leg5R hasLeg1D_leg5R hasLeg1D_leg5R hd.2.1 hd.2.1 hd.2.1
  have hg2 := hasJ2_groupR2 hR01.2.1 hR02.2.1 hR12.2.1 hasLeg1D_leg5R hasLeg1D_leg5R hasLeg1D_leg5R hd.2.2.1 hd.2.2.1 hd.2.2.1
  have hg3 := hasJ2_groupR3 hR01.2.2.1 hR02.2.2.1 hR12.2.2.1 hasLeg1D_leg5R hasLeg1D_leg5R hasLeg1D_leg5R hd.2.2.2.1 hd.2.2.2.1 hd.2.2.2.1
  have hg4 := hasJ2_groupR4 hR01.2.2.2.1 hR02.2.2.2.1 hR12.2.2.2.1 hasLeg1D_leg5R hasLeg1D_leg5R hasLeg1D_leg5R hd.2.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.1
  have hg5 := hasJ2_groupR5 hR01.2.2.2.2.1 hR02.2.2.2.2.1 hR12.2.2.2.2.1 hasLeg1D_leg5R hasLeg1D_leg5R hasLeg1D_leg5R hd.2.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.1
  have hg6 := hasJ2_groupR6 hR01.2.2.2.2.2 hR02.2.2.2.2.2 hR12.2.2.2.2.2 hasLeg1D_leg5R hasLeg1D_leg5R hasLeg1D_leg5R hd.2.2.2.2.2.2 hd.2.2.2.2.2.2 hd.2.2.2.2.2.2
  exact hasJ2_add hg0 (hasJ2_add (hasJ2_add hg1 hg2) (hasJ2_add (hasJ2_add hg3 hg4) (hasJ2_add hg5 hg6)))

noncomputable def certPoly (x : ℝ × ℝ × ℝ) : ℝ :=
  (((39792903 : ℚ) / 500000000) : ℝ) * triKernel 7 6 (pTerm hv0) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((20242407 : ℚ) / 1000000000) : ℝ) * triKernel 7 4 (pTerm hv1) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((3252431 : ℚ) / 1000000000) : ℝ) * triKernel 7 5 (pTerm hv2) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((83391 : ℚ) / 200000000) : ℝ) * triKernel 7 0 (pTerm hv3) (((3797737 : ℚ) / 125000000) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((54844083 : ℚ) / 500000000) : ℝ) * triKernel 7 1 (pTerm hv4) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((147609 : ℚ) / 500000000) : ℝ) * triKernel 7 1 (pTerm hv5) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((37298363 : ℚ) / 500000000) : ℝ) * triKernel 7 2 (pTerm hv6) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((68328371 : ℚ) / 500000000) : ℝ) * triKernel 7 3 (pTerm hv7) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((6409741 : ℚ) / 100000000) : ℝ) * triKernel 7 5 (pTerm hv8) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((12903219 : ℚ) / 200000000) : ℝ) * triKernel 7 1 (pTerm hv9) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((64676041 : ℚ) / 1000000000) : ℝ) * triKernel 7 2 (pTerm hv10) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((2320989 : ℚ) / 500000000) : ℝ) * triKernel 7 3 (pTerm hv11) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((303728649 : ℚ) / 1000000000) : ℝ) * triKernel 7 4 (pTerm hv12) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((49803731 : ℚ) / 1000000000) : ℝ) * triKernel 7 5 (pTerm hv13) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2) + (((23801647 : ℚ) / 1000000000) : ℝ) * triKernel 7 6 (pTerm hv14) ((0 : ℚ) : ℝ) (aLin x.1) (aLin x.2.1) (aLin x.2.2)

lemma F_j2r_v_eq (x : ℝ × ℝ × ℝ) : F_j2r.v x = certPoly x := by
  have e0 := groupR0_v_eq x
  have e1 := groupR1_v_eq x
  have e2 := groupR2_v_eq x
  have e3 := groupR3_v_eq x
  have e4 := groupR4_v_eq x
  have e5 := groupR5_v_eq x
  have e6 := groupR6_v_eq x
  change (groupR0 leg5R leg5R leg5R d0R.p0 d0R.p0 d0R.p0).v x + _ = _
  simp only [j2rAdd, e0, e1, e2, e3, e4, e5, e6, certPoly]
  ring

lemma evalTriJ1_sound {u0 u1 u2 : Ball} {x : ℝ × ℝ × ℝ}
    (hu0 : InBall u0 x.1) (hu1 : InBall u1 x.2.1) (hu2 : InBall u2 x.2.2) :
    InJ1 (evalTriJ1 u0 u1 u2) F_j2r x := by
  have ha0 : InD1 (d1Add (loB, zeroB) (d1Sc spanB (u0, oneB))) (aLinR.v x.1) (aLinR.g x.1) :=
    inD1_add ⟨loB_in, zeroB_in⟩ (inD1_sc spanB_in ⟨hu0, oneB_in⟩)
  have ha1 : InD1 (d1Add (loB, zeroB) (d1Sc spanB (u1, oneB))) (aLinR.v x.2.1) (aLinR.g x.2.1) :=
    inD1_add ⟨loB_in, zeroB_in⟩ (inD1_sc spanB_in ⟨hu1, oneB_in⟩)
  have ha2 : InD1 (d1Add (loB, zeroB) (d1Sc spanB (u2, oneB))) (aLinR.v x.2.2) (aLinR.g x.2.2) :=
    inD1_add ⟨loB_in, zeroB_in⟩ (inD1_sc spanB_in ⟨hu2, oneB_in⟩)
  have ho0 : InD1 (d1Sub (oneB, zeroB) (d1Mul _ _)) (oR.v x.1) (oR.g x.1) :=
    inD1_sub ⟨oneB_in, zeroB_in⟩ (inD1_mul ha0 ha0)
  have ho1 : InD1 (d1Sub (oneB, zeroB) (d1Mul _ _)) (oR.v x.2.1) (oR.g x.2.1) :=
    inD1_sub ⟨oneB_in, zeroB_in⟩ (inD1_mul ha1 ha1)
  have ho2 : InD1 (d1Sub (oneB, zeroB) (d1Mul _ _)) (oR.v x.2.2) (oR.g x.2.2) :=
    inD1_sub ⟨oneB_in, zeroB_in⟩ (inD1_mul ha2 ha2)
  have hz01 : InJ1 _ zma01R x := inJ1_sub (inJ1_lift12 ha2) (inJ1_mul (inJ1_lift10 ha0) (inJ1_lift11 ha1))
  have hz02 : InJ1 _ zma02R x := inJ1_sub (inJ1_lift11 ha1) (inJ1_mul (inJ1_lift10 ha0) (inJ1_lift12 ha2))
  have hz12 : InJ1 _ zma12R x := inJ1_sub (inJ1_lift10 ha0) (inJ1_mul (inJ1_lift11 ha1) (inJ1_lift12 ha2))
  have hR01 := inJ1_mkJR6 (inJ1_lift10 ho0) (inJ1_lift11 ho1) hz01
  have hR02 := inJ1_mkJR6 (inJ1_lift10 ho0) (inJ1_lift12 ho2) hz02
  have hR12 := inJ1_mkJR6 (inJ1_lift11 ho1) (inJ1_lift12 ho2) hz12
  have hL0 := inLeg1_mkLeg1D hu0
  have hL1 := inLeg1_mkLeg1D hu1
  have hL2 := inLeg1_mkLeg1D hu2
  have hD0 := @inD1_mkJD6 _ oR x.1 ho0
  have hD1 := @inD1_mkJD6 _ oR x.2.1 ho1
  have hD2 := @inD1_mkJD6 _ oR x.2.2 ho2
  have hg0 := inJ1_b1group0 hL0 hL1 hL2 hD0.1 hD1.1 hD2.1
  have hg1 := inJ1_b1group1 hR01.1 hR02.1 hR12.1 hL0 hL1 hL2 hD0.2.1 hD1.2.1 hD2.2.1
  have hg2 := inJ1_b1group2 hR01.2.1 hR02.2.1 hR12.2.1 hL0 hL1 hL2 hD0.2.2.1 hD1.2.2.1 hD2.2.2.1
  have hg3 := inJ1_b1group3 hR01.2.2.1 hR02.2.2.1 hR12.2.2.1 hL0 hL1 hL2 hD0.2.2.2.1 hD1.2.2.2.1 hD2.2.2.2.1
  have hg4 := inJ1_b1group4 hR01.2.2.2.1 hR02.2.2.2.1 hR12.2.2.2.1 hL0 hL1 hL2 hD0.2.2.2.2.1 hD1.2.2.2.2.1 hD2.2.2.2.2.1
  have hg5 := inJ1_b1group5 hR01.2.2.2.2.1 hR02.2.2.2.2.1 hR12.2.2.2.2.1 hL0 hL1 hL2 hD0.2.2.2.2.2.1 hD1.2.2.2.2.2.1 hD2.2.2.2.2.2.1
  have hg6 := inJ1_b1group6 hR01.2.2.2.2.2 hR02.2.2.2.2.2 hR12.2.2.2.2.2 hL0 hL1 hL2 hD0.2.2.2.2.2.2 hD1.2.2.2.2.2.2 hD2.2.2.2.2.2.2
  exact inJ1_add hg0 (inJ1_add (inJ1_add hg1 hg2) (inJ1_add (inJ1_add hg3 hg4) (inJ1_add hg5 hg6)))

lemma evalFullH_sound {u0 u1 u2 : Ball} {x : ℝ × ℝ × ℝ}
    (hu0 : InBall u0 x.1) (hu1 : InBall u1 x.2.1) (hu2 : InBall u2 x.2.2) :
    InHMat (evalFullH u0 u1 u2) F_j2r x := by
  have ha0 : InD2 (d2Add (loB, zeroB, zeroB) (d2Sc spanB (u0, oneB, zeroB))) (aLinR.v x.1) (aLinR.g x.1) (aLinR.h x.1) :=
    inD2_add ⟨loB_in, zeroB_in, zeroB_in⟩ (inD2_sc spanB_in ⟨hu0, oneB_in, zeroB_in⟩)
  have ha1 : InD2 (d2Add (loB, zeroB, zeroB) (d2Sc spanB (u1, oneB, zeroB))) (aLinR.v x.2.1) (aLinR.g x.2.1) (aLinR.h x.2.1) :=
    inD2_add ⟨loB_in, zeroB_in, zeroB_in⟩ (inD2_sc spanB_in ⟨hu1, oneB_in, zeroB_in⟩)
  have ha2 : InD2 (d2Add (loB, zeroB, zeroB) (d2Sc spanB (u2, oneB, zeroB))) (aLinR.v x.2.2) (aLinR.g x.2.2) (aLinR.h x.2.2) :=
    inD2_add ⟨loB_in, zeroB_in, zeroB_in⟩ (inD2_sc spanB_in ⟨hu2, oneB_in, zeroB_in⟩)
  have ho0 : InD2 (d2Sub (oneB, zeroB, zeroB) (d2Mul _ _)) (oR.v x.1) (oR.g x.1) (oR.h x.1) :=
    inD2_sub ⟨oneB_in, zeroB_in, zeroB_in⟩ (inD2_mul ha0 ha0)
  have ho1 : InD2 (d2Sub (oneB, zeroB, zeroB) (d2Mul _ _)) (oR.v x.2.1) (oR.g x.2.1) (oR.h x.2.1) :=
    inD2_sub ⟨oneB_in, zeroB_in, zeroB_in⟩ (inD2_mul ha1 ha1)
  have ho2 : InD2 (d2Sub (oneB, zeroB, zeroB) (d2Mul _ _)) (oR.v x.2.2) (oR.g x.2.2) (oR.h x.2.2) :=
    inD2_sub ⟨oneB_in, zeroB_in, zeroB_in⟩ (inD2_mul ha2 ha2)
  have hz01 : InJ2 _ zma01R x := inJ2_sub (inJ2_lift22 ha2) (inJ2_mul (inJ2_lift20 ha0) (inJ2_lift21 ha1))
  have hz02 : InJ2 _ zma02R x := inJ2_sub (inJ2_lift21 ha1) (inJ2_mul (inJ2_lift20 ha0) (inJ2_lift22 ha2))
  have hz12 : InJ2 _ zma12R x := inJ2_sub (inJ2_lift20 ha0) (inJ2_mul (inJ2_lift21 ha1) (inJ2_lift22 ha2))
  have hR01 := inJ2_mkR6_2 (inJ2_lift20 ho0) (inJ2_lift21 ho1) hz01
  have hR02 := inJ2_mkR6_2 (inJ2_lift20 ho0) (inJ2_lift22 ho2) hz02
  have hR12 := inJ2_mkR6_2 (inJ2_lift21 ho1) (inJ2_lift22 ho2) hz12
  have hL0 := inLeg2_mkLeg2D hu0
  have hL1 := inLeg2_mkLeg2D hu1
  have hL2 := inLeg2_mkLeg2D hu2
  have hD0 := @inD2_mkD6 _ oR x.1 ho0
  have hD1 := @inD2_mkD6 _ oR x.2.1 ho1
  have hD2 := @inD2_mkD6 _ oR x.2.2 ho2
  have hg0 := inHMat_b2group0 hL0 hL1 hL2 hD0.1 hD1.1 hD2.1
  have hg1 := inHMat_b2group1 hR01.1 hR02.1 hR12.1 hL0 hL1 hL2 hD0.2.1 hD1.2.1 hD2.2.1
  have hg2 := inHMat_b2group2 hR01.2.1 hR02.2.1 hR12.2.1 hL0 hL1 hL2 hD0.2.2.1 hD1.2.2.1 hD2.2.2.1
  have hg3 := inHMat_b2group3 hR01.2.2.1 hR02.2.2.1 hR12.2.2.1 hL0 hL1 hL2 hD0.2.2.2.1 hD1.2.2.2.1 hD2.2.2.2.1
  have hg4 := inHMat_b2group4 hR01.2.2.2.1 hR02.2.2.2.1 hR12.2.2.2.1 hL0 hL1 hL2 hD0.2.2.2.2.1 hD1.2.2.2.2.1 hD2.2.2.2.2.1
  have hg5 := inHMat_b2group5 hR01.2.2.2.2.1 hR02.2.2.2.2.1 hR12.2.2.2.2.1 hL0 hL1 hL2 hD0.2.2.2.2.2.1 hD1.2.2.2.2.2.1 hD2.2.2.2.2.2.1
  have hg6 := inHMat_b2group6 hR01.2.2.2.2.2 hR02.2.2.2.2.2 hR12.2.2.2.2.2 hL0 hL1 hL2 hD0.2.2.2.2.2.2 hD1.2.2.2.2.2.2 hD2.2.2.2.2.2.2
  exact inHMat_add hg0 (inHMat_add (inHMat_add hg1 hg2) (inHMat_add (inHMat_add hg3 hg4) (inHMat_add hg5 hg6)))

end Sphere.Work.M633
