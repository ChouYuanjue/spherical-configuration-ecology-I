import SphereWork.M550.Sep

/-!
# M550：三处曲线点的探针边集

左端（`a > b = e > h`）用对内弦 `{0,4}`、`{1,5} ∪ {3,7}`、`{2,6}` 与四条远端弦；
中点（`a > b > e > h`）用四条对内弦、两组远端弦 `{0,7},{3,4}` 与 `{0,1},{4,5}`，
以及负号跨环组中最大的 `{2,7},{3,6}`；右端（`a = b > e = h`）用两组对内弦、
远端弦 `{0,1},{4,5}` 与 `{2,7},{3,6}`。每个边集在对应曲线点上对内积饱和。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M550
open Sphere Sphere.Tasks

/-! ## 边集 -/

def sA04 : Finset (Fin 8 × Fin 8) := {(0, 4)}
def sA15 : Finset (Fin 8 × Fin 8) := {(1, 5)}
def sA26 : Finset (Fin 8 × Fin 8) := {(2, 6)}
def sA37 : Finset (Fin 8 × Fin 8) := {(3, 7)}
def sF1 : Finset (Fin 8 × Fin 8) := {(0, 1), (4, 5)}
def sF2 : Finset (Fin 8 × Fin 8) := {(0, 7), (3, 4)}
def sN : Finset (Fin 8 × Fin 8) := {(2, 7), (3, 6)}
def sF : Finset (Fin 8 × Fin 8) := {(0, 1), (4, 5), (0, 7), (3, 4)}
def sA1537 : Finset (Fin 8 × Fin 8) := {(1, 5), (3, 7)}
def sA0415 : Finset (Fin 8 × Fin 8) := {(0, 4), (1, 5)}
def sA2637 : Finset (Fin 8 × Fin 8) := {(2, 6), (3, 7)}

def leftS : Fin 4 → Finset (Fin 8 × Fin 8) := ![sA04, sA1537, sA26, sF]
def midS : Fin 7 → Finset (Fin 8 × Fin 8) := ![sA04, sA15, sA26, sA37, sF2, sF1, sN]
def rightS : Fin 4 → Finset (Fin 8 × Fin 8) := ![sA0415, sA2637, sF1, sN]

theorem leftS_lt : ∀ m, ∀ p ∈ leftS m, p.1 < p.2 := by decide
theorem midS_lt : ∀ m, ∀ p ∈ midS m, p.1 < p.2 := by decide
theorem rightS_lt : ∀ m, ∀ p ∈ rightS m, p.1 < p.2 := by decide

/-! ## 饱和 -/

theorem sat_of_tab {a b h e c s t : ℝ} (hG : Good a b h e c s) {S : Finset (Fin 8 × Fin 8)}
    (h1 : ∀ p ∈ S, tab a b h e c s p.1 p.2 = t)
    (h2 : ∀ i j : Fin 8, i < j → tab a b h e c s i j = t → (i, j) ∈ S) :
    Sat (ring8 a b h e c s) S := by
  intro p hp i j hij hv
  rw [hG.ip, hG.ip, h1 p hp] at hv
  exact h2 i j hij hv

set_option hygiene false in
/-- 逐对检验内积不等于给定值。 -/
macro "pairs" : tactic => `(tactic| (
  intro i j hij hv
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact absurd hij (by decide)
  | decide
  | (simp only [tab] at hv; simp at hv; linarith)))

section sat
variable {a b h e c s M : ℝ}

/-- 数值界给出的分段与几个乘积。 -/
theorem Rel.bands (hR : Rel a b h e c s M) :
    0 < M ∧ -0.62 < 2 * a ^ 2 - 1 ∧ 2 * a ^ 2 - 1 < -1 / 3 ∧ -0.62 < 2 * b ^ 2 - 1 ∧
      2 * b ^ 2 - 1 < -1 / 3 ∧ -0.62 < 2 * h ^ 2 - 1 ∧ 2 * h ^ 2 - 1 < -1 / 3 ∧
      -0.62 < 2 * e ^ 2 - 1 ∧ 2 * e ^ 2 - 1 < -1 / 3 := by
  have hG := hR.good
  have := hG.la; have := hG.lb; have := hG.lh; have := hG.le
  have := hG.ua; have := hG.ub; have := hG.uh; have := hG.ue
  refine ⟨hG.M_pos hR.ah, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

theorem sq_lt_sq_of {x y : ℝ} (hx : 0 < x) (h : x < y) : x ^ 2 < y ^ 2 := by nlinarith


set_option hygiene false in
/-- 数值界的各条不等式放入上下文。 -/
macro "bandfacts" : tactic => `(tactic| (
  obtain ⟨hM, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hR.bands
  have q1 := hR.good.q1; have q2 := hR.good.q2; have q3 := hR.good.q3; have q4 := hR.good.q4
  have m1 := hR.good.m1; have m2 := hR.good.m2; have m3 := hR.good.m3; have m4 := hR.good.m4
  have hah := hR.ah; have hbe := hR.be; have hec := hR.hec; have hbs := hR.hbs
  have pa := hR.good.pa; have pb := hR.good.pb; have ph := hR.good.ph; have pe := hR.good.pe))

/-! ## 对内弦 -/

theorem sat_A04 (hR : Rel a b h e c s M) (h1 : b ^ 2 < a ^ 2) (h2 : e ^ 2 < a ^ 2)
    (h3 : h ^ 2 < a ^ 2) : Sat (ring8 a b h e c s) sA04 := by
  bandfacts
  refine sat_of_tab hR.good (t := 2 * a ^ 2 - 1) ?_ ?_
  · intro p hp; simp only [sA04, Finset.mem_singleton] at hp; subst hp; simp [tab]
  · pairs

theorem sat_A15 (hR : Rel a b h e c s M) (h1 : b ^ 2 < a ^ 2) (h2 : e ^ 2 < b ^ 2)
    (h3 : h ^ 2 < b ^ 2) : Sat (ring8 a b h e c s) sA15 := by
  bandfacts
  refine sat_of_tab hR.good (t := 2 * b ^ 2 - 1) ?_ ?_
  · intro p hp; simp only [sA15, Finset.mem_singleton] at hp; subst hp; simp [tab]
  · pairs

theorem sat_A26 (hR : Rel a b h e c s M) (h1 : h ^ 2 < a ^ 2) (h2 : h ^ 2 < b ^ 2)
    (h3 : h ^ 2 < e ^ 2) : Sat (ring8 a b h e c s) sA26 := by
  bandfacts
  refine sat_of_tab hR.good (t := 2 * h ^ 2 - 1) ?_ ?_
  · intro p hp; simp only [sA26, Finset.mem_singleton] at hp; subst hp; simp [tab]
  · pairs

theorem sat_A37 (hR : Rel a b h e c s M) (h1 : e ^ 2 < a ^ 2) (h2 : e ^ 2 < b ^ 2)
    (h3 : h ^ 2 < e ^ 2) : Sat (ring8 a b h e c s) sA37 := by
  bandfacts
  refine sat_of_tab hR.good (t := 2 * e ^ 2 - 1) ?_ ?_
  · intro p hp; simp only [sA37, Finset.mem_singleton] at hp; subst hp; simp [tab]
  · pairs

theorem sat_A1537 (hR : Rel a b h e c s M) (h0 : e ^ 2 = b ^ 2) (h1 : b ^ 2 < a ^ 2)
    (h3 : h ^ 2 < b ^ 2) : Sat (ring8 a b h e c s) sA1537 := by
  bandfacts
  refine sat_of_tab hR.good (t := 2 * b ^ 2 - 1) ?_ ?_
  · intro p hp
    simp only [sA1537, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [tab, h0]
  · pairs

theorem sat_A0415 (hR : Rel a b h e c s M) (h0 : b ^ 2 = a ^ 2) (h1 : h ^ 2 < a ^ 2)
    (h2 : e ^ 2 < a ^ 2) : Sat (ring8 a b h e c s) sA0415 := by
  bandfacts
  refine sat_of_tab hR.good (t := 2 * a ^ 2 - 1) ?_ ?_
  · intro p hp
    simp only [sA0415, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [tab, h0]
  · pairs

theorem sat_A2637 (hR : Rel a b h e c s M) (h0 : h ^ 2 = e ^ 2) (h1 : h ^ 2 < a ^ 2)
    (h2 : h ^ 2 < b ^ 2) : Sat (ring8 a b h e c s) sA2637 := by
  bandfacts
  refine sat_of_tab hR.good (t := 2 * h ^ 2 - 1) ?_ ?_
  · intro p hp
    simp only [sA2637, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [tab, h0]
  · pairs

/-! ## 远端弦与负号组 -/

theorem sat_F (hR : Rel a b h e c s M) (h0 : Qp a e s = Qp a b c) (h1 : Qp a b c < M) :
    Sat (ring8 a b h e c s) sF := by
  bandfacts
  refine sat_of_tab hR.good (t := Qp a b c) ?_ ?_
  · intro p hp
    simp only [sF, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [tab, h0]
  · pairs

theorem sat_F1 (hR : Rel a b h e c s M) (h1 : Qp a b c < M) (h2 : Qp a b c < Qp a e s) :
    Sat (ring8 a b h e c s) sF1 := by
  bandfacts
  refine sat_of_tab hR.good (t := Qp a b c) ?_ ?_
  · intro p hp
    simp only [sF1, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [tab]
  · pairs

theorem sat_F2 (hR : Rel a b h e c s M) (h1 : Qp a e s < M) (h2 : Qp a b c < Qp a e s) :
    Sat (ring8 a b h e c s) sF2 := by
  bandfacts
  refine sat_of_tab hR.good (t := Qp a e s) ?_ ?_
  · intro p hp
    simp only [sF2, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [tab]
  · pairs

theorem sat_N (hR : Rel a b h e c s M) (h1 : Qm h b s < Qm h e c) (h2 : Qm a b c < Qm h e c)
    (h3 : Qm a e s < Qm h e c) : Sat (ring8 a b h e c s) sN := by
  bandfacts
  refine sat_of_tab hR.good (t := Qm h e c) ?_ ?_
  · intro p hp
    simp only [sN, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [tab]
  · pairs

/-! ## 三处曲线点 -/

theorem Rel.lt_one (hR : Rel a b h e c s M) :
    a ^ 2 < 1 ∧ b ^ 2 < 1 ∧ h ^ 2 < 1 ∧ e ^ 2 < 1 := by
  have hG := hR.good
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hG.ua]
  · linarith [hG.ub]
  · linarith [hG.uh]
  · linarith [hG.ue]

theorem left_sat (hR : Rel a b h e c s M) (h1 : b < a) (h2 : e = b) (h3 : h < b) :
    ∀ m, Sat (ring8 a b h e c s) (leftS m) := by
  have hG := hR.good
  obtain ⟨ua, ub, uh, ue⟩ := hR.lt_one
  have hcs : c = s := by
    have e1 := hR.hc; have e2 := hR.hs
    rw [h2] at e1
    have : R h * R b * c = R h * R b * s := by rw [e1, e2]
    exact mul_left_cancel₀ (mul_pos hG.Rh hG.Rb).ne' this
  have hab2 := sq_lt_sq_of hG.pb h1
  have hhb2 := sq_lt_sq_of hG.ph h3
  have heb2 : e ^ 2 = b ^ 2 := by rw [h2]
  have hFe : Qp a e s = Qp a b c := by rw [h2, hcs]
  have hlt : h * e < M := by
    rw [← hR.be, h2]; exact mul_lt_mul_of_pos_right h3 hG.pb
  have hF : Qp a b c < M :=
    far_lt hG.pa hG.ph hG.pb hG.pe ua uh ub ue hR.ah hR.be hR.hec hlt
  intro m
  fin_cases m
  · exact sat_A04 hR hab2 (by rw [heb2]; exact hab2) (hhb2.trans hab2)
  · exact sat_A1537 hR heb2 hab2 hhb2
  · exact sat_A26 hR (hhb2.trans hab2) hhb2 (by rw [heb2]; exact hhb2)
  · exact sat_F hR hFe hF

theorem mid_sat (hR : Rel a b h e c s M) (h1 : b < a) (h2 : e < b) (h3 : h < e)
    (hB4 : 0 < B4 a b h e M) (hB5 : 0 < B5 a b h e M) :
    ∀ m, Sat (ring8 a b h e c s) (midS m) := by
  have hG := hR.good
  obtain ⟨ua, ub, uh, ue⟩ := hR.lt_one
  have pa := hG.pa; have pb := hG.pb; have ph := hG.ph; have pe := hG.pe
  have hab2 := sq_lt_sq_of pb h1
  have heb2 := sq_lt_sq_of pe h2
  have hhe2 := sq_lt_sq_of ph h3
  have hlt1 : h * e < M := by
    rw [← hR.be]; exact mul_lt_mul_of_pos_right (h3.trans h2) pe
  have hlt2 : h * b < M := by
    rw [← hR.ah, mul_comm a h]; exact mul_lt_mul_of_pos_left h1 ph
  have hF1 : Qp a b c < M := far_lt pa ph pb pe ua uh ub ue hR.ah hR.be hR.hec hlt1
  have hF2 : Qp a e s < M :=
    far_lt pa ph pe pb ua uh ue ub hR.ah (by rw [mul_comm]; exact hR.be) hR.hbs hlt2
  have hF12 : Qp a b c < Qp a e s := far_diff hR h2
  have hN1 : Qm h b s < Qm h e c := by
    have := qm_hbs hR
    have : 0 < 2 * h * (b - e) := mul_pos (mul_pos two_pos ph) (by linarith)
    linarith
  have hD4 : h * e < a * b := by nlinarith [mul_pos pa pb]
  have hN4 : Qm a b c < Qm h e c := qm_abc hR hD4 hB4
  have hD5 : h * b ≤ a * e := by
    have hp : a * e * (h * b) = M * M := by
      calc a * e * (h * b) = (a * h) * (b * e) := by ring
        _ = M * M := by rw [hR.ah, hR.be]
    have hM := hG.M_pos hR.ah
    nlinarith [mul_pos ph pb]
  have hN5 : Qm a e s < Qm h e c := qm_aes hR hD5 h2 hB5
  intro m
  fin_cases m
  · exact sat_A04 hR hab2 (heb2.trans hab2) ((hhe2.trans heb2).trans hab2)
  · exact sat_A15 hR hab2 heb2 (hhe2.trans heb2)
  · exact sat_A26 hR ((hhe2.trans heb2).trans hab2) (hhe2.trans heb2) hhe2
  · exact sat_A37 hR (heb2.trans hab2) heb2 hhe2
  · exact sat_F2 hR hF2 hF12
  · exact sat_F1 hR hF1 hF12
  · exact sat_N hR hN1 hN4 hN5

theorem right_sat (hR : Rel a b h e c s M) (h1 : b = a) (h2 : e < b) (h3 : h = e)
    (hB4 : 0 < B4 a b h e M) (hB5 : 0 < B5 a b h e M) :
    ∀ m, Sat (ring8 a b h e c s) (rightS m) := by
  have hG := hR.good
  obtain ⟨ua, ub, uh, ue⟩ := hR.lt_one
  have pa := hG.pa; have pb := hG.pb; have ph := hG.ph; have pe := hG.pe
  have hab2 : b ^ 2 = a ^ 2 := by rw [h1]
  have hhe2 : h ^ 2 = e ^ 2 := by rw [h3]
  have heb2 := sq_lt_sq_of pe h2
  have hlt1 : h * e < M := by
    rw [← hR.be, h3]; exact mul_lt_mul_of_pos_right h2 pe
  have heq2 : h * b = M := by rw [← hR.ah, h1, mul_comm]
  have hF1 : Qp a b c < M := far_lt pa ph pb pe ua uh ub ue hR.ah hR.be hR.hec hlt1
  have hF2 : Qp a e s = M :=
    far_eq pa ph pe pb ua uh ue ub hR.ah (by rw [mul_comm]; exact hR.be) hR.hbs heq2
  have hN1 : Qm h b s < Qm h e c := by
    have := qm_hbs hR
    have : 0 < 2 * h * (b - e) := mul_pos (mul_pos two_pos ph) (by linarith)
    linarith
  have hD4 : h * e < a * b := by rw [h3, ← h1]; nlinarith
  have hN4 : Qm a b c < Qm h e c := qm_abc hR hD4 hB4
  have hD5 : h * b ≤ a * e := by rw [h3, h1, mul_comm]
  have hN5 : Qm a e s < Qm h e c := qm_aes hR hD5 h2 hB5
  intro m
  fin_cases m
  · exact sat_A0415 hR hab2 (by rw [hhe2, ← hab2]; exact heb2) (by rw [← hab2]; exact heb2)
  · exact sat_A2637 hR hhe2 (by rw [hhe2, ← hab2]; exact heb2) (by rw [hhe2]; exact heb2)
  · exact sat_F1 hR hF1 (by rw [hF2]; exact hF1)
  · exact sat_N hR hN1 hN4 hN5

end sat

end Sphere.Work.M550
