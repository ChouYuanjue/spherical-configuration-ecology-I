import SphereTasks.Part5

namespace Sphere.Proofs
open Sphere.Tasks

private theorem concave_origin (ℓ a b P Q : ℝ) (ha : a < 0) (hb : 0 < b)
    (hl : 0 < ℓ+a) (hP : P ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ squareCost ℓ a b P Q ∧ (squareCost ℓ a b P Q = 0 → P = 0 ∧ Q = 0) := by
  obtain ⟨hP0,hP1⟩ := hP
  obtain ⟨hQ0,hQ1⟩ := hQ
  have h1 : 0 ≤ P*(1-P) := mul_nonneg hP0 (by linarith)
  have h2 : 0 ≤ Q*(1-Q) := mul_nonneg hQ0 (by linarith)
  have h3 : 0 ≤ P*Q := mul_nonneg hP0 hQ0
  have h4 : 0 ≤ -a*(P*(1-P)+Q*(1-Q)) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ b*(P*Q) := mul_nonneg hb.le h3
  have h6 : 0 ≤ (ℓ+a)*(P+Q) := mul_nonneg hl.le (by linarith)
  have heq : squareCost ℓ a b P Q = (ℓ+a)*(P+Q) + b*(P*Q) - a*(P*(1-P)+Q*(1-Q)) := by unfold squareCost; ring
  constructor
  · linarith
  · intro h
    have hp : (ℓ+a)*(P+Q) = 0 := by linarith
    have hz : P+Q = 0 := (mul_eq_zero.mp hp).resolve_left (ne_of_gt hl)
    constructor <;> linarith

private theorem concave_one (ℓ a b P Q : ℝ) (ha : a < 0) (hb : 0 < b)
    (hl : ℓ+a+b < 0) (hP : P ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1) :
    squareCost ℓ a b 1 1 ≤ squareCost ℓ a b P Q ∧
      (squareCost ℓ a b P Q = squareCost ℓ a b 1 1 → P = 1 ∧ Q = 1) := by
  obtain ⟨hP0,hP1⟩ := hP
  obtain ⟨hQ0,hQ1⟩ := hQ
  have h1 : 0 ≤ P*(1-P) := mul_nonneg hP0 (by linarith)
  have h2 : 0 ≤ Q*(1-Q) := mul_nonneg hQ0 (by linarith)
  have h3 : 0 ≤ (1-P)*(1-Q) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ -a*(P*(1-P)+Q*(1-Q)) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ b*((1-P)*(1-Q)) := mul_nonneg hb.le h3
  have h6 : 0 ≤ -(ℓ+a+b)*(2-P-Q) := mul_nonneg (by linarith) (by linarith)
  have heq : squareCost ℓ a b P Q - squareCost ℓ a b 1 1 =
      -(ℓ+a+b)*(2-P-Q) + b*((1-P)*(1-Q)) - a*(P*(1-P)+Q*(1-Q)) := by unfold squareCost; ring
  constructor
  · linarith
  · intro h
    have hp : -(ℓ+a+b)*(2-P-Q) = 0 := by linarith
    have hz : 2-P-Q = 0 := (mul_eq_zero.mp hp).resolve_left (by linarith)
    constructor <;> linarith

private theorem concave_edge (ℓ a b P Q : ℝ) (ha : a < 0) (hl : ℓ+a < 0) (hr : 0 < ℓ+a+b)
    (hP : P ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1) :
    squareCost ℓ a b 1 0 ≤ squareCost ℓ a b P Q ∧
      (squareCost ℓ a b P Q = squareCost ℓ a b 1 0 → (P = 1 ∧ Q = 0) ∨ (P = 0 ∧ Q = 1)) := by
  obtain ⟨hP0,hP1⟩ := hP
  obtain ⟨hQ0,hQ1⟩ := hQ
  have h1 : 0 ≤ P*(1-P) := mul_nonneg hP0 (by linarith)
  have h2 : 0 ≤ Q*(1-Q) := mul_nonneg hQ0 (by linarith)
  have h3 : 0 ≤ P*Q := mul_nonneg hP0 hQ0
  have h4 : 0 ≤ (1-P)*(1-Q) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ -a*(P*(1-P)+Q*(1-Q)) := mul_nonneg (by linarith) (by linarith)
  have h6 : 0 ≤ (ℓ+a+b)*(P*Q) := mul_nonneg hr.le h3
  have h7 : 0 ≤ -(ℓ+a)*((1-P)*(1-Q)) := mul_nonneg (by linarith) h4
  have heq : squareCost ℓ a b P Q - squareCost ℓ a b 1 0 =
      -(ℓ+a)*((1-P)*(1-Q)) + (ℓ+a+b)*(P*Q) - a*(P*(1-P)+Q*(1-Q)) := by unfold squareCost; ring
  constructor
  · linarith
  · intro h
    have hp : (ℓ+a+b)*(P*Q) = 0 := by linarith
    have hq : -(ℓ+a)*((1-P)*(1-Q)) = 0 := by linarith
    have hpq : P*Q = 0 := (mul_eq_zero.mp hp).resolve_left (ne_of_gt hr)
    have hcomp : (1-P)*(1-Q) = 0 := (mul_eq_zero.mp hq).resolve_left (by linarith)
    rcases mul_eq_zero.mp hpq with hP | hQ <;> rcases mul_eq_zero.mp hcomp with hPc | hQc <;> simp_all <;> linarith

private theorem positive_origin (ℓ a b P Q : ℝ) (ha : 0 < a) (hb : 0 < b) (hl : 0 < ℓ)
    (hP : P ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ squareCost ℓ a b P Q ∧ (squareCost ℓ a b P Q = 0 → P = 0 ∧ Q = 0) := by
  obtain ⟨hP0,hP1⟩ := hP
  obtain ⟨hQ0,hQ1⟩ := hQ
  have h1 : 0 ≤ a*(P^2+Q^2) := mul_nonneg ha.le (by positivity)
  have h2 : 0 ≤ b*(P*Q) := mul_nonneg hb.le (mul_nonneg hP0 hQ0)
  have h3 : 0 ≤ ℓ*(P+Q) := mul_nonneg hl.le (by linarith)
  unfold squareCost
  constructor
  · linarith
  · intro h
    have hp : ℓ*(P+Q) = 0 := by linarith
    have hz := (mul_eq_zero.mp hp).resolve_left (ne_of_gt hl)
    constructor <;> linarith

private theorem positive_axis (ℓ a b r P Q : ℝ) (ha : 0 < a) (hab : 2*a < b)
    (hr : ℓ = -2*a*r) (hP : P ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1) :
    squareCost ℓ a b r 0 ≤ squareCost ℓ a b P Q ∧
      (squareCost ℓ a b P Q = squareCost ℓ a b r 0 → (P = r ∧ Q = 0) ∨ (P = 0 ∧ Q = r)) := by
  have h1 : 0 ≤ a*(P+Q-r)^2 := mul_nonneg ha.le (sq_nonneg _)
  have h2 : 0 ≤ (b-2*a)*(P*Q) := mul_nonneg (by linarith) (mul_nonneg hP.1 hQ.1)
  have heq : squareCost ℓ a b P Q - squareCost ℓ a b r 0 =
      a*(P+Q-r)^2 + (b-2*a)*(P*Q) := by rw [hr]; unfold squareCost; ring
  constructor
  · linarith
  · intro h
    have he1 : a*(P+Q-r)^2 = 0 := by linarith
    have he2 : (b-2*a)*(P*Q) = 0 := by linarith
    have hs : P+Q-r = 0 := by
      have hh := (mul_eq_zero.mp he1).resolve_left (ne_of_gt ha)
      nlinarith
    have hpq : P*Q = 0 := (mul_eq_zero.mp he2).resolve_left (by linarith)
    rcases mul_eq_zero.mp hpq with hp | hq
    · right; constructor <;> linarith
    · left; constructor <;> linarith

private theorem positive_corner (ℓ a b P Q : ℝ) (ha : 0 < a) (hl : ℓ+2*a < 0) (hr : 0 < ℓ+b)
    (hP : P ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1) :
    squareCost ℓ a b 1 0 ≤ squareCost ℓ a b P Q ∧
      (squareCost ℓ a b P Q = squareCost ℓ a b 1 0 → (P = 1 ∧ Q = 0) ∨ (P = 0 ∧ Q = 1)) := by
  have h1 : 0 ≤ a*(P+Q-1)^2 := mul_nonneg ha.le (sq_nonneg _)
  have h2 : 0 ≤ -(ℓ+2*a)*((1-P)*(1-Q)) := mul_nonneg (by linarith) (mul_nonneg (by linarith [hP.2]) (by linarith [hQ.2]))
  have h3 : 0 ≤ (ℓ+b)*(P*Q) := mul_nonneg hr.le (mul_nonneg hP.1 hQ.1)
  have heq : squareCost ℓ a b P Q - squareCost ℓ a b 1 0 =
      a*(P+Q-1)^2 - (ℓ+2*a)*((1-P)*(1-Q)) + (ℓ+b)*(P*Q) := by unfold squareCost; ring
  constructor
  · linarith
  · intro h
    have hp : (ℓ+b)*(P*Q) = 0 := by linarith
    have hq : -(ℓ+2*a)*((1-P)*(1-Q)) = 0 := by linarith
    have hpq : P*Q = 0 := (mul_eq_zero.mp hp).resolve_left (ne_of_gt hr)
    have hcomp : (1-P)*(1-Q) = 0 := (mul_eq_zero.mp hq).resolve_left (by linarith)
    rcases mul_eq_zero.mp hpq with hP | hQ <;> rcases mul_eq_zero.mp hcomp with hPc | hQc <;> simp_all <;> linarith

private theorem diagonal_min (ℓ a b r P Q : ℝ) (ha : 0 < 2*a+b) (hb : 0 < 2*a-b)
    (hlin : 0 ≤ (ℓ+(2*a+b)*r)*(P+Q-2*r)) :
    squareCost ℓ a b r r ≤ squareCost ℓ a b P Q ∧
      (squareCost ℓ a b P Q = squareCost ℓ a b r r → P = r ∧ Q = r) := by
  have h1 : 0 ≤ ((2*a+b)/4)*(P+Q-2*r)^2 := mul_nonneg (by positivity) (sq_nonneg _)
  have h2 : 0 ≤ ((2*a-b)/4)*(P-Q)^2 := mul_nonneg (by positivity) (sq_nonneg _)
  have heq : squareCost ℓ a b P Q - squareCost ℓ a b r r =
      ((2*a+b)/4)*(P+Q-2*r)^2 + ((2*a-b)/4)*(P-Q)^2 + (ℓ+(2*a+b)*r)*(P+Q-2*r) := by unfold squareCost; ring
  constructor
  · linarith
  · intro h
    have he1 : ((2*a+b)/4)*(P+Q-2*r)^2 = 0 := by linarith
    have he2 : ((2*a-b)/4)*(P-Q)^2 = 0 := by linarith
    have hs : P+Q-2*r = 0 := by
      have hh := (mul_eq_zero.mp he1).resolve_left (by positivity)
      nlinarith
    have hd : P-Q = 0 := by
      have hh := (mul_eq_zero.mp he2).resolve_left (by positivity)
      nlinarith
    constructor <;> linarith

private theorem complement_cost (ℓ a b P Q : ℝ) :
    squareCost ℓ a b (1-P) (1-Q) = squareCost ℓ a b 1 1 + squareCost (-ℓ-2*a-b) a b P Q := by
  unfold squareCost
  ring

private theorem complement_axis (ℓ a b r P Q : ℝ) (ha : 0 < a) (hab : 2*a < b)
    (hr : -ℓ-2*a-b = -2*a*r) (hP : P ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1) :
    squareCost ℓ a b 1 (1-r) ≤ squareCost ℓ a b P Q ∧
      (squareCost ℓ a b P Q = squareCost ℓ a b 1 (1-r) →
        (P = 1 ∧ Q = 1-r) ∨ (P = 1-r ∧ Q = 1)) := by
  have hp' : 1-P ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hP.2], by linarith [hP.1]⟩
  have hq' : 1-Q ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hQ.2], by linarith [hQ.1]⟩
  have h := positive_axis (-ℓ-2*a-b) a b r (1-P) (1-Q) ha hab hr hp' hq'
  have hcost := complement_cost ℓ a b (1-P) (1-Q)
  have href := complement_cost ℓ a b 0 r
  have hswap : squareCost (-ℓ-2*a-b) a b 0 r = squareCost (-ℓ-2*a-b) a b r 0 := by unfold squareCost; ring
  simp only [sub_sub_cancel] at hcost
  rw [hswap] at href
  simp only [sub_zero] at href
  constructor
  · linarith [h.1]
  · intro he
    have eq' : squareCost (-ℓ-2*a-b) a b (1-P) (1-Q) = squareCost (-ℓ-2*a-b) a b r 0 := by linarith
    rcases h.2 eq' with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith

private theorem complement_origin (ℓ a b P Q : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < -ℓ-2*a-b) (hP : P ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1) :
    squareCost ℓ a b 1 1 ≤ squareCost ℓ a b P Q ∧
      (squareCost ℓ a b P Q = squareCost ℓ a b 1 1 → P = 1 ∧ Q = 1) := by
  have hp' : 1-P ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hP.2], by linarith [hP.1]⟩
  have hq' : 1-Q ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hQ.2], by linarith [hQ.1]⟩
  have h := positive_origin (-ℓ-2*a-b) a b (1-P) (1-Q) ha hb hl hp' hq'
  have hcost := complement_cost ℓ a b (1-P) (1-Q)
  simp only [sub_sub_cancel] at hcost
  constructor
  · linarith [h.1]
  · intro he
    have eq' : squareCost (-ℓ-2*a-b) a b (1-P) (1-Q) = 0 := by linarith
    obtain ⟨h1,h2⟩ := h.2 eq'
    constructor <;> linarith

private theorem cost_symm (ℓ a b P Q : ℝ) : squareCost ℓ a b P Q = squareCost ℓ a b Q P := by
  unfold squareCost
  ring

private theorem min_characterization (ℓ a b r s P Q : ℝ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hP : P ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1)
    (hbound : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      squareCost ℓ a b r s ≤ squareCost ℓ a b x y ∧
      (squareCost ℓ a b x y = squareCost ℓ a b r s → (x = r ∧ y = s) ∨ (x = s ∧ y = r))) :
    ((∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      squareCost ℓ a b P Q ≤ squareCost ℓ a b x y) ↔
      (P,Q) = (r,s) ∨ (Q,P) = (r,s)) := by
  constructor
  · intro h
    have heq := le_antisymm (h r hr s hs) (hbound P hP Q hQ).1
    rcases (hbound P hP Q hQ).2 heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left; simp [h1,h2]
    · right; simp [h1,h2]
  · rintro (h | h)
    · cases Prod.mk.inj h with
      | intro h1 h2 => subst P; subst Q; exact fun x hx y hy => (hbound x hx y hy).1
    · cases Prod.mk.inj h with
      | intro h1 h2 =>
        subst Q
        subst P
        intro x hx y hy
        rw [cost_symm ℓ a b s r]
        exact (hbound x hx y hy).1

private theorem class_origin (ℓ a b P Q : ℝ) (hP : P ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      0 ≤ squareCost ℓ a b x y ∧ (squareCost ℓ a b x y = 0 → x = 0 ∧ y = 0)) :
    ((∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      squareCost ℓ a b P Q ≤ squareCost ℓ a b x y) ↔ (P,Q) = (0,0) ∨ (Q,P) = (0,0)) := by
  apply min_characterization ℓ a b 0 0 P Q (by norm_num) (by norm_num) hP hQ
  intro x hx y hy
  obtain ⟨h1,h2⟩ := hb x hx y hy
  constructor
  · simpa [squareCost] using h1
  · intro heq
    have hz : squareCost ℓ a b x y = 0 := by simpa [squareCost] using heq
    exact Or.inl (h2 hz)

private theorem class_one (ℓ a b P Q : ℝ) (hP : P ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      squareCost ℓ a b 1 1 ≤ squareCost ℓ a b x y ∧
      (squareCost ℓ a b x y = squareCost ℓ a b 1 1 → x = 1 ∧ y = 1)) :
    ((∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      squareCost ℓ a b P Q ≤ squareCost ℓ a b x y) ↔ (P,Q) = (1,1) ∨ (Q,P) = (1,1)) := by
  apply min_characterization ℓ a b 1 1 P Q (by norm_num) (by norm_num) hP hQ
  intro x hx y hy
  obtain ⟨h1,h2⟩ := hb x hx y hy
  exact ⟨h1, fun heq => Or.inl (h2 heq)⟩

set_option maxHeartbeats 4000000 in
theorem verifiedM548 : M548 := by
  intro ℓ a b hphase P Q hP hQ
  rcases hphase with ⟨ha,hb,hn1,hn2⟩ | ⟨ha,hab,hn0,hn1,hn2,hn3⟩ | ⟨ha,hbl,hbu,hn0,hn1⟩
  · by_cases h1 : -a < ℓ
    · simp only [phasePoint, if_pos ha, if_pos h1]
      exact class_origin ℓ a b P Q hP hQ (fun x hx y hy => concave_origin ℓ a b x y ha hb (by linarith) hx hy)
    · have hlt : ℓ < -a := lt_of_le_of_ne (le_of_not_gt h1) hn1
      have hl : ℓ+a < 0 := by linarith
      by_cases h2 : -a-b < ℓ
      · simp only [phasePoint, if_pos ha, if_neg h1, if_pos h2]
        apply min_characterization ℓ a b 1 0 P Q (by norm_num) (by norm_num) hP hQ
        exact fun x hx y hy => concave_edge ℓ a b x y ha hl (by linarith) hx hy
      · have hlt2 : ℓ < -a-b := lt_of_le_of_ne (le_of_not_gt h2) hn2
        simp only [phasePoint, if_pos ha, if_neg h1, if_neg h2]
        exact class_one ℓ a b P Q hP hQ (fun x hx y hy => concave_one ℓ a b x y ha hb (by linarith) hx hy)
  · have hnot : ¬ a < 0 := by linarith
    have hb : 0 < b := by linarith
    by_cases h0 : 0 < ℓ
    · simp only [phasePoint, if_neg hnot, if_pos hab, if_pos h0]
      exact class_origin ℓ a b P Q hP hQ (fun x hx y hy => positive_origin ℓ a b x y ha hb h0 hx hy)
    · have hneg : ℓ < 0 := lt_of_le_of_ne (le_of_not_gt h0) hn0
      by_cases h1 : -2*a < ℓ
      · have hr0 : 0 ≤ -ℓ/(2*a) := by apply div_nonneg <;> linarith
        have hr1 : -ℓ/(2*a) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        simp only [phasePoint, if_neg hnot, if_pos hab, if_neg h0, if_pos h1]
        apply min_characterization ℓ a b (-ℓ/(2*a)) 0 P Q ⟨hr0,hr1⟩ (by norm_num) hP hQ
        intro x hx y hy
        apply positive_axis ℓ a b (-ℓ/(2*a)) x y ha hab _ hx hy
        field_simp
      · have hlt1 : ℓ < -2*a := lt_of_le_of_ne (le_of_not_gt h1) hn1
        have h1' : ℓ+2*a < 0 := by linarith
        by_cases h2 : -b < ℓ
        · simp only [phasePoint, if_neg hnot, if_pos hab, if_neg h0, if_neg h1, if_pos h2]
          apply min_characterization ℓ a b 1 0 P Q (by norm_num) (by norm_num) hP hQ
          exact fun x hx y hy => positive_corner ℓ a b x y ha h1' (by linarith) hx hy
        · by_cases h3 : -b-2*a < ℓ
          · let r : ℝ := -(-ℓ-2*a-b)/(2*a)
            have hr0 : 0 ≤ r := by dsimp [r]; apply div_nonneg <;> linarith
            have hr1 : r ≤ 1 := by dsimp [r]; rw [div_le_one (by positivity : 0 < 2*a)]; linarith
            have hpoint : 1-r = -(ℓ+b)/(2*a) := by dsimp [r]; field_simp; ring
            simp only [phasePoint, if_neg hnot, if_pos hab, if_neg h0, if_neg h1, if_neg h2, if_pos h3]
            rw [← hpoint]
            apply min_characterization ℓ a b 1 (1-r) P Q (by norm_num) ⟨by linarith, by linarith⟩ hP hQ
            intro x hx y hy
            apply complement_axis ℓ a b r x y ha hab _ hx hy
            dsimp [r]
            field_simp
          · have hlt3 : ℓ < -b-2*a := lt_of_le_of_ne (le_of_not_gt h3) hn3
            simp only [phasePoint, if_neg hnot, if_pos hab, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
            exact class_one ℓ a b P Q hP hQ (fun x hx y hy => complement_origin ℓ a b x y ha hb (by linarith) hx hy)
  · have hnot : ¬ a < 0 := by linarith
    have hnot2 : ¬ 2*a < b := by linarith
    have hA : 0 < 2*a+b := by linarith
    have hB : 0 < 2*a-b := by linarith
    have hdiag (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
        (hlin : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
          0 ≤ (ℓ+(2*a+b)*r)*(x+y-2*r)) :
        ((∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
          squareCost ℓ a b P Q ≤ squareCost ℓ a b x y) ↔
          (P,Q) = (r,r) ∨ (Q,P) = (r,r)) := by
      apply min_characterization ℓ a b r r P Q hr hr hP hQ
      intro x hx y hy
      have hh := diagonal_min ℓ a b r x y hA hB (hlin x hx y hy)
      exact ⟨hh.1, fun heq => Or.inl (hh.2 heq)⟩
    by_cases h0 : 0 < ℓ
    · have hr : -ℓ/(2*a+b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hA.le
      have hd := hdiag 0 (by norm_num) (by
        intro x hx y hy
        have hh : 0 ≤ x+y := by linarith [hx.1, hy.1]
        simpa using mul_nonneg h0.le hh)
      simpa [phasePoint, hnot, hnot2, max_eq_left hr] using hd
    · have hneg : ℓ < 0 := lt_of_le_of_ne (le_of_not_gt h0) hn0
      by_cases h1 : ℓ < -(2*a+b)
      · have hr : 1 ≤ -ℓ/(2*a+b) := (le_div_iff₀ hA).2 (by linarith)
        have hd := hdiag 1 (by norm_num) (by
          intro x hx y hy
          have hh : x+y-2 ≤ 0 := by linarith [hx.2, hy.2]
          have hg : ℓ+(2*a+b) ≤ 0 := by linarith
          have hm := mul_nonneg_of_nonpos_of_nonpos hg hh
          simpa using hm)
        simpa [phasePoint, hnot, hnot2, max_eq_right (by linarith : 0 ≤ -ℓ/(2*a+b)), min_eq_left hr] using hd
      · have hpos : -(2*a+b) < ℓ := lt_of_le_of_ne' (le_of_not_gt h1) hn1
        let r : ℝ := -ℓ/(2*a+b)
        have hr0 : 0 ≤ r := by dsimp [r]; apply div_nonneg <;> linarith
        have hr1 : r ≤ 1 := by dsimp [r]; rw [div_le_one hA]; linarith
        have he : ℓ+(2*a+b)*r = 0 := by dsimp [r]; field_simp; ring
        have hd := hdiag r ⟨hr0,hr1⟩ (by intro x hx y hy; rw [he]; norm_num)
        simpa [phasePoint, hnot, hnot2, ← show r = -ℓ/(2*a+b) from rfl, max_eq_right hr0, min_eq_right hr1] using hd
end Sphere.Proofs
