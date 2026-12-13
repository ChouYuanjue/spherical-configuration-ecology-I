import SphereTasks.Part8D

namespace Sphere.Proofs
open Sphere.Tasks

namespace M881Work

private theorem rounded (m d : ℤ) (hd : 0 < d) :
    ((m / d : ℤ) : ℝ) * d ≤ (m : ℝ) ∧
      (m : ℝ) ≤ ((-((-m)/d) : ℤ) : ℝ) * d := by
  constructor
  · exact_mod_cast Int.ediv_mul_le m hd.ne'
  · have h := Int.ediv_mul_le (-m) hd.ne'
    have : m ≤ -((-m)/d) * d := by rw [neg_mul]; omega
    exact_mod_cast this

private theorem between {a b t c L H : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (ha : L ≤ a*c ∧ a*c ≤ H) (hb : L ≤ b*c ∧ b*c ≤ H) :
    L ≤ t*c ∧ t*c ≤ H := by
  rcases le_total 0 c with hc | hc
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hat hc),
      (mul_le_mul_of_nonneg_right htb hc).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right htb hc),
      (mul_le_mul_of_nonpos_right hat hc).trans ha.2⟩

end M881Work
open M881Work

theorem verifiedM881 : M881 := by
  intro s hs
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  constructor
  · intro a d hd
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have h := rounded (a*s) d hd
    rw [Int.cast_mul, ← neg_mul] at h
    unfold IntervalOK
    rw [← mul_div_assoc]
    exact ⟨(le_div_iff₀ hd').2 (by linarith [h.1]),
      (div_le_iff₀ hd').2 (by linarith [h.2])⟩
  · intro l h u v x y ⟨hl, hh⟩ ⟨hu, hv⟩
    let L := min (min (l*u) (l*v)) (min (h*u) (h*v))
    let H := max (max (l*u) (l*v)) (max (h*u) (h*v))
    have corners (a b : ℤ) (ha : a = l ∨ a = h) (hb : b = u ∨ b = v) :
        (L : ℝ) ≤ (a : ℝ)*b ∧ (a : ℝ)*b ≤ (H : ℝ) := by
      have hi : L ≤ a*b ∧ a*b ≤ H := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp [L, H, min_le_iff, le_max_iff]
      exact_mod_cast hi
    have row (a : ℤ) (ha : a = l ∨ a = h) :
        (L : ℝ) ≤ (a : ℝ)*(s*y) ∧ (a : ℝ)*(s*y) ≤ (H : ℝ) := by
      rw [mul_comm (a : ℝ)]; exact between hu hv
        (by simpa only [mul_comm (u : ℝ)] using corners a u ha (Or.inl rfl))
        (by simpa only [mul_comm (v : ℝ)] using corners a v ha (Or.inr rfl))
    have prod := between hl hh (row l (Or.inl rfl)) (row h (Or.inr rfl))
    change ((L/s : ℤ) : ℝ) ≤ s*(x*y) ∧ s*(x*y) ≤ ((-((-H)/s) : ℤ) : ℝ)
    constructor
    · apply le_of_mul_le_mul_right _ hs'
      nlinarith [(rounded L s hs).1, prod.1]
    · apply le_of_mul_le_mul_right _ hs'
      nlinarith [(rounded H s hs).2, prod.2]

end Sphere.Proofs
