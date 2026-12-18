import SphereWork.M625.Ray

/-! # Distinct leading coefficients in the three rotating groups of edges -/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


open Real

private theorem cos_eq_mod {m n d : ℤ} (hd : 0 < d)
    (h : cos (m*π/d) = cos (n*π/d)) :
    ∃ z : ℤ, m+n = 2*d*z ∨ m-n = 2*d*z := by
  have hzero := sub_eq_zero.mpr h
  rw [cos_sub_cos,mul_eq_zero,mul_eq_zero] at hzero
  have aux {x : ℤ} {z : ℤ} (hz : z*π = (x:ℝ)*π/d/2) : x = 2*d*z := by
    field_simp at hz
    have h₁ : (x:ℝ) = 2*d*z := by linarith only [hz]
    exact_mod_cast h₁
  rcases hzero with (hbad | hs) | hs
  · norm_num at hbad
  · obtain ⟨z,hz⟩ := sin_eq_zero_iff.mp hs
    exact ⟨z,Or.inl (aux (by push_cast; rw [hz]; ring))⟩
  · obtain ⟨z,hz⟩ := sin_eq_zero_iff.mp hs
    exact ⟨z,Or.inr (aux (by push_cast; rw [hz]; ring))⟩

abbrev Side := Fin 2
abbrev Rim := Fin 5

def spokeRate (p : Side) (i : Rim) := 2*cos (2*θ i.val-φ+p.val*π)

theorem spokeRate_inj {p q : Side} {i j : Rim} (he : spokeRate p i = spokeRate q j) :
    p = q ∧ i = j := by
  let m (p : Side) (i : Rim) : ℤ := 16*i.val - 1 + 20*p.val
  have h (u : Side) (v : Rim) : spokeRate u v = 2*cos ((m u v:ℝ)*π/(20:ℤ)) := by
    unfold spokeRate θ step φ m
    push_cast
    congr 2
    ring
  rw [h,h] at he
  obtain ⟨z,hz⟩ := cos_eq_mod (m := m p i) (n := m q j) (d := 20) (by decide)
    (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)
  unfold m at hz
  constructor <;> apply Fin.ext <;> omega

def hop (p : Side) : ℕ := p.val+1

theorem hop_cases (p : Side) : hop p = 1 ∨ hop p = 2 := by unfold hop; omega

def ringRate (p : Side) (i : Rim) := 2*ringSecond i.val (hop p) φ

theorem ringRate_inj (hs : M615) (p : Side) : Function.Injective (ringRate p) := by
  have hA : pentAmp (hop p) ≠ 0 := by
    rcases hop_cases p with h | h <;> rw [h]
    · linarith [hs.1]
    · linarith [hs.2.1]
  let m (i : Rim) : ℤ := 16*i.val + 8*(hop p) - 1
  have h (i : Rim) : ringRate p i =
      2*((if hop p = 1 then -√5 else √5) + pentAmp (hop p)*cos ((m i:ℝ)*π/(10:ℤ))) := by
    unfold ringRate ringSecond φ m
    push_cast
    congr 4
    ring
  intro i j he
  rw [h,h] at he
  have hc := mul_left_cancel₀ hA (add_left_cancel (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he))
  obtain ⟨z,hz⟩ := cos_eq_mod (m := m i) (n := m j) (d := 10) (by decide) hc
  unfold m at hz
  apply Fin.ext
  omega

theorem gap_exists (hs : M615) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : Side) (i j : Rim), i ≠ j →
      2*ε < |ringRate p i - ringRate p j| := by
  have step₁ (p : Side) (i j : Rim) :
      ∀ᶠ ε in 𝓝 (0:ℝ), i ≠ j → 2*ε < |ringRate p i - ringRate p j| := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hp := abs_pos.mpr (sub_ne_zero.mpr ((ringRate_inj hs p).ne he))
    have ht := (show Continuous (fun ε : ℝ => 2*ε) by fun_prop).tendsto 0
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds hp)).mono fun _ h _ => h
  have ha := eventually_all.mpr fun p => eventually_all.mpr fun i =>
    eventually_all.mpr (step₁ p i)
  exact (Eventually.and (self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ)))
    (ha.filter_mono nhdsWithin_le_nhds)).exists

end
end Sphere.Proofs.M625
