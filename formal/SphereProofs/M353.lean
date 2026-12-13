import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped BigOperators

private theorem dominant_length (d1 d2 d3 b1 b2 b3 l1 l2 l3 : ℝ)
    (hd : d3^2 = (d1+d2)^2) (hsign : 0 ≤ d1*d2)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb : b3 ≤ b1+b2)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (he1 : d1^2 = l1^2+b1) (he2 : d2^2 = l2^2+b2) (he3 : d3^2 = l3^2+b3) :
    l1+l2 ≤ l3 := by
  have ha1 : l1 ≤ |d1| := by nlinarith [sq_abs d1, abs_nonneg d1]
  have ha2 : l2 ≤ |d2| := by nlinarith [sq_abs d2, abs_nonneg d2]
  have hp : l1*l2 ≤ |d1| * |d2| := mul_le_mul ha1 ha2 hl2 (abs_nonneg d1)
  rw [← abs_mul, abs_of_nonneg hsign] at hp
  nlinarith [sq_nonneg (l3-(l1+l2))]

private theorem heron_nonpos (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a+b ≤ c) : 2*(a^2*b^2+b^2*c^2+c^2*a^2) - (a^4+b^4+c^4) ≤ 0 := by
  have h1 : 0 ≤ a+b+c := by linarith
  have h2 : a+b-c ≤ 0 := by linarith
  have h3 : 0 ≤ c+a-b := by linarith
  have h4 : 0 ≤ c+b-a := by linarith
  have ht : (a+b+c)*(a+b-c)*(c+a-b)*(c+b-a) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3) h4
  have heq : (a+b+c)*(a+b-c)*(c+a-b)*(c+b-a) =
      2*(a^2*b^2+b^2*c^2+c^2*a^2) - (a^4+b^4+c^4) := by ring
  linarith

set_option maxHeartbeats 2000000 in
theorem verifiedM353 : M353 := by
  intro u v q hq hdata hsmall
  obtain ⟨hu,hv,hbounds,htriangle⟩ := hdata
  let d : Fin 3 → ℝ := fun i => u i-v i
  let b : Fin 3 → ℝ := fun i => 4*(q^2-u i*v i)
  let l : Fin 3 → ℝ := fun i => Real.sqrt ((u i+v i)^2-4*q^2)
  have hsum : d 0+d 1+d 2 = 0 := by
    simp only [Fin.sum_univ_three] at hu hv
    dsimp [d]
    linarith
  have hb (i : Fin 3) : 0 ≤ b i := by dsimp [b]; nlinarith [(hbounds i).2.2]
  have hl (i : Fin 3) : 0 ≤ l i := Real.sqrt_nonneg _
  have hl2 (i : Fin 3) : (l i)^2 = (u i+v i)^2-4*q^2 := by
    apply Real.sq_sqrt
    have hh := hsmall i
    nlinarith
  have hdiff (i : Fin 3) : (d i)^2 = (l i)^2 + b i := by
    rw [hl2]
    dsimp [d,b]
    ring
  have ht0 : b 0 ≤ b 1+b 2 := by
    have hh := htriangle 1 2 0 (by decide) (by decide) (by decide)
    dsimp [b]
    linarith
  have ht1 : b 1 ≤ b 0+b 2 := by
    have hh := htriangle 0 2 1 (by decide) (by decide) (by decide)
    dsimp [b]
    linarith
  have ht2 : b 2 ≤ b 0+b 1 := by
    have hh := htriangle 0 1 2 (by decide) (by decide) (by decide)
    dsimp [b]
    linarith
  have hpair : 0 ≤ d 0*d 1 ∨ 0 ≤ d 0*d 2 ∨ 0 ≤ d 1*d 2 := by
    by_cases h0 : 0 ≤ d 0 <;> by_cases h1 : 0 ≤ d 1 <;> by_cases h2 : 0 ≤ d 2
    · exact Or.inl (mul_nonneg h0 h1)
    · exact Or.inl (mul_nonneg h0 h1)
    · exact Or.inr (Or.inl (mul_nonneg h0 h2))
    · exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h1) (le_of_not_ge h2)))
    · exact Or.inr (Or.inr (mul_nonneg h1 h2))
    · exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h0) (le_of_not_ge h2)))
    · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h0) (le_of_not_ge h1))
    · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h0) (le_of_not_ge h1))
  have hH : 2*((l 0)^2*(l 1)^2+(l 1)^2*(l 2)^2+(l 2)^2*(l 0)^2) -
      ((l 0)^4+(l 1)^4+(l 2)^4) ≤ 0 := by
    rcases hpair with h | h | h
    · have hd : (d 2)^2 = (d 0+d 1)^2 := by
        have h : d 2 = -(d 0+d 1) := by linarith
        rw [h]; ring
      have hh := dominant_length (d 0) (d 1) (d 2) (b 0) (b 1) (b 2) (l 0) (l 1) (l 2)
        hd h (hb 0) (hb 1) ht2 (hl 0) (hl 1) (hl 2) (hdiff 0) (hdiff 1) (hdiff 2)
      exact heron_nonpos (l 0) (l 1) (l 2) (hl 0) (hl 1) (hl 2) hh
    · have hd : (d 1)^2 = (d 0+d 2)^2 := by
        have h : d 1 = -(d 0+d 2) := by linarith
        rw [h]; ring
      have hh := dominant_length (d 0) (d 2) (d 1) (b 0) (b 2) (b 1) (l 0) (l 2) (l 1)
        hd h (hb 0) (hb 2) ht1 (hl 0) (hl 2) (hl 1) (hdiff 0) (hdiff 2) (hdiff 1)
      have hres := heron_nonpos (l 0) (l 2) (l 1) (hl 0) (hl 2) (hl 1) hh
      nlinarith
    · have hd : (d 0)^2 = (d 1+d 2)^2 := by
        have h : d 0 = -(d 1+d 2) := by linarith
        rw [h]; ring
      have hh := dominant_length (d 1) (d 2) (d 0) (b 1) (b 2) (b 0) (l 1) (l 2) (l 0)
        hd h (hb 1) (hb 2) ht0 (hl 1) (hl 2) (hl 0) (hdiff 1) (hdiff 2) (hdiff 0)
      have hres := heron_nonpos (l 1) (l 2) (l 0) (hl 1) (hl 2) (hl 0) hh
      nlinarith
  have hl4 (i : Fin 3) : (l i)^4 = ((l i)^2)^2 := by ring
  simp_rw [hl4, hl2] at hH
  simp only [blockRadius, Fin.sum_univ_three, Fin.prod_univ_three]
  simp only [Fin.sum_univ_three] at hu hv
  have hu2 : u 2 = 1-u 0-u 1 := by linarith
  have hv2 : v 2 = 1-v 0-v 1 := by linarith
  rw [hu2, hv2] at hH ⊢
  nlinarith [hH]
end Sphere.Proofs
