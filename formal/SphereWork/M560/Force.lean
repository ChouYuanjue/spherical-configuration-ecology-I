import SphereWork.M560.Weights

noncomputable section
open Sphere Sphere.Tasks Filter Set
open scoped BigOperators RealInnerProductSpace Topology
namespace Sphere.Work.M560

/- Orientation/edge-sum identities adapted from M126 (CC BY-NC 4.0). -/
private lemma sum_lt_swap {m : ℕ} (g : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => b < a), g a b) =
    (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => a < b), g b a) := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]

/-- Splitting a sum over the complement of a point into the two strict halves. -/
private lemma sum_erase_split {m : ℕ} (a : Fin m) (h : Fin m → ℝ) :
    ∑ b ∈ Finset.univ.erase a, h b =
      (∑ b ∈ Finset.univ.filter (fun b => a < b), h b) +
      (∑ b ∈ Finset.univ.filter (fun b => b < a), h b) := by
  rw [← Finset.sum_union]
  · congr 1
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hb, _⟩
      rcases lt_or_gt_of_ne hb with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    · rintro (h1 | h1)
      · exact ⟨ne_of_gt h1, trivial⟩
      · exact ⟨ne_of_lt h1, trivial⟩
  · rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
    exact absurd hb1 (not_lt.mpr hb2.le)

/-- The first variation written as a sum over all ordered pairs of distinct vertices. -/
private lemma firstVar_eq_erase {m : ℕ} (f : ℝ → ℝ) (X v : Points m) :
    firstVar f X v =
      ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫ := by
  have hterm : ∀ a b : Fin m, edgeD X v a b = ⟪v a, X b⟫ + ⟪v b, X a⟫ := by
    intro a b
    simp only [edgeD, real_inner_comm (X a) (v b)]
  have hstep : firstVar f X v = ∑ a : Fin m,
      ∑ b ∈ Finset.univ.filter (fun b => a < b),
        ((deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫) +
          (deriv f ⟪X b, X a⟫ * ⟪v b, X a⟫)) := by
    rw [firstVar]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hterm, mul_add, real_inner_comm (X b) (X a)]
  rw [hstep]
  have hsplit : (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        ((deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫) +
          (deriv f ⟪X b, X a⟫ * ⟪v b, X a⟫))) =
      (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => a < b),
          deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫) +
      (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => a < b),
          deriv f ⟪X b, X a⟫ * ⟪v b, X a⟫) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_add_distrib]
  rw [hsplit, ← sum_lt_swap (fun a b => deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_erase_split a (fun b => deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫)]


private def angles (h : ℝ) : Fin 8 → Fin 8 → ℝ := ![![1, c₁ h, c₂ h, c₁ h, c₃ h, c₄ h, c₄ h, c₃ h],
  ![c₁ h, 1, c₁ h, c₂ h, c₃ h, c₃ h, c₄ h, c₄ h],
  ![c₂ h, c₁ h, 1, c₁ h, c₄ h, c₃ h, c₃ h, c₄ h],
  ![c₁ h, c₂ h, c₁ h, 1, c₄ h, c₄ h, c₃ h, c₃ h],
  ![c₃ h, c₃ h, c₄ h, c₄ h, 1, c₁ h, c₂ h, c₁ h],
  ![c₄ h, c₃ h, c₃ h, c₄ h, c₁ h, 1, c₁ h, c₂ h],
  ![c₄ h, c₄ h, c₃ h, c₃ h, c₂ h, c₁ h, 1, c₁ h],
  ![c₃ h, c₄ h, c₄ h, c₃ h, c₁ h, c₂ h, c₁ h, 1]]

private lemma angle_table {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (i j : Fin 8) :
    ⟪explicitAntiprism h i, explicitAntiprism h j⟫ = angles h i j := by
  have hh := Real.sq_sqrt h0
  have hr := Real.sq_sqrt (sub_nonneg.mpr h1)
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  by_cases hij : i=j
  · subst j
    have unit : ‖explicitAntiprism h i‖ = 1 := by
      have he : ‖explicitAntiprism h i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        fin_cases i <;> change ⟪xyz _ _ _,xyz _ _ _⟫ = 1 <;> rw [inner_xyz] <;>
          ring_nf <;> simp only [hh,hr,h2] <;> ring
      nlinarith [norm_nonneg (explicitAntiprism h i)]
    rw [real_inner_self_eq_norm_sq,unit,one_pow]
    fin_cases i <;> rfl
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
  all_goals
    simp [angles,explicitAntiprism,inner_xyz,c₁,c₂,c₃,c₄] <;>
    ring_nf <;> try simp only [hh,hr,h2] <;> ring


private lemma weighted_force {h : ℝ} (f : ℝ → ℝ)
    (hz : angSlope (deriv f) h = 0) (i : Fin 8) :
    (∑ j ∈ Finset.univ.erase i, deriv f (angles h i j) • explicitAntiprism h j) =
      (2*deriv f (c₁ h)+deriv f (c₂ h)-2*deriv f (c₃ h)-2*deriv f (c₄ h)) • explicitAntiprism h i := by
  classical
  let G := deriv f
  have hz' : G (c₁ h) = -G (c₂ h)+(1+Real.sqrt 2/2)*G (c₃ h)+(1-Real.sqrt 2/2)*G (c₄ h) := by
    change G (c₁ h) + G (c₂ h) - (1+Real.sqrt 2/2)*G (c₃ h) - (1-Real.sqrt 2/2)*G (c₄ h) = 0 at hz
    linarith
  change (∑ j ∈ Finset.univ.erase i, G (angles h i j) • explicitAntiprism h j) = _
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  change _ = (2*G (c₁ h)+G (c₂ h)-2*G (c₃ h)-2*G (c₄ h)) • explicitAntiprism h i
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_eight,angles,explicitAntiprism,xyz,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,hz'] <;>
    ring_nf <;> try simp only [h2] <;> ring

lemma stationary_of_slope {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (f : ℝ → ℝ)
    (hz : angSlope (deriv f) h = 0) : Stationary f (antiprism h) := by
  rw [antiprism_eq_explicit h0]
  intro v hv
  rw [firstVar_eq_erase]
  apply Finset.sum_eq_zero
  intro i _
  have htan : ⟪v i,explicitAntiprism h i⟫ = 0 := by rw [real_inner_comm]; exact hv i
  have eq := congrArg (fun w : E => ⟪v i,w⟫) (weighted_force f hz i)
  change ⟪v i,_⟫ = ⟪v i,_⟫ at eq
  simp only [inner_sum,real_inner_smul_right,htan,mul_zero] at eq
  simpa only [angle_table h0 h1] using eq

end Sphere.Work.M560
