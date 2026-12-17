import SphereWork.M802.Balance

/-!
# M802：单纯形分块的结论

把平衡方程、计数和凸性合起来：七点时不存在单纯形分块；八点时补集恰为四个反顶点。
-/

noncomputable section
open scoped RealInnerProductSpace
open Real

namespace Sphere.Work.M802
open Sphere Sphere.Tasks

theorem block_counts (hM801 : M801) (hM201 : M201) (hM202 : M202) {f : ℝ → ℝ}
    (hf : Spectrum f) {n : ℕ} {X : Points n} (hc : Configuration X) (hst : Stationary f X)
    {A : Fin 4 → E} (hA : SimplexAt (d := 3) A) (hsub : Set.range A ⊆ Set.range X)
    (hrad : ∀ x ∈ Set.range X \ Set.range A,
      ∃ c : ℝ, (∑ i, deriv f ⟪A i, x⟫ • A i) = c • x) :
    (n = 7 → False) ∧
    (n = 8 → mult X A 6 = 1 ∧ mult X A 7 = 1 ∧ mult X A 8 = 1 ∧ mult X A 9 = 1) := by
  -- 每一点都是顶点或候选点
  have hcls : ∀ j, ∃ a, X j = pt A a := by
    intro j
    by_cases h : X j ∈ Set.range A
    · obtain ⟨l, hl⟩ := h
      exact ⟨Sum.inl l, hl.symm⟩
    · obtain ⟨c, hc'⟩ := classify_point hM801 hf hA (hc.2 j) h (hrad (X j) ⟨⟨j, rfl⟩, h⟩)
      exact ⟨Sum.inr c, hc'⟩
  -- 计数
  have hn := decompose hc hA hsub hcls (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Fin.sum_univ_succ, Fin.sum_univ_zero] at hn
  have hcount : n = 4 + (mult X A 0 + mult X A 1 + mult X A 2 + mult X A 3 + mult X A 4 +
      mult X A 5 + mult X A 6 + mult X A 7 + mult X A 8 + mult X A 9) := by
    have : (n : ℝ) = 4 + ((mult X A 0 : ℝ) + mult X A 1 + mult X A 2 + mult X A 3 + mult X A 4 +
        mult X A 5 + mult X A 6 + mult X A 7 + mult X A 8 + mult X A 9) := by
      simp at hn; linarith
    exact_mod_cast this
  -- 力函数的性质
  obtain ⟨L, hL, hs⟩ := spec_facts hM201 hM202 hf
  have k1 := κ_lt_one
  have k0 := κ_pos
  have dp : deriv f κ = D L 1 κ := (hs κ k1).2.2.1
  have dm : deriv f (-κ) = D L 1 (-κ) := (hs (-κ) (by linarith)).2.2.1
  have dc : deriv f (1 / 3) = D L 1 (1 / 3) := (hs (1 / 3) (by norm_num)).2.2.1
  have hgm : 0 < deriv f (-κ) := by rw [dm]; exact D_pos hL 1 (by linarith)
  have hgpm : deriv f (-κ) < deriv f κ := by
    have m1 : -κ ∈ Set.Iio (1 : ℝ) := by
      rw [Set.mem_Iio]; linarith
    have m2 : κ ∈ Set.Iio (1 : ℝ) := k1
    have hlt : -κ < κ := by linarith
    rw [dm, dp]
    exact D_strictMono hL 1 m1 m2 hlt
  have hgc : 0 < deriv f (1 / 3) := by rw [dc]; exact D_pos hL 1 (by norm_num)
  have hconv : deriv f (1 / 3) ≤ (1 + κ) / 2 * deriv f κ + (1 - (1 + κ) / 2) * deriv f (-κ) := by
    have h := convex_third hL
    have e : (1 : ℝ) / √3 = κ := by simp [κ]
    rw [e] at h
    rw [dp, dm, dc]
    exact h
  -- 平衡方程
  obtain ⟨b01, b12, u1, u2, u0⟩ := balance hc hst hA hsub hcls
  have hne : deriv f κ - deriv f (-κ) ≠ 0 := by linarith
  have hB01 : ((mult X A 0 : ℝ) + mult X A 3) = mult X A 1 + mult X A 4 := by
    have := (mul_eq_zero.mp b01).resolve_left (mul_ne_zero two_ne_zero hne)
    linarith
  have hB12 : ((mult X A 1 : ℝ) + mult X A 4) = mult X A 2 + mult X A 5 := by
    have := (mul_eq_zero.mp b12).resolve_left (mul_ne_zero two_ne_zero hne)
    linarith
  have hU0 : ((mult X A 0 : ℝ) - mult X A 3) * ((deriv f κ + deriv f (-κ)) / 2) =
      κ * deriv f (1 / 3) * (mult X A 6 + mult X A 7 - mult X A 8 - mult X A 9) := by
    have : ((mult X A 0 : ℝ) + mult X A 3 - mult X A 1 - mult X A 4) = 0 := by linarith
    rw [this, mul_zero, add_zero] at u0
    linarith
  have hU1 : ((mult X A 1 : ℝ) - mult X A 4) * ((deriv f κ + deriv f (-κ)) / 2) =
      κ * deriv f (1 / 3) * (mult X A 6 - mult X A 7 + mult X A 8 - mult X A 9) := by linarith
  have hU2 : ((mult X A 2 : ℝ) - mult X A 5) * ((deriv f κ + deriv f (-κ)) / 2) =
      κ * deriv f (1 / 3) * (mult X A 6 - mult X A 7 - mult X A 8 + mult X A 9) := by linarith
  have core := algebra_core (fun c => mult X A c) (mult_le hc A) (deriv f κ) (deriv f (-κ))
    (deriv f (1 / 3)) κ k0 hκ hgm hgpm hgc hconv hB01 hB12 hU0 hU1 hU2
  refine ⟨fun h7 => core.1 (by omega), fun h8 => core.2 (by omega)⟩

end Sphere.Work.M802
