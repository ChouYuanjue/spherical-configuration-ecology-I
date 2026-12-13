import SphereTasks.Part5

namespace Sphere.Proofs
open Sphere.Tasks Filter
open scoped Topology BigOperators

namespace M507Work

private lemma exp_ge_sq_div_four (t : ℝ) (ht : 0 ≤ t) : t ^ 2 / 4 ≤ Real.exp t := by
  have h1 : (1 : ℝ) + t / 2 ≤ Real.exp (t / 2) := by
    linarith [Real.add_one_le_exp (t / 2)]
  have h2 : ((1 : ℝ) + t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 :=
    sq_le_sq' (by linarith) h1
  have hsq : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hsq] at h2
  nlinarith [sq_nonneg (t / 2)]

end M507Work
open M507Work

theorem verifiedM507 : M507 := by
  intro d k K g a c H p x hK hg_lsc ha_cont hfeas hc hH hmin hp
  have hxK : x ∈ K :=
    hK.isClosed.mem_of_tendsto hp (Eventually.of_forall fun j => (hmin j).1)
  have hpK : Tendsto p atTop (𝓝[K] x) :=
    tendsto_inf.mpr ⟨hp, tendsto_principal.mpr (Eventually.of_forall fun j => (hmin j).1)⟩
  have hB_exists : ∃ B : ℝ, ∀ y ∈ K, B ≤ g y := by
    by_contra hno
    push Not at hno
    let q : ℕ → Vec d := fun n => Classical.choose (hno (-(n : ℝ)))
    have hqK (n : ℕ) : q n ∈ K := (Classical.choose_spec (hno (-(n : ℝ)))).1
    have hqg (n : ℕ) : g (q n) < -(n : ℝ) := (Classical.choose_spec (hno (-(n : ℝ)))).2
    obtain ⟨ystar, hystar, φ, hφ, htend⟩ := hK.tendsto_subseq hqK
    have htendK : Tendsto (q ∘ φ) atTop (𝓝[K] ystar) :=
      tendsto_inf.mpr ⟨htend, tendsto_principal.mpr (Eventually.of_forall fun m => hqK (φ m))⟩
    have hev : ∀ᶠ m in atTop, g ystar - 1 < g (q (φ m)) :=
      htendK.eventually (hg_lsc ystar hystar (g ystar - 1) (by linarith))
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    let n := max M (Nat.ceil (1 - g ystar) + 1)
    have hlow : g ystar - 1 < g (q (φ n)) := hM n (le_max_left _ _)
    have hup : g (q (φ n)) < -(φ n : ℝ) := hqg (φ n)
    have hφn : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ.id_le n
    have hceil : 1 - g ystar ≤ (n : ℝ) := by
      have h1 : 1 - g ystar ≤ (Nat.ceil (1 - g ystar) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 - g ystar) + 1 : ℕ) ≤ n := le_max_right _ _
      have h3 : ((Nat.ceil (1 - g ystar) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.le_trans (Nat.le_succ _) h2
      linarith
    linarith
  obtain ⟨B, hB⟩ := hB_exists
  have hpen_le (z : Vec d) (hza : ∀ i, a i z ≤ 0) (j : ℕ) (hHj : 0 < H j) :
      highPenalty g a c (H j) z ≤ g z + c * (k : ℝ) / H j := by
    unfold highPenalty
    have hsum_le : ∑ i : Fin k, Real.exp (H j * a i z) ≤ (k : ℝ) := by
      calc ∑ i : Fin k, Real.exp (H j * a i z)
          ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hHj.le (hza i))
        _ = (k : ℝ) := by simp
    have hcH : 0 ≤ c / H j := div_nonneg hc.le hHj.le
    calc g z + c / H j * ∑ i : Fin k, Real.exp (H j * a i z)
        ≤ g z + c / H j * (k : ℝ) := by linarith [mul_le_mul_of_nonneg_left hsum_le hcH]
      _ = g z + c * (k : ℝ) / H j := by ring
  have ha_feas : ∀ i : Fin k, a i x ≤ 0 := by
    intro i
    by_contra hi
    push Not at hi
    let δ := a i x / 2
    have hδ : 0 < δ := half_pos hi
    have ha_tend : Tendsto (fun j => a i (p j)) atTop (𝓝 (a i x)) :=
      (ha_cont i x hxK).tendsto.comp hpK
    have hev_a : ∀ᶠ j in atTop, δ < a i (p j) :=
      ha_tend (isOpen_Ioi.mem_nhds (show δ < a i x by dsimp [δ]; linarith))
    obtain ⟨z0, hz0K, hz0a⟩ := hfeas
    have hcoef_pos : 0 < c * δ ^ 2 / 4 := by positivity
    let T := max 1 ((g z0 + c * (k : ℝ) - B + 1) / (c * δ ^ 2 / 4))
    have hev_H : ∀ᶠ j in atTop, T ≤ H j := hH (Ici_mem_atTop T)
    obtain ⟨j, hj_a, hj_H⟩ := (hev_a.and hev_H).exists
    have hH1 : 1 ≤ H j := le_trans (le_max_left _ _) hj_H
    have hHj : 0 < H j := by linarith
    have hT2 : (g z0 + c * (k : ℝ) - B + 1) / (c * δ ^ 2 / 4) ≤ H j :=
      le_trans (le_max_right _ _) hj_H
    have hquad_big : g z0 + c * (k : ℝ) - B + 1 ≤ (c * δ ^ 2 / 4) * H j := by
      have := mul_le_mul_of_nonneg_left hT2 hcoef_pos.le
      rw [mul_div_cancel₀ _ hcoef_pos.ne'] at this
      linarith
    have hexp_ge : (H j * δ) ^ 2 / 4 ≤ Real.exp (H j * a i (p j)) := by
      have h1 := exp_ge_sq_div_four (H j * δ) (mul_nonneg hHj.le hδ.le)
      have h2 : H j * δ ≤ H j * a i (p j) := mul_le_mul_of_nonneg_left hj_a.le hHj.le
      exact h1.trans (Real.exp_le_exp.mpr h2)
    have hsum_ge : Real.exp (H j * a i (p j)) ≤ ∑ m : Fin k, Real.exp (H j * a m (p j)) :=
      Finset.single_le_sum (fun m _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have hpen_low : B + (c * δ ^ 2 / 4) * H j ≤ highPenalty g a c (H j) (p j) := by
      unfold highPenalty
      have hBpj : B ≤ g (p j) := hB (p j) (hmin j).1
      have hcH_pos : 0 ≤ c / H j := div_nonneg hc.le hHj.le
      have hmul1 : c / H j * ((H j * δ) ^ 2 / 4) ≤ c / H j * ∑ m : Fin k, Real.exp (H j * a m (p j)) :=
        mul_le_mul_of_nonneg_left (hexp_ge.trans hsum_ge) hcH_pos
      have heq_coef : c / H j * ((H j * δ) ^ 2 / 4) = (c * δ ^ 2 / 4) * H j := by
        field_simp [hHj.ne']
      rw [heq_coef] at hmul1
      linarith
    have hpen_up : highPenalty g a c (H j) (p j) ≤ g z0 + c * (k : ℝ) := by
      have h1 := (hmin j).2 z0 hz0K
      have h2 := hpen_le z0 hz0a j hHj
      have hk0 : 0 ≤ c * (k : ℝ) := by positivity
      have hdiv : c * (k : ℝ) / H j ≤ c * (k : ℝ) := div_le_self hk0 hH1
      linarith
    linarith
  refine ⟨hxK, ha_feas, fun z hzK hza => ?_⟩
  by_contra hlt
  push Not at hlt
  let ε := (g x - g z) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  have hev_g : ∀ᶠ j in atTop, g x - ε < g (p j) :=
    hpK.eventually (hg_lsc x hxK (g x - ε) (sub_lt_self (g x) hε))
  let T := max 1 (c * (k : ℝ) / ε)
  have hev_H : ∀ᶠ j in atTop, T ≤ H j := hH (Ici_mem_atTop T)
  obtain ⟨j, hj_g, hj_H⟩ := (hev_g.and hev_H).exists
  have hHj : 0 < H j := by linarith [le_max_left (1 : ℝ) (c * (k : ℝ) / ε)]
  have hH_div : c * (k : ℝ) / H j ≤ ε := by
    have h1 : c * (k : ℝ) / ε ≤ H j := le_trans (le_max_right _ _) hj_H
    have hEq : c * (k : ℝ) = ε * (c * (k : ℝ) / ε) := by field_simp [hε.ne']
    have hmul : ε * (c * (k : ℝ) / ε) ≤ ε * H j := mul_le_mul_of_nonneg_left h1 hε.le
    exact (div_le_iff₀ hHj).mpr (by linarith)
  have hpen_pj : g (p j) ≤ highPenalty g a c (H j) (p j) := by
    unfold highPenalty
    have hsum_nn : 0 ≤ ∑ i : Fin k, Real.exp (H j * a i (p j)) :=
      Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
    have := mul_nonneg (div_nonneg hc.le hHj.le) hsum_nn
    linarith
  have hpen_z := hpen_le z hza j hHj
  have hmin_z := (hmin j).2 z hzK
  dsimp [ε] at hj_g hH_div
  linarith

end Sphere.Proofs
