import SphereWork.M574.Limit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M574.HeronStep

open Sphere Sphere.Tasks
open Sphere.Work.M574.Heron
open Sphere.Work.M574.RowDiff
open Sphere.Work.M574.ParityEdge
open Sphere.Work.M574.Limit

/-- The limit of the three deficit combinations `R_b+R_c-R_a`. -/
def sigmaR (R : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  (∑ b : Fin 3, R b) - 2 * R a

/-- `q - t_a^0 = (sum_b r_b) - 2 r_a` for the parity remainders. -/
lemma sigma_eq_remainder_sum (q : ℝ) (X : Points 8) (a : Fin 3) :
    q - parityT0 X a = (∑ b : Fin 3, parityR q X b) - 2 * parityR q X a := by
  fin_cases a <;> simp [parityT0, parityR, Fin.sum_univ_three] <;> ring


/-- Base-configuration version of the deficit limit: when `sigmaR R a = 0`,
the direction-`a` edge deficits of the parity projection divided by `ε`
tend to zero. -/
lemma base_deficit_tendsto_zero
    (P : ℕ → Points 8) (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n)
    (R : Fin 3 → ℝ)
    (hPfix : ∀ n, parityProjection (P n) = P n)
    (hR : ∀ a : Fin 3,
      Tendsto (fun n => parityR (1/3 - ε n) (P n) a / ε n) atTop (𝓝 (R a)))
    (a : Fin 3) (hσ : sigmaR R a = 0) (i : Fin 4) :
    Tendsto (fun n => ((1/3 - ε n) -
      ⟪P n (cubeEdgeL i), P n (cubeEdgeR a i)⟫) / ε n) atTop (𝓝 0) := by
  have hsumR : Tendsto
      (fun n => (∑ b : Fin 3, parityR (1/3 - ε n) (P n) b / ε n) -
        2 * (parityR (1/3 - ε n) (P n) a / ε n))
      atTop (𝓝 ((∑ b : Fin 3, R b) - 2 * R a)) := by
    have hs : Tendsto (fun n => ∑ b : Fin 3, parityR (1/3 - ε n) (P n) b / ε n)
        atTop (𝓝 (∑ b : Fin 3, R b)) := by
      have := ((hR 0).add (hR 1)).add (hR 2)
      simpa [Fin.sum_univ_three, add_assoc] using this
    exact hs.sub ((hR a).const_mul 2)
  have hrew : ∀ n,
      ((1/3 - ε n) - ⟪P n (cubeEdgeL i), P n (cubeEdgeR a i)⟫) / ε n =
        (∑ b : Fin 3, parityR (1/3 - ε n) (P n) b / ε n) -
          2 * (parityR (1/3 - ε n) (P n) a / ε n) := by
    intro n
    have hinner := inner_parityProjection_edge_eq_t0 (P n) a i
    have hinner' : ⟪P n (cubeEdgeL i), P n (cubeEdgeR a i)⟫ = parityT0 (P n) a := by
      have hfix_inner : ⟪P n (cubeEdgeL i), P n (cubeEdgeR a i)⟫ =
          ⟪parityProjection (P n) (cubeEdgeL i),
            parityProjection (P n) (cubeEdgeR a i)⟫ := by
        rw [hPfix n]
      rw [hfix_inner]
      exact hinner
    have hsig_eq := sigma_eq_remainder_sum (1/3 - ε n) (P n) a
    rw [hinner', hsig_eq, sub_div, Finset.sum_div]
    ring
  have h0 : Tendsto
      (fun n => (∑ b : Fin 3, parityR (1/3 - ε n) (P n) b / ε n) -
        2 * (parityR (1/3 - ε n) (P n) a / ε n))
      atTop (𝓝 0) := by
    have hlim : (∑ b : Fin 3, R b) - 2 * R a = 0 := by
      simpa [sigmaR] using hσ
    simpa [hlim] using hsumR
  have hcongr : (fun n => ((1/3 - ε n) -
      ⟪P n (cubeEdgeL i), P n (cubeEdgeR a i)⟫) / ε n) =
      (fun n => (∑ b : Fin 3, parityR (1/3 - ε n) (P n) b / ε n) -
        2 * (parityR (1/3 - ε n) (P n) a / ε n)) := by
    funext n; exact hrew n
  rw [hcongr]
  exact h0

/-- Version of `two_cubeRow_zero_of_limits` taking the base-deficit limits as
explicit hypotheses (no idempotence of the parity projection needed). -/
lemma two_cubeRow_zero_of_limits_of_base
    (P Y W : ℕ → Points 8) (Wlim : Points 8) (ε : ℕ → ℝ)
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hY : ∀ n i, Y n i = P n i + ε n • W n i)
    (hP : ∀ i : Fin 8, Tendsto (fun n => P n i) atTop (𝓝 (cubeRep i)))
    (hW : ∀ i : Fin 8, Tendsto (fun n => W n i) atTop (𝓝 (Wlim i)))
    (hmax : ∀ (n : ℕ) (i j : Fin 8), i < j → ⟪Y n i, Y n j⟫ ≤ 1/3 - ε n)
    (A R D : Fin 3 → ℝ)
    (hA : ∀ a : Fin 3,
      Tendsto (fun n => cubeA (P n) a / ε n) atTop (𝓝 (A a)))
    (hR : ∀ a : Fin 3,
      Tendsto (fun n => parityR (1/3 - ε n) (P n) a / ε n) atTop (𝓝 (R a)))
    (hD : ∀ a : Fin 3,
      Tendsto (fun n => cubeD (P n) a / Real.sqrt (ε n)) atTop (𝓝 (D a)))
    (hAsum : ∑ a : Fin 3, A a = 0)
    (hAnorm : ∑ a : Fin 3, (A a)^2 = 6)
    (hAmin : ∀ a : Fin 3, -2 ≤ A a)
    (hRnonneg : ∀ a : Fin 3, 0 ≤ R a)
    (hDsum : ∑ a : Fin 3, D a = 0)
    (hRtri : R 0 ≤ R 1 + R 2 ∧ R 1 ≤ R 0 + R 2 ∧ R 2 ≤ R 0 + R 1)
    (hPbase : ∀ a : Fin 3, sigmaR R a = 0 → ∀ i : Fin 4,
      Tendsto (fun n => ((1/3 - ε n) -
        ⟪P n (cubeEdgeL i), P n (cubeEdgeR a i)⟫) / ε n) atTop (𝓝 0))
    (hsum : ∀ a : Fin 3, sigmaR R a = 0 → Tendsto
      (fun n => (∑ i : Fin 4,
        ((1/3 - ε n) - ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫)) / ε n)
      atTop (𝓝 0)) :
    ∃ a b : Fin 3, a ≠ b ∧
      (∀ i : Fin 4, cubeRow a Wlim i = 0) ∧
      (∀ i : Fin 4, cubeRow b Wlim i = 0) := by
  have hDrel := limit_D_sq_eq P ε hε0 hε A R D hA hR hD
  have hsig := heron_limit_classification A R D hAsum hAnorm hAmin hRnonneg
    hDsum hDrel hRtri
  have hrow_of_sigma : ∀ a : Fin 3, sigmaR R a = 0 →
      ∀ i : Fin 4, cubeRow a Wlim i = 0 := by
    intro a hσ
    exact cubeRow_eq_zero_of_parity_deficit P Y W Wlim ε hε0 hε hY hP hW hmax a
      (hPbase a hσ) (hsum a hσ)
  have hσ0 : R 1 + R 2 - R 0 = sigmaR R 0 := by simp [sigmaR, Fin.sum_univ_three]; ring
  have hσ1 : R 0 + R 2 - R 1 = sigmaR R 1 := by simp [sigmaR, Fin.sum_univ_three]; ring
  have hσ2 : R 0 + R 1 - R 2 = sigmaR R 2 := by simp [sigmaR, Fin.sum_univ_three]; ring
  rcases hsig with h | h | h
  · refine ⟨0, 1, by decide, hrow_of_sigma 0 ?_, hrow_of_sigma 1 ?_⟩
    · rw [← hσ0]; exact h.1
    · rw [← hσ1]; exact h.2
  · refine ⟨0, 2, by decide, hrow_of_sigma 0 ?_, hrow_of_sigma 2 ?_⟩
    · rw [← hσ0]; exact h.1
    · rw [← hσ2]; exact h.2
  · refine ⟨1, 2, by decide, hrow_of_sigma 1 ?_, hrow_of_sigma 2 ?_⟩
    · rw [← hσ1]; exact h.1
    · rw [← hσ2]; exact h.2

/-- Direction-3 endpoint: the scaling-limit Heron classification supplies two
directions whose row differences vanish. -/
theorem two_cubeRow_zero_of_limits
    (P Y W : ℕ → Points 8) (Wlim : Points 8) (ε : ℕ → ℝ)
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hY : ∀ n i, Y n i = P n i + ε n • W n i)
    (hP : ∀ i : Fin 8, Tendsto (fun n => P n i) atTop (𝓝 (cubeRep i)))
    (hW : ∀ i : Fin 8, Tendsto (fun n => W n i) atTop (𝓝 (Wlim i)))
    (hmax : ∀ (n : ℕ) (i j : Fin 8), i < j → ⟪Y n i, Y n j⟫ ≤ 1/3 - ε n)
    (hPfix : ∀ n, parityProjection (P n) = P n)
    (A R D : Fin 3 → ℝ)
    (hA : ∀ a : Fin 3,
      Tendsto (fun n => cubeA (P n) a / ε n) atTop (𝓝 (A a)))
    (hR : ∀ a : Fin 3,
      Tendsto (fun n => parityR (1/3 - ε n) (P n) a / ε n) atTop (𝓝 (R a)))
    (hD : ∀ a : Fin 3,
      Tendsto (fun n => cubeD (P n) a / Real.sqrt (ε n)) atTop (𝓝 (D a)))
    (hAsum : ∑ a : Fin 3, A a = 0)
    (hAnorm : ∑ a : Fin 3, (A a)^2 = 6)
    (hAmin : ∀ a : Fin 3, -2 ≤ A a)
    (hRnonneg : ∀ a : Fin 3, 0 ≤ R a)
    (hDsum : ∑ a : Fin 3, D a = 0)
    (hRtri : R 0 ≤ R 1 + R 2 ∧ R 1 ≤ R 0 + R 2 ∧ R 2 ≤ R 0 + R 1)
    (hsum : ∀ a : Fin 3, sigmaR R a = 0 → Tendsto
      (fun n => (∑ i : Fin 4,
        ((1/3 - ε n) - ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫)) / ε n)
      atTop (𝓝 0)) :
    ∃ a b : Fin 3, a ≠ b ∧
      (∀ i : Fin 4, cubeRow a Wlim i = 0) ∧
      (∀ i : Fin 4, cubeRow b Wlim i = 0) := by
  exact two_cubeRow_zero_of_limits_of_base P Y W Wlim ε hε0 hε hY hP hW hmax
    A R D hA hR hD hAsum hAnorm hAmin hRnonneg hDsum hRtri
    (fun a hσ i => base_deficit_tendsto_zero P ε hε0 R hPfix hR a hσ i) hsum

end Sphere.Work.M574.HeronStep
