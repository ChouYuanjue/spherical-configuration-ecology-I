/- Adapted from SphereWork/M537/Final.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. The parameter neighborhoods are uniform for a varying spectrum. -/
import SphereWork.M549.Uniform
import SphereWork.M549.Reduce

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology
namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

namespace Family
variable {ℓ : ℝ} (P : Family ℓ)

/-- 离编码 `Cδ` 以内的约束极小者是 `inHalf`。 -/
theorem uniform_half (hM535 : M535) (hM519 : M519) (C : ℝ) (hC : 0 < C) : ∃ C2 : ℝ, 0 < C2 ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ X : Points 8, capMin (P.g δ) (codeQ + δ) X → (∀ i, ‖optEight i - X i‖ ≤ C * δ) →
      ∃ u v ψ : ℝ, |u| + |v| + |ψ| ≤ C2 * δ ∧ shape X = shape (inHalf (codeQ + δ) u v ψ) := by
  obtain ⟨m, hm, ρ, hρ, evNear⟩ := P.uniform_near hM535 hM519
  obtain ⟨ε, hε, KF, hKF0, hgood, evF⟩ := P.uniform_energy
  obtain ⟨hC1, hC2, hC3, hC4⟩ := cd_C_ball hgood
  obtain ⟨K1, hK10, hK1⟩ := D2_bound hε hC1
  obtain ⟨K2, hK20, hK2⟩ := D2_bound hε hC2
  obtain ⟨K3, hK30, hK3⟩ := D2_bound hε hC3
  obtain ⟨K4, hK40, hK4⟩ := D2_bound hε hC4
  set K := KF + K1 + K2 + K3 + K4 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨Ku, hKu, ru, hru, hlu⟩ := lip_parU
  obtain ⟨Kψ, hKψ, rψ, hrψ, hlψ⟩ := lip_parPsi
  let B := fun (δ : ℝ) (X : Points 8) =>
      (∀ M, codeQ ≤ M → M < 1 → capMin (P.g δ) M X → ∀ i, ⟪X i, X (i + 2)⟫ = M) ∧
      (sv X ≠ 0 ∧ dv X ≠ 0 ∧ 0 < ⟪X 2, cross (f3v X) (f1v X)⟫) ∧
      dist (nrm X) optEight < ρ / 2
  have ev : ∀ᶠ p in 𝓝 ((0:ℝ),optEight), B p.1 p.2 := by
    have snd := continuous_snd.tendsto ((0:ℝ),optEight)
    filter_upwards [P.uniform_edges hM535 hM519,snd.eventually near_frame,
      (nrm_tendsto.comp snd) (Metric.ball_mem_nhds optEight (by linarith : (0 : ℝ) < ρ / 2))]
      with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r1, hr1, ev1⟩ := uniform_at (P := B) ev
  set Kp := 2 * Ku * (1 + C) + Kψ * (1 + 15 * C) with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  refine ⟨Kp + 1, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ev_mul_lt C hr1,
    ev_mul_lt C (by norm_num : (0 : ℝ) < 1 / 10), ev_mul_lt 1 (by norm_num : (0 : ℝ) < 1 / 100),
    ev_mul_lt (13 * C) (by linarith : 0 < ρ / 4), ev_mul_lt 1 hru, ev_mul_lt C hru,
    ev_mul_lt (1 + 15 * C) hrψ, ev_mul_lt 1 (by linarith : 0 < ε / 2),
    ev_mul_lt Kp (by linarith : 0 < ε / 2), ev_mul_lt (169 * C ^ 2) (by norm_num : (0 : ℝ) < 2),
    ev_mul_lt (K * Kp ^ 2) one_pos, ev_mul_lt (K * Kp ^ 2) hm,
    evNear.filter_mono nhdsWithin_le_nhds, evF.filter_mono nhdsWithin_le_nhds,
    ev1.filter_mono nhdsWithin_le_nhds, P.spectrum.filter_mono nhdsWithin_le_nhds]
    with δ hδ d1 d2 d3 d4 d5a d5b d6 d7a d7b d8 d9 d10 hnear ⟨hF, hKF⟩ hX1 hspec
  obtain ⟨_, _, w, lam, c, _, hf⟩ := hspec
  intro X hcap hXO
  have hδ' : 0 < δ := hδ
  obtain ⟨u, v, ψ, hb, hsh⟩ := half_step hf hnear hε hgood hF hC1 hC2 hC3 hC4 hK0
    (fun y hy => (hKF y hy).trans (by linarith)) (fun y hy => (hK1 y hy).trans (by linarith))
    (fun y hy => (hK2 y hy).trans (by linarith)) (fun y hy => (hK3 y hy).trans (by linarith))
    (fun y hy => (hK4 y hy).trans (by linarith)) hlu hlψ hKu hKψ hX1 hC hδ' d1 d2
    (by linarith) d4 (by linarith) d5b d6 (by linarith) d7b d8 d9 d10 hcap hXO
  have hle : (2 * Ku * (1 + C) + Kψ * (1 + 15 * C)) * δ ≤ (Kp + 1) * δ :=
    mul_le_mul_of_nonneg_right (by linarith) hδ'.le
  exact ⟨u, v, ψ, hb.trans hle, hsh⟩

theorem localize_half (hM519 : M519) (hM534 : M534) (hM535 : M535) :
    ∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ X : Points 8, capMin (P.g δ) (codeQ + δ) X →
        ∃ u v ψ : ℝ, 0 ≤ v ∧ v ≤ u ∧ |u| + |v| + |ψ| ≤ C * δ ∧
          shape X = shape (inHalf (codeQ + δ) u v ψ) := by
  obtain ⟨C, hC, hloc⟩ := localize hM519 hM534
  obtain ⟨C2, hC2, hhalf⟩ := P.uniform_half hM535 hM519 C hC
  refine ⟨C2, hC2, ?_⟩
  filter_upwards [hloc, hhalf] with δ hl hh
  intro X hcap
  obtain ⟨Q, σ, hQ⟩ := hl X hcap.1 hcap.2.1
  have hsh : shape (fun i => Q (X (σ i))) = shape X := shape_of_pts Q σ (fun i => rfl)
  have hcap' : capMin (P.g δ) (codeQ + δ) (fun i => Q (X (σ i))) := capMin_shape hcap hsh.symm
  obtain ⟨u, v, ψ, hb, hs⟩ := hh _ hcap' hQ
  obtain ⟨u',v',ψ',h1,h2,h3,h4⟩ := reduce (codeQ+δ) u v ψ
  exact ⟨u',v',ψ',h1,h2,h3.le.trans hb,hsh.symm.trans (hs.trans h4)⟩

end Family

end Sphere.Proofs.M549Work
