import SphereWork.M544.Bases
import SphereWork.M544.Generic

/-!
# M544：曲线点的极限与行集合

曲线点在放宽量趋于零时趋于 `optEight`；数值界 `Good` 与定义域条件在附近成立；
行集合 `{1,2,5,6}` 是显式的十二元有限集。
本文件取自本人在 PR #831（M544）中的 `Facts.lean` 与 `Cases.lean`（删去右端与反棱柱部分）。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M544
open Sphere Sphere.Tasks

theorem inHalf_tendsto {p : ℝ → P4} (hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 base)) :
    Tendsto (fun δ => inHalf (p δ).1 (p δ).2.1 (p δ).2.2.1 (p δ).2.2.2) (𝓝[>] (0 : ℝ))
      (𝓝 optEight) := by
  have h := (inHalf_continuous.tendsto base).comp hp
  simp only [base] at h
  rw [inHalf_base] at h
  exact h

/-- 行在编码点附近保持满射。 -/
theorem rows_eventually {S : Set (Fin 8 × Fin 8)} [Fintype S] [DecidableEq S]
    (hsurj : ∀ t : S → ℝ, ∃ u, Tangent optEight u ∧ ∀ q : S, edgeD optEight u q.1.1 q.1.2 = t q)
    {Z : ℝ → Points 8} (hZ : Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 optEight)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), UnitPoints (Z δ) →
      ∀ t : S → ℝ, ∃ v, Tangent (Z δ) v ∧ ∀ q : S, edgeD (Z δ) v q.1.1 q.1.2 = t q :=
  hZ.eventually (rows_near (fun q : S => q.1) hsurj)

theorem M_lt_one : ∀ᶠ δ in 𝓝[>] (0 : ℝ), codeQ + δ < 1 := by
  have hq := q_bounds
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 - codeQ := eventually_lt_nhds (by linarith)
  filter_upwards [nhdsWithin_le_nhds h] with δ hδ
  linarith

/-! ## 曲线端点 -/

theorem curveV_zero (hM538 : M538) :
    Tendsto (fun δ => curveV (codeQ + δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h2 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hM538.1.mul h2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  field_simp

theorem pair_tendsto {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun δ => ((codeQ + δ, g δ) : ℝ × ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (codeQ, 0)) := by
  have h1 : Tendsto (fun δ : ℝ => codeQ + δ) (𝓝[>] (0 : ℝ)) (𝓝 codeQ) := by
    have hc : Continuous (fun δ : ℝ => codeQ + δ) := continuous_const.add continuous_id
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact h1.prodMk_nhds hg

/-- 曲线点上的数值界、定义域、近端边与编码点附近的行满射。 -/
theorem curve_point_facts {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Good (hA (cpt (codeQ + δ) (g δ))) (hB (cpt (codeQ + δ) (g δ)))
      (hH (cpt (codeQ + δ) (g δ))) (hE (cpt (codeQ + δ) (g δ))) (hC (cpt (codeQ + δ) (g δ)))
      (hS (cpt (codeQ + δ) (g δ))) ∧ 0 < codeQ + δ ∧ 0 < cr (codeQ + δ) (g δ) ∧
      0 < cd (codeQ + δ) (g δ) := by
  have ht := pair_tendsto hg
  filter_upwards [ht.eventually curve_good, ht.eventually curve_dom] with δ h1 h2
  exact ⟨h1, h2⟩

theorem curve_tendsto {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun δ => alongCurve (codeQ + δ) (g δ)) (𝓝[>] (0 : ℝ)) (𝓝 optEight) := by
  have hp : Tendsto (fun δ => cpt (codeQ + δ) (g δ)) (𝓝[>] (0 : ℝ)) (𝓝 base) :=
    cpt_tendsto.comp (pair_tendsto hg)
  have h2 := inHalf_tendsto hp
  exact h2

/-- 步距二的八条边。 -/
def S8 : Finset (Fin 8 × Fin 8) := {(0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 0), (7, 1)}

/-- 加上左端两条近端边。 -/
def S12 : Finset (Fin 8 × Fin 8) := S8 ∪ {(1, 2), (2, 3), (5, 6), (6, 7)}

theorem mem_S12_dec : ∀ p : Fin 8 × Fin 8,
    (p.2 = p.1 + 2 ∨ ((p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 5 ∨ p.1 = 6) ∧ p.2 = p.1 + 1)) ↔ p ∈ S12 := by
  decide

theorem mem_S12 (p : Fin 8 × Fin 8) : p ∈ Srows {1, 2, 5, 6} ↔ p ∈ S12 := by
  simp only [Srows, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact mem_S12_dec p

theorem card_S12 : S12.card = 12 := by decide

end Sphere.Work.M544
