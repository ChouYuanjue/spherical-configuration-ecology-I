import SphereWork.M816.Basic

/-!
# M816：标准排列

镜面 `u` 恰固定一个点、其余点的法向高度绝对值都为 `h` 时，把下标重排成
`e, p₁ ± h u, p₂ ± h u, p₃ ± h u`，其中 `e` 与各 `pₖ` 都在镜面内。
驻定前提对重标号不变（能量对下标置换不变）。
-/

noncomputable section
open scoped RealInnerProductSpace Topology

namespace Sphere.Work.M816
open Sphere Sphere.Tasks

theorem setup {X : Points 7} {u : E} (hX : Configuration X) (hM : Mirror X u)
    (h1 : (fixed X u).ncard = 1) (hE : equiHeight X u) :
    ∃ (σ : Equiv.Perm (Fin 7)) (e p1 p2 p3 : E) (h : ℝ), 0 < h ∧ ⟪e, u⟫ = 0 ∧
      ⟪p1, u⟫ = 0 ∧ ⟪p2, u⟫ = 0 ∧ ⟪p3, u⟫ = 0 ∧ X ∘ σ = canon e p1 p2 p3 u h := by
  classical
  obtain ⟨hu1, hpres⟩ := hM
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  obtain ⟨τ, hτ⟩ := index_of_preserves X _ hpres
  have hinv : Function.Involutive τ := invol_of hX.1 (refl_invol u huu) hτ
  obtain ⟨x0, hx0⟩ := Set.ncard_eq_one.mp h1
  have hx0mem : x0 ∈ fixed X u := by rw [hx0]; rfl
  obtain ⟨⟨i0, hi0⟩, hrx0⟩ := hx0mem
  have hzero : ∀ i, ⟪X i, u⟫ = 0 ↔ i = i0 := by
    intro i
    constructor
    · intro h
      have hm : X i ∈ fixed X u := ⟨⟨i, rfl⟩, (refl_fix_iff u _ huu).mpr h⟩
      rw [hx0, Set.mem_singleton_iff, ← hi0] at hm
      exact hX.1 hm
    · rintro rfl
      rw [hi0]; exact (refl_fix_iff u _ huu).mp hrx0
  have hfix : ∀ i, τ i = i ↔ i = i0 := by
    intro i
    rw [← hzero i, ← refl_fix_iff u _ huu, ← hτ]
    exact ⟨fun h => by rw [h], fun h => hX.1 h⟩
  obtain ⟨h, hpos, hh⟩ := hE
  have hτu : ∀ i, ⟪X (τ i), u⟫ = -⟪X i, u⟫ := fun i => by
    rw [hτ]; exact refl_inner_u u _ huu
  have pos : ∀ x, x ≠ i0 → ∃ y, (y = x ∨ y = τ x) ∧ ⟪X y, u⟫ = h := by
    intro x hx
    rcases hh x with h0 | h0
    · exact absurd ((hzero x).mp h0) hx
    · rcases (abs_eq hpos.le).mp h0 with e | e
      · exact ⟨x, Or.inl rfl, e⟩
      · exact ⟨τ x, Or.inr rfl, by rw [hτu, e, neg_neg]⟩
  have ne0 : ∀ x y, (y = x ∨ y = τ x) → x ≠ i0 → y ≠ i0 := by
    intro x y hy hx
    rcases hy with rfl | rfl
    · exact hx
    · intro e
      exact hx (by rw [← hinv x, e, (hfix i0).mpr rfl])
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := exists_pairs τ hinv i0
  obtain ⟨a', ha', hta⟩ := pos a ha
  obtain ⟨b', hb', htb⟩ := pos b hb
  obtain ⟨c', hc', htc⟩ := pos c hc
  have hinj := G_inj τ hinv i0 hfix (ne0 a a' ha' ha) (ne0 b b' hb' hb) (ne0 c c' hc' hc)
    (hab.of_rep hinv ha' hb') (hac.of_rep hinv ha' hc') (hbc.of_rep hinv hb' hc')
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  have hproj : ∀ y, ⟪X y, u⟫ = h → ⟪X y - h • u, u⟫ = 0 := fun y hy => by
    rw [inner_sub_left, real_inner_smul_left, hy, huu]; ring
  have hpair : ∀ y, ⟪X y, u⟫ = h → X (τ y) = (X y - h • u) + (-h) • u := fun y hy => by
    rw [hτ, reflection, hy]; module
  refine ⟨σ, X i0, X a' - h • u, X b' - h • u, X c' - h • u, h, hpos, (hzero i0).mpr rfl,
    hproj a' hta, hproj b' htb, hproj c' htc, ?_⟩
  funext i
  fin_cases i
  · rfl
  · show X a' = (X a' - h • u) + h • u
    abel
  · exact hpair a' hta
  · show X b' = (X b' - h • u) + h • u
    abel
  · exact hpair b' htb
  · show X c' = (X c' - h • u) + h • u
    abel
  · exact hpair c' htc

/-- 标准排列由构型、中心化得到的基本数据。 -/
theorem canon_props {e p1 p2 p3 u : E} {h : ℝ} (hu : ⟪u, u⟫ = 1)
    (h1 : ⟪p1, u⟫ = 0) (h2 : ⟪p2, u⟫ = 0) (h3 : ⟪p3, u⟫ = 0)
    (hY : Configuration (canon e p1 p2 p3 u h)) (hC : Centered (canon e p1 p2 p3 u h)) :
    ⟪e, e⟫ = 1 ∧ ⟪p1, p1⟫ = 1 - h ^ 2 ∧ ⟪p2, p2⟫ = 1 - h ^ 2 ∧ ⟪p3, p3⟫ = 1 - h ^ 2 ∧
      e + (2 : ℝ) • (p1 + p2 + p3) = 0 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 := by
  have hn : ∀ i, ⟪canon e p1 p2 p3 u h i, canon e p1 p2 p3 u h i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hY.2 i]; norm_num
  have n0 := hn 0
  have n1 := hn 1
  have n3 := hn 3
  have n5 := hn 5
  simp only [canon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at n0 n1 n3 n5
  rw [inner_pm hu h1 h1] at n1
  rw [inner_pm hu h2 h2] at n3
  rw [inner_pm hu h3 h3] at n5
  have hinj := hY.1
  refine ⟨n0, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · have hs : ∑ i, canon e p1 p2 p3 u h i = 0 := hC
    rw [Fin.sum_univ_seven] at hs
    simp only [canon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs
    rw [← hs]
    module
  · intro e12
    have : canon e p1 p2 p3 u h 1 = canon e p1 p2 p3 u h 3 := by
      simp only [canon, Matrix.cons_val_one, Matrix.cons_val, e12]
    exact absurd (hinj this) (by decide)
  · intro e13
    have : canon e p1 p2 p3 u h 1 = canon e p1 p2 p3 u h 5 := by
      simp only [canon, Matrix.cons_val_one, Matrix.cons_val, e13]
    exact absurd (hinj this) (by decide)
  · intro e23
    have : canon e p1 p2 p3 u h 3 = canon e p1 p2 p3 u h 5 := by
      simp only [canon, Matrix.cons_val, e23]
    exact absurd (hinj this) (by decide)

/-! ## 驻定前提 -/

/-- 保持构型、中心化、镜面与各点法向高度的可微曲线上能量导数为零。 -/
def Stat (f : ℝ → ℝ) (Y : Points 7) (u : E) : Prop :=
  ∀ γ : ℝ → Points 7, γ 0 = Y → DifferentiableAt ℝ γ 0 →
    (∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ t) ∧ Centered (γ t) ∧ Mirror (γ t) u ∧
      ∀ i, ⟪γ t i, u⟫ = ⟪Y i, u⟫) →
    HasDerivAt (fun t => Energy (dot f) (γ t)) 0 0

theorem range_perm (Z : Points 7) (σ : Equiv.Perm (Fin 7)) : Set.range (Z ∘ σ) = Set.range Z :=
  σ.surjective.range_comp Z

theorem stat_perm {f : ℝ → ℝ} {X : Points 7} {u : E} (hS : Stat f X u)
    (σ : Equiv.Perm (Fin 7)) : Stat f (X ∘ σ) u := by
  intro γ h0 hd hev
  let γ' : ℝ → Points 7 := fun t => γ t ∘ σ.symm
  have h0' : γ' 0 = X := by
    funext i; simp only [γ', h0, Function.comp, Equiv.apply_symm_apply]
  have hd' : DifferentiableAt ℝ γ' 0 :=
    differentiableAt_pi.mpr fun i => (differentiableAt_pi.mp hd) (σ.symm i)
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ' t) ∧ Centered (γ' t) ∧
      Mirror (γ' t) u ∧ ∀ i, ⟪γ' t i, u⟫ = ⟪X i, u⟫ := by
    filter_upwards [hev] with t ⟨hc, hz, hm, hh⟩
    refine ⟨⟨hc.1.comp σ.symm.injective, fun i => hc.2 _⟩, ?_, ?_, fun i => ?_⟩
    · show ∑ i, γ t (σ.symm i) = 0
      rw [Equiv.sum_comp σ.symm (fun i => γ t i)]
      exact hz
    · refine ⟨hm.1, ?_⟩
      unfold Preserves
      rw [range_perm]
      exact hm.2
    · show ⟪γ t (σ.symm i), u⟫ = ⟪X i, u⟫
      rw [hh]
      simp only [Function.comp, Equiv.apply_symm_apply]
  have := hS γ' h0' hd' hev'
  have heq : (fun t => Energy (dot f) (γ' t)) = fun t => Energy (dot f) (γ t) := by
    funext t
    exact energy_perm (dot f) (dot_symm f) (γ t) σ.symm
  rwa [heq] at this

end Sphere.Work.M816
