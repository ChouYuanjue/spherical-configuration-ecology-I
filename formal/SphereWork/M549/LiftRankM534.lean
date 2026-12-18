/- Adapted from SphereWork/M543/RankM534.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #831, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.LiftRank

/-!
# M543：由 M534 的接触秩得到满行秩或满列秩

M534 给出编码点 `optEight` 处三组接触行的秩。行数等于秩时各行线性无关；
步距一边取 `{1,2,3,5,6,7}` 时十四行的秩为十三，可从中取出十三条线性无关的行。
再由 `rows_near` 转移到附近构型，并在活跃边集合与行集合相符时得到 `RowFull` 或 `ColFull`。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Proofs.M549Work.Lift
open Sphere Sphere.Tasks

/-- M534 的行集合。 -/
def Srows (I : Set (Fin 8)) : Set (Fin 8 × Fin 8) :=
  {i | i.2 = i.1 + 2 ∨ (i.1 ∈ I ∧ i.2 = i.1 + 1)}

/-- 编码点处的行函数。 -/
def rows8 (I : Set (Fin 8)) (p : Srows I) : {u : Points 8 // Tangent optEight u} → ℝ :=
  fun v => edgeD optEight v.1 p.1.1 p.1.2

theorem contact8Rank_iff (I : Set (Fin 8)) (r : ℕ) :
    contact8Rank I r ↔
      Module.finrank ℝ (Submodule.span ℝ (Set.range (rows8 I))) = r := Iff.rfl

/-- 行数等于秩时编码点处满射。 -/
theorem surj_full {I : Set (Fin 8)} {r : ℕ} [Fintype (Srows I)]
    (hcard : Fintype.card (Srows I) = r) (h : contact8Rank I r) :
    ∀ t : Srows I → ℝ, ∃ u, Tangent optEight u ∧ ∀ p : Srows I,
      edgeD optEight u p.1.1 p.1.2 = t p := by
  have hind : LinearIndependent ℝ (rows8 I) :=
    linearIndependent_iff_card_eq_finrank_span.mpr (hcard.trans ((contact8Rank_iff I r).mp h).symm)
  exact rows_surj (fun p : Srows I => p.1) hind

/-- 取出与秩同数的线性无关行。 -/
theorem surj_sub {I : Set (Fin 8)} {r : ℕ} [Finite (Srows I)] (h : contact8Rank I r) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → Srows I), Fintype.card κ = r ∧
      ∀ t : κ → ℝ, ∃ u, Tangent optEight u ∧ ∀ k, edgeD optEight u (a k).1.1 (a k).1.2 = t k := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (Set.range (rows8 I))
  have hfin : Set.Finite (Set.range (rows8 I)) := Set.finite_range _
  have hbfin : b.Finite := hfin.subset hbsub
  let _ : Fintype b := hbfin.fintype
  choose a ha using fun g : b => hbsub g.2
  have hcomp : rows8 I ∘ a = Subtype.val := funext fun g => ha g
  have hli : LinearIndependent ℝ (rows8 I ∘ a) := by rw [hcomp]; exact hbli
  refine ⟨b, inferInstance, a, ?_, ?_⟩
  · have h1 := finrank_span_eq_card hli
    rw [hcomp, Subtype.range_coe, hbspan, (contact8Rank_iff I r).mp h] at h1
    exact h1.symm
  · exact rows_surj (fun k : b => (a k).1) hli

theorem edgeD_symm (X v : Points 8) (i j : Fin 8) : edgeD X v i j = edgeD X v j i := by
  simp only [edgeD]; rw [real_inner_comm (v i), real_inner_comm (X i)]; ring

/-- 活跃边与行集合相符时得到满行秩。 -/
theorem rowFull_of {Z : Points 8} {M : ℝ} {S : Set (Fin 8 × Fin 8)}
    (hsurj : ∀ t : S → ℝ, ∃ v, Tangent Z v ∧ ∀ q : S, edgeD Z v q.1.1 q.1.2 = t q)
    (hS : ∀ q ∈ S, q.1 ≠ q.2 ∧ ⟪Z q.1, Z q.2⟫ = M)
    (hA : ∀ p : Fin 8 × Fin 8, p.1 < p.2 → ⟪Z p.1, Z p.2⟫ = M → p ∈ S ∨ p.swap ∈ S) :
    RowFull Z M := by
  classical
  intro t
  let t' : S → ℝ := fun q =>
    if h : q.1.1 < q.1.2 then t ⟨q.1, h, (hS q.1 q.2).2⟩
    else t ⟨q.1.swap, lt_of_le_of_ne (not_lt.mp h) (hS q.1 q.2).1.symm,
      by rw [Prod.fst_swap, Prod.snd_swap, real_inner_comm]; exact (hS q.1 q.2).2⟩
  obtain ⟨v, hv, hvt⟩ := hsurj t'
  refine ⟨v, hv, fun p => ?_⟩
  rcases hA p.1 p.2.1 p.2.2 with hp | hp
  · have h := hvt ⟨p.1, hp⟩
    simp only [t', p.2.1, dite_true] at h
    exact h
  · have h := hvt ⟨p.1.swap, hp⟩
    have hn : ¬ p.1.swap.1 < p.1.swap.2 := by
      simp only [Prod.fst_swap, Prod.snd_swap, not_lt]; exact p.2.1.le
    simp only [t', hn, dite_false, Prod.swap_swap] at h
    change edgeD Z v p.1.2 p.1.1 = _ at h
    rw [edgeD_symm] at h
    exact h

/-- 十三条线性无关的活跃行给出满列秩。 -/
theorem colFull_of {Z : Points 8} {M : ℝ} (hZ : Configuration Z) (hfull : FullRank Z)
    {κ : Type} [Fintype κ] (a : κ → Fin 8 × Fin 8) (hcard : Fintype.card κ = 13)
    (hsurj : ∀ t : κ → ℝ, ∃ v, Tangent Z v ∧ ∀ k, edgeD Z v (a k).1 (a k).2 = t k)
    (hact : ∀ k, ((a k).1 < (a k).2 ∧ ⟪Z (a k).1, Z (a k).2⟫ = M) ∨
      ((a k).2 < (a k).1 ∧ ⟪Z (a k).2, Z (a k).1⟫ = M)) :
    ColFull Z M := by
  obtain ⟨L, hinj, hrange⟩ := shape_coordinates hZ hfull
  have hn : ∀ z, normalSlice Z (L z) := normal_of_range hrange
  let Ψ : Vec (2 * 8 - 3) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun x k => edgeD Z (L x) (a k).1 (a k).2
      map_add' := fun x y => by funext k; simp only [map_add, edgeD_add, Pi.add_apply]
      map_smul' := fun r x => by
        funext k; simp only [map_smul, edgeD_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hΨs : Function.Surjective Ψ := by
    intro t
    obtain ⟨v, hv, hvt⟩ := hsurj t
    obtain ⟨w, ω, hw, rfl⟩ := tangent_split hZ hfull hv
    have hwr : w ∈ Set.range L := by rw [hrange]; exact hw
    obtain ⟨x, rfl⟩ := hwr
    refine ⟨x, funext fun k => ?_⟩
    have h := hvt k
    rw [edgeD_add, edgeD_rot, add_zero] at h
    exact h
  have hΨi : Function.Injective Ψ := by
    have hd : Module.finrank ℝ (Vec (2 * 8 - 3)) = Module.finrank ℝ (κ → ℝ) := by
      simp [Vec, hcard]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hΨs
  intro v hv hz
  obtain ⟨w, ω, hw, rfl⟩ := tangent_split hZ hfull hv
  have hwr : w ∈ Set.range L := by rw [hrange]; exact hw
  obtain ⟨x, rfl⟩ := hwr
  have hx : Ψ x = 0 := by
    funext k
    change edgeD Z (L x) (a k).1 (a k).2 = 0
    have hk : edgeD Z (L x + rot Z ω) (a k).1 (a k).2 = 0 := by
      rcases hact k with h | h
      · exact hz ⟨a k, h⟩
      · rw [edgeD_symm]
        exact hz ⟨(a k).swap, h⟩
    rw [edgeD_add, edgeD_rot, add_zero] at hk
    exact hk
  have hx0 : x = 0 := hΨi (by rw [hx, map_zero])
  rw [hx0, map_zero, zero_add]
  exact rot_mem.mp ⟨ω, rfl⟩

end Sphere.Proofs.M549Work.Lift
