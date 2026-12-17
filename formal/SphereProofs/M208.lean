import SphereTasks.Part2
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M208Proof

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {S : Set (V d)} {x m : V d}

/-- Carathéodory bounds the number of terms, so the hull is a finite union
of continuous images of compact spaces of nodes and weights. -/
private theorem compact_hull (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  let W (k : ℕ) := Set.Icc (0 : Fin k → ℝ) 1 ∩ {w | ∑ i, w i = 1}
  let P (k : ℕ) := Set.pi Set.univ (fun _ : Fin k => S)
  let Φ (k : ℕ) (p : (Fin k → V d) × (Fin k → ℝ)) := ∑ i, p.2 i • p.1 i
  have heq : convexHull ℝ S = ⋃ k ∈ Set.Iic (d + 1), Φ k '' (P k ×ˢ W k) := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      obtain ⟨ι, hι, z, w, hz, ha, hw, hw₁, hyz⟩ := eq_pos_convex_span_of_mem_convexHull hy
      let e := (Fintype.equivFin ι).symm
      have hk : Fintype.card ι ≤ d + 1 := by
        simpa using ha.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      refine ⟨Fintype.card ι, hk, (z ∘ e, w ∘ e), ⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact fun i _ => hz ⟨e i, rfl⟩
      · exact fun i => (hw (e i)).le
      · intro i
        exact (Finset.single_le_sum (f := w) (fun j _ => (hw j).le)
          (Finset.mem_univ (e i))).trans hw₁.le
      · exact (e.sum_comp w).trans hw₁
      · exact (e.sum_comp (fun j => w j • z j)).trans hyz
    · rintro ⟨k, _, ⟨z, w⟩, ⟨hz, hw, hsum⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (t := Finset.univ) (w := w) (z := z)
        (fun i _ => hw.1 i) hsum (fun i _ => subset_convexHull ℝ S (hz i (Set.mem_univ i)))
  rw [heq]
  refine (Set.finite_Iic _).isCompact_biUnion fun k _ => ?_
  have hW : IsCompact (W k) :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hP : IsCompact (P k) := isCompact_univ_pi fun _ => hS
  exact (hP.prod hW).image (by unfold Φ; fun_prop)

/-- Find the last point on the ray and express the interior point in terms
of the two endpoints. Here q is the weight of the boundary point. -/
private theorem ray_endpoint {C : Set (V d)} (hC : IsCompact C)
    (hm : m ∈ interior C) (hxm : x ≠ m) :
    ∃ p ∈ C, p ∉ interior C ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      m = (1 - q) • x + q • p := by
  let r (s : ℝ) := x + s • (m - x)
  have hr : Continuous r := by unfold r; fun_prop
  have hr₁ : r 1 = m := by simp [r]
  let T := r ⁻¹' C
  have h₁ : (1 : ℝ) ∈ T := by
    change r 1 ∈ C
    rw [hr₁]
    exact interior_subset hm
  have hb : BddAbove T := by
    obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn
      (f := fun y => y - x) (by fun_prop)
    refine ⟨B / ‖m - x‖, fun s hs => ?_⟩
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hxm.symm)
    refine (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_right (le_abs_self s) hp.le).trans ?_)
    simpa only [r, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] using hB (r s) hs
  let t := sSup T
  have ht : r t ∈ C := (hC.isClosed.preimage hr).csSup_mem ⟨1, h₁⟩ hb
  have hfront : r t ∉ interior C := by
    intro hint
    obtain ⟨a, b, ⟨ha, hb'⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((isOpen_interior.preimage hr).mem_nhds (show t ∈ r ⁻¹' interior C from hint))
    obtain ⟨s, hts, hsb⟩ := exists_between hb'
    have hs : r s ∈ interior C := hsub ⟨ha.trans hts, hsb⟩
    have hsT : s ∈ T := by
      change r s ∈ C
      exact interior_subset hs
    exact hts.not_ge (le_csSup hb hsT)
  have ht₁ : 1 < t := by
    refine lt_of_le_of_ne (le_csSup hb h₁) fun h => hfront ?_
    rwa [← h, hr₁]
  have ht₀ := zero_lt_one.trans ht₁
  refine ⟨r t, ht, hfront, t⁻¹, inv_pos.mpr ht₀, inv_lt_one_of_one_lt₀ ht₁, ?_⟩
  unfold r
  rw [sub_smul, one_smul, smul_add, inv_smul_smul₀ ht₀.ne', ← add_assoc,
    sub_add_cancel, add_comm x, sub_add_cancel]

/-- No rank is lost to an extra affine coordinate: subtracting x from
points on the opposite face turns affine independence into linear independence. -/
private theorem face_card {ι : Type} [Fintype ι] {z : ι → V d}
    (ha : AffineIndependent ℝ z) (f : StrongDual ℝ (V d)) {b : ℝ}
    (hz : ∀ i, f (z i) = b) (hx : b < f x) : Fintype.card ι ≤ d := by
  have hi : LinearIndependent ℝ (fun i => z i - x) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have hf := congrArg f hc
    rw [map_sum, map_zero] at hf
    simp_rw [map_smul, smul_eq_mul, map_sub, hz] at hf
    rw [← Finset.sum_mul] at hf
    have hs := (mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr hx.ne)
    simp_rw [smul_sub] at hc
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hs, zero_smul, sub_zero] at hc
    exact ha.eq_zero_of_sum_eq_zero hs hc i (Finset.mem_univ i)
  simpa using hi.fintype_card_le_finrank

end M208Proof

theorem verifiedM208 : M208 := by
  intro d S x m hS hx hm hxm
  obtain ⟨p, hp, hp', q, hq, hq₁, hm'⟩ :=
    M208Proof.ray_endpoint (M208Proof.compact_hull hS) hm hxm
  -- Strict separation on the interior extends weakly to the whole hull.
  have hconv := convex_convexHull ℝ S
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hconv.interior isOpen_interior hp'
  have hmin : ∀ y ∈ S, f p ≤ f y := by
    intro y hy
    apply closure_minimal (fun z hz => (hf z hz).le) (isClosed_Ici.preimage f.continuous)
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨m, hm⟩]
    exact subset_closure (subset_convexHull ℝ S hy)
  have hstrict : f p < f x := by
    refine lt_of_le_of_ne (hmin x hx) fun he => ?_
    have hlt := hf m hm
    rw [hm', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← he] at hlt
    linarith
  -- Every positive term of a representation of p must touch the same face.
  obtain ⟨ι, hι, z, w, hz, ha, hw, hw₁, hbar⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have hzS : ∀ i, z i ∈ S := fun i => hz ⟨i, rfl⟩
  have hzero : ∑ i, w i * (f (z i) - f p) = 0 := by
    have heq := congrArg f hbar
    rw [map_sum] at heq
    simp_rw [map_smul, smul_eq_mul] at heq
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, heq, sub_self]
  have hface : ∀ i, f (z i) = f p := by
    have hn : ∀ i ∈ Finset.univ, 0 ≤ w i * (f (z i) - f p) :=
      fun i _ => mul_nonneg (hw i).le (sub_nonneg.mpr (hmin _ (hzS i)))
    intro i
    have h := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hzero i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hw i).ne')
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, z ∘ e, fun i => q * w (e i), 1 - q, -f p,
    (InnerProductSpace.toDual ℝ _).symm f, M208Proof.face_card ha f hface hstrict,
    sub_pos.mpr hq₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply, ← sub_eq_add_neg]
    exact sub_pos.mpr hstrict
  · intro y hy
    rw [InnerProductSpace.toDual_symm_apply, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (hmin y hy)
  · intro i
    refine ⟨hzS (e i), mul_pos hq (hw _), ?_⟩
    rw [InnerProductSpace.toDual_symm_apply, Function.comp_apply, hface, add_neg_cancel]
  · rw [← Finset.mul_sum, e.sum_comp w, hw₁, mul_one, sub_add_cancel]
  · simp only [Function.comp_apply, mul_smul]
    rw [← Finset.smul_sum, e.sum_comp (fun i => w i • z i), hbar]
    exact hm'

end Sphere.Proofs
