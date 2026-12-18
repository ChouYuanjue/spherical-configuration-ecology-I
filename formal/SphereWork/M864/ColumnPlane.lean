import SphereWork.M864.RankBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A plane obstruction for three pointwise orthogonal columns with equal
norms on the first two: if all images lie in a fixed plane, the joint
column map has rank at most two. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators
set_option maxHeartbeats 1600000

/-- Generic version of `colMap` for an arbitrary target space. -/
def colMapG {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (l : Fin 3 → U →ₗ[ℝ] V) : U →ₗ[ℝ] (Fin 3 → V) where
  toFun u i := l i u
  map_add' u v := by funext i; exact (l i).map_add u v
  map_smul' c u := by funext i; exact (l i).map_smul c u

@[simp] lemma colMapG_apply {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (l : Fin 3 → U →ₗ[ℝ] V) (u : U) (i : Fin 3) :
    colMapG l u i = l i u := rfl

lemma colMapG_ker {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (l : Fin 3 → U →ₗ[ℝ] V) (u : U) :
    u ∈ (colMapG l).ker ↔ ∀ i, l i u = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i; exact congrFun h i
  · intro h; funext i; exact h i

/-- Two orthogonal nonzero vectors are linearly independent. -/
lemma linearIndependent_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ⟪x, y⟫ = 0) :
    LinearIndependent ℝ ![x, y] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • x + g 1 • y = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have h0 : g 0 = 0 := by
    have hinner := congrArg (fun z : V => ⟪z, x⟫) hsum
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
      hxy, real_inner_comm x y, mul_zero, add_zero] at hinner
    exact (mul_eq_zero.mp hinner).resolve_right (fun h => hx (inner_self_eq_zero.mp h))
  have h1 : g 1 = 0 := by
    have hinner := congrArg (fun z : V => ⟪z, y⟫) hsum
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
      hxy, zero_mul, zero_add] at hinner
    exact (mul_eq_zero.mp (by simpa using hinner)).resolve_right
      (fun h => hy (inner_self_eq_zero.mp h))
  intro i; fin_cases i
  · exact h0
  · exact h1

/-- Two independent vectors in a two-dimensional inner product space span it. -/
lemma span_pair_eq_top_of_finrank_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2) {x y : V} (hli : LinearIndependent ℝ ![x, y]) :
    Submodule.span ℝ ({x, y} : Set V) = ⊤ := by
  have himg : Set.range ![x, y] = ({x, y} : Set V) := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← himg]
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]

/-- A vector orthogonal to a spanning pair vanishes. -/
lemma eq_zero_of_orth_span_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z : V} (hsp : Submodule.span ℝ ({x, y} : Set V) = ⊤)
    (hxz : ⟪x, z⟫ = 0) (hyz : ⟪y, z⟫ = 0) : z = 0 := by
  have hz : z ∈ (Submodule.span ℝ ({x, y} : Set V))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem w hw => rcases hw with rfl | rfl <;> assumption
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  rw [hsp] at hz
  rw [Submodule.top_orthogonal_eq_bot] at hz
  simpa using hz

/-- Reindexing a triple of column maps by a permutation of `Fin 3` does not
change the dimension of the joint range. -/
lemma finrank_colMap_triple {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (l : Fin 3 → U →ₗ[ℝ] E) (a b c : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Module.finrank ℝ (colMap ![l a, l b, l c]).range =
      Module.finrank ℝ (colMap l).range := by
  classical
  have hker : (colMap ![l a, l b, l c]).ker = (colMap l).ker := by
    ext u
    rw [colMap_ker, colMap_ker]
    constructor
    · intro h j
      have hj : j = a ∨ j = b ∨ j = c := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          simp_all <;> fin_cases j <;> simp_all
      rcases hj with rfl | rfl | rfl
      · simpa using h 0
      · simpa using h 1
      · simpa using h 2
    · intro h i
      fin_cases i <;> simp [h]
  have h1 := LinearMap.finrank_range_add_finrank_ker (colMap ![l a, l b, l c])
  have h2 := LinearMap.finrank_range_add_finrank_ker (colMap l)
  rw [hker] at h1
  omega

/-- The orthogonal complement of a line in `E` has dimension two. -/
lemma finrank_orth_singleton {u0 : E} (hu0 : u0 ≠ 0) :
    Module.finrank ℝ ((Submodule.span ℝ {u0})ᗮ) = 2 := by
  have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u0}) (𝕜 := ℝ)
  rw [finrank_span_singleton (K := ℝ) (V := E) (v := u0) hu0, finrank_euclideanSpace_fin] at h
  omega

/-- If all images of three pointwise orthogonal columns (with the first two of
equal norm) lie in a fixed plane, the joint column map has rank at most two. -/
lemma plane_rank_le_two {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (l : Fin 3 → U →ₗ[ℝ] E)
    (horth : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪l i u, l j u⟫ = 0)
    (heq : ∀ u, ⟪l 0 u, l 0 u⟫ = ⟪l 1 u, l 1 u⟫)
    {u0 : E} (hu0 : u0 ≠ 0)
    (hperp : ∀ i u, ⟪l i u, u0⟫ = 0) :
    Module.finrank ℝ (colMap l).range ≤ 2 := by
  classical
  let P : Submodule ℝ E := (Submodule.span ℝ {u0})ᗮ
  have hPdim : Module.finrank ℝ P = 2 := finrank_orth_singleton hu0
  have hmemP : ∀ (i : Fin 3) (u : U), l i u ∈ P := by
    intro i u
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    rw [real_inner_smul_left, real_inner_comm (l i u) u0, hperp i u, mul_zero]
  let lP : Fin 3 → U →ₗ[ℝ] P := fun i =>
    { toFun := fun u => ⟨l i u, hmemP i u⟩
      map_add' := by intro u v; apply Subtype.ext; exact (l i).map_add u v
      map_smul' := by intro c u; apply Subtype.ext; exact (l i).map_smul c u }
  have hlP_apply : ∀ (i : Fin 3) (u : U), (lP i u : E) = l i u := fun i u => rfl
  have horthP : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪lP i u, lP j u⟫ = 0 := by
    intro i j hij u
    change ⟪(lP i u : E), (lP j u : E)⟫ = 0
    rw [hlP_apply, hlP_apply]
    exact horth i j hij u
  have heqP : ∀ u, ⟪lP 0 u, lP 0 u⟫ = ⟪lP 1 u, lP 1 u⟫ := by
    intro u
    change ⟪(lP 0 u : E), (lP 0 u : E)⟫ = ⟪(lP 1 u : E), (lP 1 u : E)⟫
    rw [hlP_apply, hlP_apply]
    exact heq u
  have hker : (colMapG lP).ker = (colMap l).ker := by
    ext u
    rw [colMapG_ker, colMap_ker]
    constructor
    · intro h i
      have := congrArg (fun x : P => (x : E)) (h i)
      simpa [hlP_apply] using this
    · intro h i
      apply Subtype.ext
      simpa [hlP_apply] using h i
  have hrank_eq : Module.finrank ℝ (colMapG lP).range =
      Module.finrank ℝ (colMap l).range := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (colMapG lP)
    have h2 := LinearMap.finrank_range_add_finrank_ker (colMap l)
    rw [hker] at h1
    omega
  rw [← hrank_eq]
  let L0 : U →ₗ[ℝ] P := lP 0
  let L1 : U →ₗ[ℝ] P := lP 1
  let L2 : U →ₗ[ℝ] P := lP 2
  have hker01 : ∀ u, L0 u = 0 ↔ L1 u = 0 := by
    intro u
    constructor
    · intro h
      have hh := heqP u
      rw [h, inner_zero_left] at hh
      exact inner_self_eq_zero.mp hh.symm
    · intro h
      have hh := heqP u
      rw [h, inner_zero_left] at hh
      exact inner_self_eq_zero.mp hh
  have hrange_le : Module.finrank ℝ L0.range ≤ 2 := by
    have h := Submodule.finrank_le L0.range
    rwa [hPdim] at h
  have hkerCol : (colMapG lP).ker = L0.ker ⊓ L2.ker := by
    ext u
    rw [colMapG_ker]
    constructor
    · intro h
      exact ⟨LinearMap.mem_ker.mpr (h 0), LinearMap.mem_ker.mpr (h 2)⟩
    · rintro ⟨h0, h2⟩ i
      fin_cases i
      · exact LinearMap.mem_ker.mp h0
      · exact (hker01 u).mp (LinearMap.mem_ker.mp h0)
      · exact LinearMap.mem_ker.mp h2
  -- Case rank L0 = 0
  by_cases h0 : Module.finrank ℝ L0.range = 0
  · have hL0 : L0 = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
    have hL1 : L1 = 0 := by
      apply LinearMap.ext; intro u
      have h := heqP u
      have h0u : L0 u = 0 := by rw [hL0]; rfl
      rw [h0u, inner_zero_left] at h
      exact inner_self_eq_zero.mp h.symm
    have hkercol : (colMapG lP).ker = L2.ker := by
      ext u
      rw [hkerCol]
      constructor
      · intro h; exact h.2
      · intro h
        exact ⟨LinearMap.mem_ker.mpr (by rw [hL0]; rfl), h⟩
    have hc := LinearMap.finrank_range_add_finrank_ker (colMapG lP)
    have h2 := LinearMap.finrank_range_add_finrank_ker L2
    rw [hkercol] at hc
    have hle2 : Module.finrank ℝ L2.range ≤ 2 := by
      have := Submodule.finrank_le L2.range
      rwa [hPdim] at this
    omega
  -- Otherwise rank L0 is 1 or 2; the set where L0 ≠ 0 spans U
  have hspan_ne : Submodule.span ℝ {u : U | L0 u ≠ 0} = ⊤ := by
    have hL0ne : L0 ≠ 0 := by
      intro hzero
      apply h0
      rw [hzero]
      simp
    have hne : ∃ u : U, L0 u ≠ 0 := by
      by_contra h
      push_neg at h
      exact hL0ne (LinearMap.ext h)
    obtain ⟨u0', hu0'⟩ := hne
    rw [eq_top_iff]
    intro v _
    by_cases hv : L0 v = 0
    · have hvu : L0 (v + u0') ≠ 0 := by simpa [hv] using hu0'
      have hmem : v + u0' ∈ Submodule.span ℝ {u : U | L0 u ≠ 0} :=
        Submodule.subset_span hvu
      have hmem2 : u0' ∈ Submodule.span ℝ {u : U | L0 u ≠ 0} :=
        Submodule.subset_span hu0'
      have := (Submodule.span ℝ {u : U | L0 u ≠ 0}).sub_mem hmem hmem2
      simpa using this
    · exact Submodule.subset_span hv
  have hL2_of_ne : ∀ u : U, L0 u ≠ 0 → L1 u ≠ 0 := by
    intro u hu hzero
    exact hu ((hker01 u).mpr hzero)
  by_cases h1 : Module.finrank ℝ L0.range = 1
  · -- rank 1: L2 vanishes on {L0 u ≠ 0}
    obtain ⟨u1, hu1⟩ : ∃ u : U, L0 u ≠ 0 := by
      by_contra h
      push_neg at h
      have hz : L0 = 0 := LinearMap.ext h
      rw [hz] at h1
      rw [show LinearMap.range (0 : U →ₗ[ℝ] P) = ⊥ from LinearMap.range_eq_bot.mpr rfl] at h1
      simp at h1
    have hspan0 : L0.range = Submodule.span ℝ {L0 u1} := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst x
        exact ⟨u1, rfl⟩
      · rw [finrank_span_singleton hu1]
        exact h1.symm
    have hL2zero : ∀ u : U, L0 u ≠ 0 → L2 u = 0 := by
      intro u hu
      have hmem : L0 u ∈ L0.range := ⟨u, rfl⟩
      rw [hspan0] at hmem
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
      have hdiff : u - a • u1 ∈ L0.ker := by
        rw [LinearMap.mem_ker, map_sub, map_smul, ← ha, sub_self]
      have hdiff1 : L1 (u - a • u1) = 0 := (hker01 _).mp (LinearMap.mem_ker.mp hdiff)
      rw [map_sub, map_smul] at hdiff1
      have hL1u : L1 u = a • L1 u1 := sub_eq_zero.mp hdiff1
      have hL1une : L1 u ≠ 0 := hL2_of_ne u hu
      have horth01 : ⟪L0 u, L1 u⟫ = 0 := horthP 0 1 (by decide) u
      have hsp : Submodule.span ℝ ({L0 u, L1 u} : Set P) = ⊤ :=
        span_pair_eq_top_of_finrank_two hPdim
          (linearIndependent_pair hu hL1une horth01)
      have hperp02 : ⟪L0 u, L2 u⟫ = 0 := horthP 0 2 (by decide) u
      have hperp12 : ⟪L1 u, L2 u⟫ = 0 := horthP 1 2 (by decide) u
      have hz := eq_zero_of_orth_span_pair hsp hperp02 hperp12
      exact hz
    have hL2 : L2 = 0 := by
      apply LinearMap.ext
      intro v
      have hmem : v ∈ Submodule.span ℝ {u : U | L0 u ≠ 0} := by
        rw [hspan_ne]; trivial
      have hle : Submodule.span ℝ {u : U | L0 u ≠ 0} ≤ L2.ker := by
        rw [Submodule.span_le]
        intro u hu
        exact LinearMap.mem_ker.mpr (hL2zero u hu)
      exact LinearMap.mem_ker.mp (hle hmem)
    have hkercol2 : (colMapG lP).ker = L0.ker := by
      ext u
      rw [hkerCol]
      constructor
      · intro h; exact h.1
      · intro h
        exact ⟨h, LinearMap.mem_ker.mpr (by rw [hL2]; rfl)⟩
    have hc := LinearMap.finrank_range_add_finrank_ker (colMapG lP)
    have hc0 := LinearMap.finrank_range_add_finrank_ker L0
    rw [hkercol2] at hc
    omega
  · -- rank L0 = 2
    have h2 : Module.finrank ℝ L0.range = 2 := by omega
    have hsurj0 : Function.Surjective L0 := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [h2, hPdim]
    obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective L0
      (LinearMap.range_eq_top.mpr hsurj0)
    have hRy : ∀ x : P, L0 (R x) = x := fun x => LinearMap.congr_fun hR x
    let T : P →ₗ[ℝ] P := L1.comp R
    have hT (u : U) : T (L0 u) = L1 u := by
      have hu : u - R (L0 u) ∈ L0.ker := by
        rw [LinearMap.mem_ker, map_sub, hRy, sub_self]
      have hu1 : L1 (u - R (L0 u)) = 0 :=
        (hker01 _).mp (LinearMap.mem_ker.mp hu)
      change L1 (R (L0 u)) = L1 u
      rw [map_sub] at hu1
      exact (sub_eq_zero.mp hu1).symm
    have hT_orth : ∀ x : P, ⟪T x, T x⟫ = ⟪x, x⟫ := by
      intro x
      obtain ⟨u, rfl⟩ := hsurj0 x
      rw [hT u]
      exact (heqP u).symm
    have hT_skew : ∀ x : P, ⟪T x, x⟫ = 0 := by
      intro x
      obtain ⟨u, rfl⟩ := hsurj0 x
      rw [hT u]
      exact horthP 1 0 (by decide) u
    have hT_skew_adj : ∀ x y : P, ⟪T x, y⟫ = - ⟪x, T y⟫ := by
      intro x y
      have h := hT_skew (x + y)
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        hT_skew x, hT_skew y] at h
      have hcomm : ⟪T y, x⟫ = ⟪x, T y⟫ := by
        rw [real_inner_comm x (T y)]
      linarith
    have hT_sq : ∀ x : P, T (T x) = - x := by
      intro x
      apply ext_inner_right ℝ
      intro y
      calc
        ⟪T (T x), y⟫ = - ⟪T x, T y⟫ := hT_skew_adj (T x) y
        _ = - ⟪x, y⟫ := by
          have hc : ⟪T x, T y⟫ = ⟪x, y⟫ := by
            have hplus := hT_orth (x + y)
            have hminus := hT_orth (x - y)
            simp only [map_add, map_sub, inner_add_left, inner_add_right,
              inner_sub_left, inner_sub_right] at hplus hminus
            have hxx := hT_orth x
            have hyy := hT_orth y
            have hcomm1 : ⟪T y, T x⟫ = ⟪T x, T y⟫ := by
              rw [real_inner_comm (T x) (T y)]
            have hcomm2 : ⟪y, x⟫ = ⟪x, y⟫ := by
              rw [real_inner_comm x y]
            linarith
          rw [hc]
        _ = ⟪-x, y⟫ := by rw [inner_neg_left]
    have hL2zero : ∀ u : U, L0 u ≠ 0 → L2 u = 0 := by
      intro u hu
      have hTx : T (L0 u) ≠ 0 := by
        intro hzero
        have h1' := congrArg T hzero
        rw [map_zero, hT_sq] at h1'
        exact hu (by
          have := congrArg Neg.neg h1'
          simpa using this)
      have hli : LinearIndependent ℝ ![L0 u, T (L0 u)] :=
        linearIndependent_pair hu hTx (by
          rw [← real_inner_comm (L0 u) (T (L0 u))]
          exact hT_skew (L0 u))
      have hsp : Submodule.span ℝ ({L0 u, T (L0 u)} : Set P) = ⊤ :=
        span_pair_eq_top_of_finrank_two hPdim hli
      have hperp1 : ⟪L0 u, L2 u⟫ = 0 := horthP 0 2 (by decide) u
      have hperp2 : ⟪T (L0 u), L2 u⟫ = 0 := by
        rw [hT u]
        exact horthP 1 2 (by decide) u
      have hz := eq_zero_of_orth_span_pair hsp hperp1 hperp2
      exact hz
    have hL2 : L2 = 0 := by
      apply LinearMap.ext
      intro v
      have hmem : v ∈ Submodule.span ℝ {u : U | L0 u ≠ 0} := by
        rw [hspan_ne]; trivial
      have hle : Submodule.span ℝ {u : U | L0 u ≠ 0} ≤ L2.ker := by
        rw [Submodule.span_le]
        intro u hu
        exact LinearMap.mem_ker.mpr (hL2zero u hu)
      exact LinearMap.mem_ker.mp (hle hmem)
    let F : P →ₗ[ℝ] (Fin 3 → P) :=
      { toFun := fun x => ![x, T x, 0]
        map_add' := by intro x y; funext i; fin_cases i <;> simp
        map_smul' := by intro c x; funext i; fin_cases i <;> simp }
    have hcomp : ∀ u : U, colMapG lP u = F (L0 u) := by
      intro u
      funext i
      fin_cases i
      · rfl
      · exact (hT u).symm
      · change L2 u = 0
        rw [hL2]; rfl
    have hrange_eq : (colMapG lP).range = F.range := by
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨L0 u, (hcomp u).symm⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨u, rfl⟩ := hsurj0 x
        exact ⟨u, hcomp u⟩
    rw [hrange_eq]
    have hFinj : Function.Injective F := by
      intro x y hxy
      have h0 := congrFun hxy 0
      simpa [F] using h0
    rw [LinearMap.finrank_range_of_inj hFinj, hPdim]

/-- Plane obstruction with an arbitrary ordered triple of indices, where the
first two columns have equal pointwise norms. -/
lemma plane_rank_le_two_indices {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (l : Fin 3 → U →ₗ[ℝ] E) (a b c : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (horth : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪l i u, l j u⟫ = 0)
    (heq : ∀ u, ⟪l a u, l a u⟫ = ⟪l b u, l b u⟫)
    {u0 : E} (hu0 : u0 ≠ 0)
    (hperp : ∀ i u, ⟪l i u, u0⟫ = 0) :
    Module.finrank ℝ (colMap l).range ≤ 2 := by
  let l' : Fin 3 → U →ₗ[ℝ] E := ![l a, l b, l c]
  have horth' : ∀ i j : Fin 3, i ≠ j → ∀ u, ⟪l' i u, l' j u⟫ = 0 := by
    intro i j hij u
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [l'] using horth a b hab u
    · simpa [l'] using horth a c hac u
    · simpa [l'] using (by rw [real_inner_comm (l a u) (l b u)]; exact horth a b hab u)
    · exact absurd rfl hij
    · simpa [l'] using horth b c hbc u
    · simpa [l'] using (by rw [real_inner_comm (l a u) (l c u)]; exact horth a c hac u)
    · simpa [l'] using (by rw [real_inner_comm (l b u) (l c u)]; exact horth b c hbc u)
    · exact absurd rfl hij
  have heq' : ∀ u, ⟪l' 0 u, l' 0 u⟫ = ⟪l' 1 u, l' 1 u⟫ := by
    intro u
    simpa [l'] using heq u
  have hperp' : ∀ i u, ⟪l' i u, u0⟫ = 0 := by
    intro i u
    fin_cases i
    · simpa [l'] using hperp a u
    · simpa [l'] using hperp b u
    · simpa [l'] using hperp c u
  have hle := plane_rank_le_two l' horth' heq' hu0 hperp'
  rwa [finrank_colMap_triple l a b c hab hbc hac] at hle


end Sphere.Proofs.M864Work
