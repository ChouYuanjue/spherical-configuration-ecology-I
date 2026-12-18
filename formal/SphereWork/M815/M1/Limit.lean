import SphereWork.M815.M1.Core
import SphereWork.M815.D2Chart
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.GroupTheory.Perm.Basic

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

/-! ## Basic continuity and compactness facts -/

lemma continuous_energy (F : ℝ → ℝ) (hF : Continuous F) :
    Continuous (fun X : Points 7 => Energy (dot F) X) := by
  unfold Energy dot
  fun_prop

lemma continuous_sum_coord (X : ℕ → Points 7) (hX : Tendsto X atTop (𝓝 Z)) :
    Tendsto (fun j => ∑ i, X j i) atTop (𝓝 (∑ i, Z i)) := by
  have h : Continuous (fun Y : Points 7 => ∑ i, Y i) := by fun_prop
  exact h.continuousAt.tendsto.comp hX

lemma continuous_frameError (X : ℕ → Points 7) (hX : Tendsto X atTop (𝓝 Z)) :
    Tendsto (fun j => frameError (X j)) atTop (𝓝 (frameError Z)) := by
  have h : Continuous (fun Y : Points 7 => frameError Y) := by
    unfold frameError
    fun_prop
  exact h.continuousAt.tendsto.comp hX

lemma norm_sum_sq_nonneg (X : Points 7) : 0 ≤ ‖∑ i, X i‖ ^ 2 := sq_nonneg _

lemma isDesign2_of_sum_frameError {X : Points 7}
    (hsum : ∑ i, X i = 0) (hframe : frameError X = 0) : IsDesign2 X := by
  refine ⟨hsum, fun a b => ?_⟩
  have hterm_nonneg : ∀ a : Fin 3, 0 ≤ ∑ b : Fin 3,
      ((∑ i, X i a * X i b) - (if a = b then (7 : ℝ) / 3 else 0)) ^ 2 := by
    intro a
    exact Finset.sum_nonneg fun b _ => sq_nonneg _
  have hrow : ∀ a : Fin 3, (∑ b : Fin 3,
      ((∑ i, X i a * X i b) - (if a = b then (7 : ℝ) / 3 else 0)) ^ 2) = 0 := by
    intro a
    have h := hframe
    unfold frameError at h
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hterm_nonneg a)).mp h a (Finset.mem_univ a)
  have hcell := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => sq_nonneg ((∑ i, X i a * X i b) - (if a = b then (7 : ℝ) / 3 else 0)))).mp
    (hrow a) b (Finset.mem_univ b)
  have := sub_eq_zero.mp (sq_eq_zero_iff.mp hcell)
  simpa [eq_comm] using this

lemma unit_of_tendsto_units {X : ℕ → Points 7} {Z : Points 7}
    (hX : Tendsto X atTop (𝓝 Z)) (hunit : ∀ j i, ‖X j i‖ = 1) (i : Fin 7) :
    ‖Z i‖ = 1 := by
  have hcont : Continuous (fun Y : Points 7 => ‖Y i‖) := by fun_prop
  have hlim : Tendsto (fun j => ‖X j i‖) atTop (𝓝 ‖Z i‖) :=
    (hcont.continuousAt.tendsto.comp hX)
  have hconst : (fun j => ‖X j i‖) = fun _ => (1 : ℝ) := by
    funext j; exact hunit j i
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

lemma inner_tendsto {X : ℕ → Points 7} {Z : Points 7}
    (hX : Tendsto X atTop (𝓝 Z)) (i j : Fin 7) :
    Tendsto (fun k => ⟪X k i, X k j⟫) atTop (𝓝 ⟪Z i, Z j⟫) := by
  have hcont : Continuous (fun Y : Points 7 => ⟪Y i, Y j⟫) := by fun_prop
  exact hcont.continuousAt.tendsto.comp hX


lemma reflection_orth (Q : O) (u x : E) :
    reflection (Q u) (Q x) = Q (reflection u x) := by
  simp [reflection, map_sub, map_smul, Q.inner_map_map]

private lemma exists_orthonormalBasis_pair {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (hev : ⟪e, v⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = e ∧ b 1 = v := by
  classical
  let s : Set (Fin 3) := {i | i = 0 ∨ i = 1}
  let f : Fin 3 → E := fun i => if i = 0 then e else if i = 1 then v else e
  have horth : Orthonormal ℝ (s.domRestrict f) := by
    constructor
    · intro x
      rcases x with ⟨i, hi⟩
      simp only [s, Set.mem_ofPred_eq] at hi
      fin_cases i <;> simp_all [f, he, hv]
    · intro x y hxy
      rcases x with ⟨i, hi⟩
      rcases y with ⟨j, hj⟩
      simp only [s, Set.mem_ofPred_eq] at hi hj
      fin_cases i <;> fin_cases j
      · exfalso; exact hxy (Subtype.ext rfl)
      · simpa [f] using hev
      · norm_num at hj
      · simpa [f] using (show ⟪v, e⟫ = 0 by rw [real_inner_comm]; exact hev)
      · exfalso; exact hxy (Subtype.ext rfl)
      · norm_num at hj
      · norm_num at hi
      · norm_num at hi
      · norm_num at hi
  have hfin : Module.finrank ℝ E = Fintype.card (Fin 3) := by simp
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hfin
  refine ⟨b, ?_, ?_⟩
  · have h0 : (0 : Fin 3) ∈ s := by simp [s]
    simpa [f] using hb 0 h0
  · have h1 : (1 : Fin 3) ∈ s := by simp [s]
    simpa [f] using hb 1 h1

/-- Every single-mirror configuration becomes a canonical `canon r` after an
orthogonal map and relabeling. -/
lemma mirror_normalize {X : Points 7} (hc : Configuration X) (hm : mirrorCount X 1) :
    ∃ (Q : O) (σ : Equiv.Perm (Fin 7)) (r : V6),
      (∀ i, Q (X (σ i)) = canon r i) := by
  obtain ⟨u, ⟨hu, hpres⟩, hfix⟩ := hm
  obtain ⟨i0, pr, e, z0, hpr, hpp, he, hpos⟩ := mirror_data hc hu hpres hfix
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have zp : ∀ i, ⟪X (pr i), u⟫ = -⟪X i, u⟫ := fun i => by
    rw [hpr, refl_inner_u hu]
  have hbij : Function.Bijective (ρ i0 pr e) :=
    Finite.injective_iff_bijective.mp (ρ_injective (z := fun i => ⟪X i, u⟫) z0 hpos zp he hpp)
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective (ρ i0 pr e) hbij
  have hσ (k : Fin 7) : σ k = ρ i0 pr e k := rfl
  -- fixed point and mirror normal are orthonormal
  have hff : ⟪X i0, X i0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hc.2 i0]; norm_num
  have hfu : ⟪X i0, u⟫ = 0 := z0
  obtain ⟨b, hb0, hb1⟩ := exists_orthonormalBasis_pair (e := X i0) (v := u)
    (hc.2 i0) hu hfu
  let perm3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let Q : O := b.equiv (EuclideanSpace.basisFun (Fin 3) ℝ) perm3
  have hQf : Q (X i0) = xyz 1 0 0 := by
    rw [← hb0]
    have h := OrthonormalBasis.equiv_apply_basis b
      (EuclideanSpace.basisFun (Fin 3) ℝ) perm3 (0 : Fin 3)
    have hπ0 : perm3 0 = 0 := by decide
    rw [hπ0] at h
    rw [h]
    ext i; fin_cases i <;> simp [xyz, EuclideanSpace.single]
  have hQu : Q u = mirrorNormal := by
    rw [← hb1]
    have h := OrthonormalBasis.equiv_apply_basis b
      (EuclideanSpace.basisFun (Fin 3) ℝ) perm3 (1 : Fin 3)
    have hπ1 : perm3 1 = 2 := by decide
    rw [hπ1] at h
    rw [h]
    ext i; fin_cases i <;> simp [mirrorNormal, xyz, EuclideanSpace.single]
  have hQpair (i : Fin 7) :
      Q (X (pr i)) = reflection mirrorNormal (Q (X i)) := by
    rw [hpr, ← hQu, ← reflection_orth Q u (X i)]
  -- coordinates of the positive representatives
  let x : Fin 3 → ℝ := fun j => (Q (X (e j))) 0
  let y : Fin 3 → ℝ := fun j => (Q (X (e j))) 1
  have hzpos (j : Fin 3) : 0 < (Q (X (e j))) 2 := by
    have hinner : ⟪Q (X (e j)), Q u⟫ = ⟪X (e j), u⟫ := Q.inner_map_map _ _
    rw [hQu] at hinner
    have hcoord : ⟪Q (X (e j)), mirrorNormal⟫ = (Q (X (e j))) 2 := by
      simp [mirrorNormal, xyz, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three]
    rw [hcoord] at hinner
    rw [hinner]
    exact hpos j
  have hQe (j : Fin 3) : Q (X (e j)) = pairPoint (x j) (y j) := by
    have hnorm : ‖Q (X (e j))‖ = 1 := by rw [Q.norm_map]; exact hc.2 _
    have hsq : (Q (X (e j))) 0 ^ 2 + (Q (X (e j))) 1 ^ 2 + (Q (X (e j))) 2 ^ 2 = 1 := by
      rw [← norm_sq_coord, hnorm]; norm_num
    have hzsq : (Q (X (e j))) 2 ^ 2 = 1 - x j ^ 2 - y j ^ 2 := by
      dsimp [x, y]; linarith
    have hz : (Q (X (e j))) 2 = Real.sqrt (1 - x j ^ 2 - y j ^ 2) := by
      calc (Q (X (e j))) 2 = Real.sqrt ((Q (X (e j))) 2 ^ 2) :=
            (Real.sqrt_sq (le_of_lt (hzpos j))).symm
        _ = Real.sqrt (1 - x j ^ 2 - y j ^ 2) := by rw [hzsq]
    apply ext3
    · rfl
    · rfl
    · rw [pairPoint, xyz_apply2, ← hz]
  have hQback (j : Fin 3) : Q (X (pr (e j))) = pairBack (x j) (y j) := by
    rw [hQpair, hQe j]
    simp [pairPoint, pairBack, refl_mirrorNormal_xyz]
  let r : V6 := ![x 0, y 0, x 1, y 1, x 2, y 2]
  refine ⟨Q, σ, r, fun k => ?_⟩
  change Q (X (ρ i0 pr e k)) = canon r k
  fin_cases k <;>
    simp [ρ0, ρ1, ρ2, ρ3, ρ4, ρ5, ρ6, canon, r, hQf, hQe 0, hQe 1, hQe 2,
      hQback 0, hQback 1, hQback 2]

/-! ## Finite-range subsequence extraction -/

lemma exists_strictMono_subseq_const {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = a := by
  classical
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha
  have hprop : ∀ N, ∃ n > N, f n = a := by
    intro N
    obtain ⟨b, hb, hNb⟩ := hinf.exists_gt N
    exact ⟨b, hNb, hb⟩
  obtain ⟨φ, hφ, hP⟩ := Nat.exists_strictMono_subsequence hprop
  exact ⟨a, φ, hφ, fun k => hP k⟩

/-! ## Canonical chart facts -/

def PairBound (r : V6) : Prop :=
  (r 0) ^ 2 + (r 1) ^ 2 ≤ 1 ∧ (r 2) ^ 2 + (r 3) ^ 2 ≤ 1 ∧
    (r 4) ^ 2 + (r 5) ^ 2 ≤ 1

lemma abs_le_one_of_sq_le_one {x : ℝ} (h : x ^ 2 ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]

lemma pairBound_abs_le_one {r : V6} (h : PairBound r) (i : Fin 6) : |r i| ≤ 1 := by
  rcases h with ⟨h01, h23, h45⟩
  fin_cases i
  · change |r 0| ≤ 1
    exact abs_le.mpr (abs_le_one_of_sq_le_one (le_trans (by nlinarith [sq_nonneg (r 1)]) h01))
  · change |r 1| ≤ 1
    exact abs_le.mpr (abs_le_one_of_sq_le_one (le_trans (by nlinarith [sq_nonneg (r 0)]) h01))
  · change |r 2| ≤ 1
    exact abs_le.mpr (abs_le_one_of_sq_le_one (le_trans (by nlinarith [sq_nonneg (r 3)]) h23))
  · change |r 3| ≤ 1
    exact abs_le.mpr (abs_le_one_of_sq_le_one (le_trans (by nlinarith [sq_nonneg (r 2)]) h23))
  · change |r 4| ≤ 1
    exact abs_le.mpr (abs_le_one_of_sq_le_one (le_trans (by nlinarith [sq_nonneg (r 5)]) h45))
  · change |r 5| ≤ 1
    exact abs_le.mpr (abs_le_one_of_sq_le_one (le_trans (by nlinarith [sq_nonneg (r 4)]) h45))

lemma pairBound_of_canon_config {r : V6} (h : Configuration (canon r)) : PairBound r := by
  have h1 : (canon r 1) 0 ^ 2 + (canon r 1) 1 ^ 2 + (canon r 1) 2 ^ 2 = 1 := by
    rw [← norm_sq_coord, h.2 1]; norm_num
  have h3 : (canon r 3) 0 ^ 2 + (canon r 3) 1 ^ 2 + (canon r 3) 2 ^ 2 = 1 := by
    rw [← norm_sq_coord, h.2 3]; norm_num
  have h5 : (canon r 5) 0 ^ 2 + (canon r 5) 1 ^ 2 + (canon r 5) 2 ^ 2 = 1 := by
    rw [← norm_sq_coord, h.2 5]; norm_num
  simp [canon, pairPoint, xyz] at h1 h3 h5
  constructor
  · nlinarith [sq_nonneg (Real.sqrt (1 - r 0 ^ 2 - r 1 ^ 2))]
  constructor
  · nlinarith [sq_nonneg (Real.sqrt (1 - r 2 ^ 2 - r 3 ^ 2))]
  · nlinarith [sq_nonneg (Real.sqrt (1 - r 4 ^ 2 - r 5 ^ 2))]

lemma refl_canon (r : V6) (i : Fin 7) :
    reflection mirrorNormal (canon r i) = canon r (stdPair i) := by
  fin_cases i <;>
    simp [canon, stdPair_zero, stdPair_one, stdPair_two, stdPair_three, stdPair_four,
      stdPair_five, stdPair_six, pairPoint, pairBack, refl_mirrorNormal_xyz]
  all_goals try rfl

lemma continuous_pairPoint_coord (k : Fin 3) :
    Continuous (fun p : ℝ × ℝ => (pairPoint p.1 p.2) k) := by
  unfold pairPoint xyz
  fin_cases k <;> simp <;> fun_prop

lemma continuous_canon : Continuous (fun r : V6 => canon r) := by
  unfold canon pairPoint pairBack xyz
  fun_prop

lemma canon_tendsto {r : ℕ → V6} {r0 : V6} (hr : Tendsto r atTop (𝓝 r0)) :
    Tendsto (fun j => canon (r j)) atTop (𝓝 (canon r0)) :=
  (continuous_canon.continuousAt.tendsto).comp hr

lemma PairBound_limit {r : ℕ → V6} {r0 : V6} (hr : Tendsto r atTop (𝓝 r0))
    (hb : ∀ j, PairBound (r j)) : PairBound r0 := by
  have hcomp (k : Fin 6) : Tendsto (fun j => r j k) atTop (𝓝 (r0 k)) :=
    (tendsto_pi_nhds.mp hr) k
  have hlim01 : Tendsto (fun j => (r j 0)^2 + (r j 1)^2) atTop (𝓝 ((r0 0)^2 + (r0 1)^2)) :=
    (hcomp 0).pow 2 |>.add ((hcomp 1).pow 2)
  have hlim23 : Tendsto (fun j => (r j 2)^2 + (r j 3)^2) atTop (𝓝 ((r0 2)^2 + (r0 3)^2)) :=
    (hcomp 2).pow 2 |>.add ((hcomp 3).pow 2)
  have hlim45 : Tendsto (fun j => (r j 4)^2 + (r j 5)^2) atTop (𝓝 ((r0 4)^2 + (r0 5)^2)) :=
    (hcomp 4).pow 2 |>.add ((hcomp 5).pow 2)
  refine ⟨?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto hlim01 tendsto_const_nhds (Filter.Eventually.of_forall fun j => (hb j).1)
  · exact le_of_tendsto_of_tendsto hlim23 tendsto_const_nhds (Filter.Eventually.of_forall fun j => (hb j).2.1)
  · exact le_of_tendsto_of_tendsto hlim45 tendsto_const_nhds (Filter.Eventually.of_forall fun j => (hb j).2.2)

lemma norm_pairPoint {x y : ℝ} (h : 0 ≤ 1 - x ^ 2 - y ^ 2) : ‖pairPoint x y‖ = 1 := by
  apply unit_of_coord
  simp [pairPoint, xyz, Real.sq_sqrt h]

lemma norm_pairBack {x y : ℝ} (h : 0 ≤ 1 - x ^ 2 - y ^ 2) : ‖pairBack x y‖ = 1 := by
  apply unit_of_coord
  simp [pairBack, xyz, Real.sq_sqrt h]

lemma canon_unit {r : V6} (h : PairBound r) (i : Fin 7) : ‖canon r i‖ = 1 := by
  have h01 := h.1; have h23 := h.2.1; have h45 := h.2.2
  have e01 : 0 ≤ 1 - r 0 ^ 2 - r 1 ^ 2 := by linarith
  have e23 : 0 ≤ 1 - r 2 ^ 2 - r 3 ^ 2 := by linarith
  have e45 : 0 ≤ 1 - r 4 ^ 2 - r 5 ^ 2 := by linarith
  fin_cases i
  · apply unit_of_coord; simp [canon, xyz]
  · exact norm_pairPoint e01
  · exact norm_pairBack e01
  · exact norm_pairPoint e23
  · exact norm_pairBack e23
  · exact norm_pairPoint e45
  · exact norm_pairBack e45

lemma continuous_sum_norm_sq : Continuous (fun Y : Points 7 => ‖∑ i, Y i‖ ^ 2) := by
  fun_prop

lemma continuous_frameError_fun : Continuous (fun Y : Points 7 => frameError Y) := by
  unfold frameError
  fun_prop

lemma limit_design2_of_moment_bound {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) {C : ℝ} {Y : ℕ → Points 7} {Z : Points 7}
    (hY : Tendsto Y atTop (𝓝 Z))
    (hbound : ∀ j, a j / 2 * ‖∑ i, Y j i‖ ^ 2 + b j / 2 * frameError (Y j) ≤ C) :
    IsDesign2 Z := by
  have hapos : ∀ᶠ j in atTop, 0 < a j := ha.eventually_gt_atTop 0
  have hbpos : ∀ᶠ j in atTop, 0 < b j := hb.eventually_gt_atTop 0
  -- first moment
  have hsumlim : Tendsto (fun j => ‖∑ i, Y j i‖ ^ 2) atTop (𝓝 0) := by
    have hg : Tendsto (fun j => 2 * C / a j) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := 2 * C)).div_atTop ha
    refine squeeze_zero' (Eventually.of_forall fun j => sq_nonneg _) ?_ hg
    filter_upwards [hapos, hbpos] with j haj hbj
    have hfe := frameError_nonneg (Y j)
    have h1 : a j / 2 * ‖∑ i, Y j i‖ ^ 2 ≤ C := by
      have h2 : 0 ≤ b j / 2 * frameError (Y j) := mul_nonneg (by positivity) hfe
      linarith [hbound j]
    have ha2 : 0 < a j / 2 := by positivity
    calc ‖∑ i, Y j i‖ ^ 2 = (a j / 2 * ‖∑ i, Y j i‖ ^ 2) / (a j / 2) := by
          field_simp
      _ ≤ C / (a j / 2) := div_le_div_of_nonneg_right h1 ha2.le
      _ = 2 * C / a j := by field_simp
  have hsumZ : ‖∑ i, Z i‖ ^ 2 = 0 := by
    have h := (continuous_sum_norm_sq.continuousAt.tendsto.comp hY)
    exact tendsto_nhds_unique h hsumlim
  have hsum0 : ∑ i, Z i = 0 := by
    have hnorm : ‖∑ i, Z i‖ = 0 := sq_eq_zero_iff.mp hsumZ
    exact norm_eq_zero.mp hnorm
  -- second moment
  have hframelim : Tendsto (fun j => frameError (Y j)) atTop (𝓝 0) := by
    have hg : Tendsto (fun j => 2 * C / b j) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := 2 * C)).div_atTop hb
    refine squeeze_zero' (Eventually.of_forall fun j => frameError_nonneg _) ?_ hg
    filter_upwards [hapos, hbpos] with j haj hbj
    have hsn := sq_nonneg ‖∑ i, Y j i‖
    have h1 : b j / 2 * frameError (Y j) ≤ C := by
      have h2 : 0 ≤ a j / 2 * ‖∑ i, Y j i‖ ^ 2 := mul_nonneg (by positivity) hsn
      linarith [hbound j]
    have hb2 : 0 < b j / 2 := by positivity
    calc frameError (Y j) = (b j / 2 * frameError (Y j)) / (b j / 2) := by field_simp
      _ ≤ C / (b j / 2) := div_le_div_of_nonneg_right h1 hb2.le
      _ = 2 * C / b j := by field_simp
  have hframeZ : frameError Z = 0 := by
    have h := (continuous_frameError_fun.continuousAt.tendsto.comp hY)
    exact tendsto_nhds_unique h hframelim
  exact isDesign2_of_sum_frameError hsum0 hframeZ

/-- A limit of canonical configurations with design2 moments and energy no larger
than the reference must have the shape of `Pcfg`. -/
lemma limit_shape_eq_Pcfg (hM814 : M814) {k : ℕ} (hk : 0 < k) (c : ℝ)
    (w lam : Fin k → ℝ) (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j)
    {r0 : V6} (hpb : PairBound r0) (hdes : IsDesign2 (canon r0))
    (henergy : Energy (dot (extF c w lam)) (canon r0) ≤
      Energy (dot (extF c w lam)) Pcfg) :
    shape (canon r0) = shape Pcfg := by
  have hunit : ∀ i, ‖canon r0 i‖ = 1 := canon_unit hpb
  have hpr : ∀ i, canon r0 (stdPair i) = reflection mirrorNormal (canon r0 i) := by
    intro i; rw [refl_canon]
  obtain ⟨v, hv, Q, τ, hQτ⟩ := classify_closed_std hunit mirrorNormal_norm hpr hdes
  have hEZ : Energy (dot (extF c w lam)) (canon r0) =
      Energy (dot (extF c w lam)) (designArc v) := by
    have hs : shape (canon r0) = shape (designArc v) :=
      (shape_eq_iff _ _).mpr ⟨Q, τ, fun i => hQτ i⟩
    exact energy_shape_eq _ hs
  rw [hEZ] at henergy
  by_cases hv0 : v = 0
  · subst hv0
    exact (shape_eq_iff _ _).mpr ⟨Q, τ, fun i => hQτ i⟩
  · have hvpos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
    have hc0 : 0 < thirdLower k w lam := thirdLower_pos hk w lam hw hlam
    have hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        thirdLower k w lam ≤ iteratedDeriv 3 (extF c w lam) t :=
      fun t ht => thirdLower_le c w lam hw hlam ht.1
    obtain ⟨hgap, hineq⟩ := hM814.2.1 (extF c w lam) (extF_contDiff3 c w lam)
      (thirdLower k w lam) v hc0 hbound hv hvpos
    have hpos : 0 < (thirdLower k w lam)/6 *
        (Sphere.Tasks.moment (designArc v) 3 - Sphere.Tasks.moment (designArc 0) 3) :=
      mul_pos (div_pos hc0 (by norm_num)) hgap
    have hP0 : Energy (dot (extF c w lam)) Pcfg =
        Energy (dot (extF c w lam)) (designArc 0) := rfl
    rw [hP0] at henergy
    linarith

/-- Sequential limit classification for canonical mirror configurations with
vanishing moment errors. -/
lemma limit_classify_canon (hM814 : M814) {k : ℕ} (hk : 0 < k) (c : ℝ)
    (w lam : Fin k → ℝ) (hw : ∀ j, 0 < w j) (hlam : ∀ j, 0 < lam j)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    {C : ℝ} {r : ℕ → V6}
    (hcfg : ∀ j, Configuration (canon (r j)))
    (hbound : ∀ j, a j / 2 * ‖∑ i, canon (r j) i‖ ^ 2 +
      b j / 2 * frameError (canon (r j)) ≤ C)
    (henergy : ∀ j, Energy (dot (extF c w lam)) (canon (r j)) ≤
      Energy (dot (extF c w lam)) Pcfg) :
    ∃ (φ : ℕ → ℕ) (r0 : V6), StrictMono φ ∧
      Tendsto (fun j => r (φ j)) atTop (𝓝 r0) ∧
      PairBound r0 ∧ shape (canon r0) = shape Pcfg := by
  let K : Set V6 := Set.univ.pi (fun _ : Fin 6 => Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem : ∀ j, r j ∈ K := by
    intro j i _
    have hbnd := pairBound_abs_le_one (pairBound_of_canon_config (hcfg j)) i
    exact abs_le.mp hbnd
  obtain ⟨r0, _, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := r) hmem
  have hlim' : Tendsto (fun j => r (φ j)) atTop (𝓝 r0) := hlim
  have hpb : PairBound r0 :=
    PairBound_limit hlim' (fun j => pairBound_of_canon_config (hcfg (φ j)))
  have hYlim : Tendsto (fun j => canon (r (φ j))) atTop (𝓝 (canon r0)) :=
    canon_tendsto hlim'
  have hdesign : IsDesign2 (canon r0) := by
    apply limit_design2_of_moment_bound (a := fun j => a (φ j)) (b := fun j => b (φ j))
      (ha.comp hφ.tendsto_atTop) (hb.comp hφ.tendsto_atTop) hYlim
    intro j
    exact hbound (φ j)
  have hEn : Energy (dot (extF c w lam)) (canon r0) ≤
      Energy (dot (extF c w lam)) Pcfg := by
    have hcont : Continuous (fun Y : Points 7 => Energy (dot (extF c w lam)) Y) :=
      continuous_energy _ (extF_contDiff c w lam).continuous
    have hlimE := hcont.continuousAt.tendsto.comp hYlim
    exact le_of_tendsto_of_tendsto hlimE tendsto_const_nhds
      (Filter.Eventually.of_forall fun j => henergy (φ j))
  refine ⟨φ, r0, hφ, hlim', hpb, ?_⟩
  exact limit_shape_eq_Pcfg hM814 hk c w lam hw hlam hpb hdesign hEn

end Sphere.Work.M815
