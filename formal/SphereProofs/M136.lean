import SphereTasks.Part1B
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

open scoped BigOperators RealInnerProductSpace
open Sphere Sphere.Tasks
namespace Sphere.Proofs

private lemma pair_tangent {n : ℕ} (X : Points n) (i j : Fin n) : Tangent X (pairVelocity X i j) := by
  classical
  intro k
  by_cases hik : i = k
  · subst k
    simp only [pairVelocity, if_pos rfl]
    simp [xyz, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]
    ring
  · by_cases hjk : j = k
    · subst k
      simp only [pairVelocity, if_neg hik, if_pos rfl, inner_neg_right]
      simp [xyz, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]
      ring
    · simp [pairVelocity, hik, hjk]

private lemma pair_centered {n : ℕ} (X : Points n) (i j : Fin n) : Centered (pairVelocity X i j) := by
  classical
  by_cases h : i = j
  · subst j
    have hw : xyz (X i 1 * X i 2 - X i 2 * X i 1)
        (X i 2 * X i 0 - X i 0 * X i 2) (X i 0 * X i 1 - X i 1 * X i 0) = 0 := by
      ext t
      fin_cases t <;> simp [xyz] <;> ring
    simp [Centered, pairVelocity, hw]
  · unfold Centered
    rw [← Finset.add_sum_erase Finset.univ (pairVelocity X i j) (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase (Finset.univ.erase i) (pairVelocity X i j)
      (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩)]
    have hz : (∑ k ∈ (Finset.univ.erase i).erase j, pairVelocity X i j k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hi : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [pairVelocity, Ne.symm hi, Ne.symm hj]
    rw [hz]
    simp [pairVelocity, h]

private def centeredTangent {n : ℕ} (X : Points n) : Submodule ℝ (Points n) where
  carrier := {v | Tangent X v ∧ Centered v}
  zero_mem' := by simp [Tangent, Centered]
  add_mem' := by
    intro u v hu hv
    constructor
    · intro i
      simp [Tangent] at hu hv ⊢
      simp [inner_add_right, hu.1 i, hv.1 i]
    · have hu' : (∑ i, u i) = 0 := hu.2
      have hv' : (∑ i, v i) = 0 := hv.2
      simp [Centered, Finset.sum_add_distrib, hu', hv']
  smul_mem' := by
    intro a u hu
    constructor
    · intro i
      simp [Tangent, inner_smul_right, hu.1 i]
    · have hu' : (∑ i, u i) = 0 := hu.2
      simp [Centered, ← Finset.smul_sum, hu']

private lemma span_le_centeredTangent {n : ℕ} (X : Points n) :
    Submodule.span ℝ (Set.range fun p : Fin n × Fin n => pairVelocity X p.1 p.2) ≤ centeredTangent X := by
  apply Submodule.span_le.mpr
  rintro v ⟨⟨i,j⟩, rfl⟩
  exact ⟨pair_tangent X i j, pair_centered X i j⟩

/-- Pairwise intersections of three lines with independent directions share one point. -/
private lemma three_lines_concurrent (a : Fin 3 → E) (ha : LinearIndependent ℝ a)
    (u : Fin 3 → E)
    (h01 : ∃ p q : ℝ, u 0 - u 1 = p • a 0 - q • a 1)
    (h02 : ∃ p q : ℝ, u 0 - u 2 = p • a 0 - q • a 2)
    (h12 : ∃ p q : ℝ, u 1 - u 2 = p • a 1 - q • a 2) :
    ∃ c : E, ∀ i : Fin 3, ∃ t : ℝ, c = u i - t • a i := by
  classical
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range a) := by
    rw [ha.span_eq_top_of_card_eq_finrank (by simpa using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)]
  let B := Module.Basis.mk ha hspan
  obtain ⟨p01,q01,h01⟩ := h01
  obtain ⟨p02,q02,h02⟩ := h02
  obtain ⟨p12,q12,h12⟩ := h12
  have h1 := congrArg (fun x : E => B.repr x 0) h01
  have h2 := congrArg (fun x : E => B.repr x 0) h02
  have h3 := congrArg (fun x : E => B.repr x 0) h12
  simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h1 h2 h3
  have hB (i : Fin 3) : B i = a i := Module.Basis.mk_apply _ _ i
  have hcoord (i : Fin 3) : B.repr (a i) 0 = if i = 0 then 1 else 0 := by
    rw [← hB i, Module.Basis.repr_self_apply]
  simp only [hcoord, Fin.isValue, ↓reduceIte, mul_one, mul_zero, sub_zero] at h1 h2 h3
  norm_num at h1 h2 h3
  have hp : p01 = p02 := by linarith
  refine ⟨u 0 - p01 • a 0, ?_⟩
  intro i
  fin_cases i
  · exact ⟨p01, rfl⟩
  · refine ⟨q01, ?_⟩
    change u 0 - p01 • a 0 = u 1 - q01 • a 1
    calc
      _ = (u 0 - u 1) + u 1 - p01 • a 0 := by abel
      _ = _ := by rw [h01]; abel
  · refine ⟨q02, ?_⟩
    change u 0 - p01 • a 0 = u 2 - q02 • a 2
    rw [hp]
    calc
      _ = (u 0 - u 2) + u 2 - p02 • a 0 := by abel
      _ = _ := by rw [h02]; abel

/-- A common normal-offset representation annihilates every centered tangent velocity. -/
private lemma common_offset_orthogonal {n : ℕ} (X u v : Points n) (c : E)
    (hu : ∀ i, u i = c - (⟪X i,c⟫ : ℝ) • X i)
    (hv : Tangent X v) (hc : Centered v) : ∑ i, (⟪u i,v i⟫ : ℝ) = 0 := by
  classical
  have hsum : (∑ i, v i) = 0 := hc
  have hv' : ∀ i, (⟪X i,v i⟫ : ℝ) = 0 := hv
  simp only [hu, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hv', mul_zero, sub_zero]
  rw [← inner_sum, hsum]
  simp

private def crossE (x y : E) : E := xyz (x 1*y 2-x 2*y 1)
  (x 2*y 0-x 0*y 2) (x 0*y 1-x 1*y 0)

private lemma pair_inner {n : ℕ} (X u : Points n) (i j : Fin n) :
    (∑ k, (⟪u k, pairVelocity X i j k⟫ : ℝ)) = ⟪u i - u j, crossE (X i) (X j)⟫ := by
  classical
  by_cases h : i = j
  · subst j
    have hw : crossE (X i) (X i) = 0 := by
      ext t
      fin_cases t <;> simp [crossE, xyz] <;> ring
    have hv : pairVelocity X i i = 0 := by
      funext k
      change (if i = k then crossE (X i) (X i) else if i = k then -crossE (X i) (X i) else 0) = 0
      simp [hw]
    simp [hv, hw]
  · rw [← Finset.add_sum_erase Finset.univ (fun k => (⟪u k, pairVelocity X i j k⟫ : ℝ)) (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun k => (⟪u k, pairVelocity X i j k⟫ : ℝ))
      (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩)]
    have hz : (∑ k ∈ (Finset.univ.erase i).erase j, (⟪u k, pairVelocity X i j k⟫ : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hi : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [pairVelocity, Ne.symm hi, Ne.symm hj]
    rw [hz]
    simp [pairVelocity, crossE, h, inner_sub_left, sub_eq_add_neg, inner_add_left]

private lemma cross_orthogonal_in_span (x y z : E) (hn : crossE x y ≠ 0)
    (hz : (⟪z, crossE x y⟫ : ℝ) = 0) : ∃ p q : ℝ, z = p • x + q • y := by
  classical
  have h : z 0 * (x 1*y 2-x 2*y 1) + z 1 * (x 2*y 0-x 0*y 2) + z 2 * (x 0*y 1-x 1*y 0) = 0 := by
    simpa [crossE, xyz, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, mul_comm] using hz
  have f0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have f1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have f2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  by_cases h0 : x 1*y 2-x 2*y 1 ≠ 0
  · refine ⟨(z 1*y 2-z 2*y 1)/(x 1*y 2-x 2*y 1), (x 1*z 2-x 2*z 1)/(x 1*y 2-x 2*y 1), ?_⟩
    ext t
    fin_cases t <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div] <;> apply (eq_div_iff h0).mpr <;> simp only [f0, f1, f2] at * <;> nlinarith [h]
  · by_cases h1 : x 2*y 0-x 0*y 2 ≠ 0
    · refine ⟨(z 2*y 0-z 0*y 2)/(x 2*y 0-x 0*y 2), (x 2*z 0-x 0*z 2)/(x 2*y 0-x 0*y 2), ?_⟩
      ext t
      fin_cases t <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div] <;> apply (eq_div_iff h1).mpr <;> simp only [f0, f1, f2] at * <;> nlinarith [h]
    · have h2 : x 0*y 1-x 1*y 0 ≠ 0 := by
        intro h2
        apply hn
        ext t
        fin_cases t <;> simp [crossE, xyz, not_ne_iff.mp h0, not_ne_iff.mp h1, h2]
      refine ⟨(z 0*y 1-z 1*y 0)/(x 0*y 1-x 1*y 0), (x 0*z 1-x 1*z 0)/(x 0*y 1-x 1*y 0), ?_⟩
      ext t
      fin_cases t <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div] <;> apply (eq_div_iff h2).mpr <;> simp only [f0, f1, f2] at * <;> nlinarith [h]

private lemma cross_ne_of_independent (x y : E) (h : LinearIndependent ℝ ![x, y]) :
    crossE x y ≠ 0 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hmap := h.map_injOn e.toLinearMap e.injective.injOn
  have hi : LinearIndependent ℝ ![e x, e y] := by
    convert hmap using 1
    funext i
    fin_cases i <;> rfl
  have hc : crossProduct (e x) (e y) ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hi
  intro hz
  apply hc
  funext i
  have hh := congrArg (fun z : E => z i) hz
  fin_cases i <;> simpa [crossE, xyz, crossProduct, e] using hh

private lemma cross_cyclic (x y z : E) : (⟪x,crossE y z⟫ : ℝ) = ⟪crossE x y,z⟫ := by
  simp [crossE, xyz, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]
  ring

private lemma cross_right_orthogonal (x y : E) : (⟪y,crossE x y⟫ : ℝ) = 0 := by
  simp [crossE, xyz, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]
  ring

private lemma cross_zero_of_independent_orthogonal (a : Fin 3 → E)
    (ha : LinearIndependent ℝ a) (w : E) (h : ∀ i, (⟪a i,w⟫ : ℝ) = 0) : w = 0 := by
  have hspan : Submodule.span ℝ (Set.range a) = ⊤ :=
    ha.span_eq_top_of_card_eq_finrank (by simpa using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have hall : ∀ y ∈ Submodule.span ℝ (Set.range a), (⟪y,w⟫ : ℝ) = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
    | zero => simp
    | add x y hx hy ihx ihy => simp [inner_add_left, ihx, ihy]
    | smul t x hx ih => simp [inner_smul_left, ih]
  exact inner_self_eq_zero.mp (hall w (by rw [hspan]; exact Submodule.mem_top))

private lemma cross_zero_unit (x z : E) (hx : ‖x‖ = 1) (hz : crossE z x = 0) :
    z = (⟪x,z⟫ : ℝ) • x := by
  have hnorm : x 0^2 + x 1^2 + x 2^2 = 1 := by
    have hh := congrArg (fun t : ℝ => t^2) hx
    rw [EuclideanSpace.real_norm_sq_eq] at hh
    simpa [Fin.sum_univ_three] using hh
  have h0 := congrArg (fun w : E => w 0) hz
  have h1 := congrArg (fun w : E => w 1) hz
  have h2 := congrArg (fun w : E => w 2) hz
  simp [crossE, xyz] at h0 h1 h2
  ext i
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply] <;> nlinarith [congrArg (fun t : ℝ => t * x 0) h0, congrArg (fun t : ℝ => t * x 1) h0, congrArg (fun t : ℝ => t * x 2) h0, congrArg (fun t : ℝ => t * x 0) h1, congrArg (fun t : ℝ => t * x 1) h1, congrArg (fun t : ℝ => t * x 2) h1, congrArg (fun t : ℝ => t * x 0) h2, congrArg (fun t : ℝ => t * x 1) h2, congrArg (fun t : ℝ => t * x 2) h2, congrArg (fun t : ℝ => t * z 0) hnorm, congrArg (fun t : ℝ => t * z 1) hnorm, congrArg (fun t : ℝ => t * z 2) hnorm]

private lemma exists_anchors {n : ℕ} (X : Points n) (hX : FullRank X) :
    ∃ b : Fin 3 ↪ Fin n, LinearIndependent ℝ (X ∘ b) := by
  classical
  have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range X)) = 3 := by
    rw [hX]
    simpa using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hex : ∃ f : Fin 3 → E, (∀ i, f i ∈ Set.range X) ∧ LinearIndependent ℝ f := by
    have hh := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range X)
    rw [hX] at hh
    rw [hX] at hd
    rw [hd] at hh
    obtain ⟨f, hf, _, hi⟩ := hh
    exact ⟨f, hf, hi⟩
  obtain ⟨f, hf, hind⟩ := hex
  choose g hg using hf
  have hinj : Function.Injective g := by
    intro i j h
    apply hind.injective
    rw [← hg i, ← hg j, h]
  let b : Fin 3 ↪ Fin n := ⟨g, hinj⟩
  refine ⟨b, ?_⟩
  have heq : X ∘ b = f := by funext i; exact hg i
  rw [heq]
  exact hind

private lemma common_offset {n : ℕ} (X u : Points n) (hX : FullRank X)
    (hunit : UnitPoints X) (hu : Tangent X u)
    (hpair : ∀ i j, (⟪u i - u j, crossE (X i) (X j)⟫ : ℝ) = 0) :
    ∃ c : E, ∀ i, u i = c - (⟪X i,c⟫ : ℝ) • X i := by
  classical
  obtain ⟨b, hb⟩ := exists_anchors X hX
  let a : Fin 3 → E := X ∘ b
  let v : Fin 3 → E := u ∘ b
  have ha : LinearIndependent ℝ a := hb
  have hcross (i j : Fin 3) (hij : i ≠ j) : crossE (a i) (a j) ≠ 0 := by
    apply cross_ne_of_independent
    have hf : Function.Injective ![i,j] := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all
    have hh := ha.comp ![i,j] hf
    convert hh using 1
    funext t
    fin_cases t <;> rfl
  have hlines (i j : Fin 3) (hij : i ≠ j) :
      ∃ p q : ℝ, v i - v j = p • a i - q • a j := by
    have hh := hpair (b i) (b j)
    obtain ⟨p,q,hpq⟩ := cross_orthogonal_in_span (a i) (a j) (v i - v j) (hcross i j hij) hh
    exact ⟨p,-q, by simpa using hpq⟩
  obtain ⟨c, hc⟩ := three_lines_concurrent a ha v (hlines 0 1 (by decide)) (hlines 0 2 (by decide)) (hlines 1 2 (by decide))
  refine ⟨c, ?_⟩
  intro i
  have horth (k : Fin 3) : (⟪a k, crossE (c-u i) (X i)⟫ : ℝ) = 0 := by
    obtain ⟨t, ht⟩ := hc k
    have hp := hpair i (b k)
    have hcros : (⟪a k, crossE (X i) (a k)⟫ : ℝ) = 0 := cross_right_orthogonal _ _
    rw [real_inner_comm, ← cross_cyclic]
    rw [ht]
    simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hcros, mul_zero, sub_zero]
    change (⟪u (b k), crossE (X i) (X (b k))⟫ : ℝ) - ⟪u i, crossE (X i) (X (b k))⟫ = 0
    rw [inner_sub_left] at hp
    linarith
  have hzero := cross_zero_of_independent_orthogonal a ha (crossE (c-u i) (X i)) horth
  have heq := cross_zero_unit (X i) (c-u i) (hunit i) hzero
  have hui : (⟪X i,u i⟫ : ℝ) = 0 := hu i
  simp only [inner_sub_right, hui, sub_zero] at heq
  calc
    u i = c - (c-u i) := by abel
    _ = c - (⟪X i,c⟫ : ℝ) • X i := by rw [heq]

theorem verifiedM136 : M136 := by
  classical
  intro n X hconf hX hcent v
  let S := Submodule.span ℝ (Set.range fun p : Fin n × Fin n => pairVelocity X p.1 p.2)
  constructor
  · rintro ⟨hvt, hvc⟩
    let V := WithLp 2 (Points n)
    let e : V ≃ₗ[ℝ] Points n := WithLp.linearEquiv 2 ℝ (Points n)
    let K : Submodule ℝ V := S.comap e.toLinearMap
    have hdouble : WithLp.toLp 2 v ∈ Kᗮᗮ := by
      apply (Submodule.mem_orthogonal Kᗮ _).mpr
      intro w hw
      let u : Points n := w.ofLp
      let ut : Points n := fun i => u i - (⟪X i,u i⟫ : ℝ) • X i
      have hut : Tangent X ut := by
        intro i
        have hn : (⟪X i,X i⟫ : ℝ) = 1 := by
          rw [real_inner_self_eq_norm_sq, hconf.2 i]
          norm_num
        simp [ut, inner_sub_right, inner_smul_right, hconf.2 i]
      have hpair0 (i j : Fin n) : (∑ k, (⟪u k, pairVelocity X i j k⟫ : ℝ)) = 0 := by
        have hm : WithLp.toLp 2 (pairVelocity X i j) ∈ K := by
          change pairVelocity X i j ∈ S
          exact Submodule.subset_span ⟨(i,j), rfl⟩
        have hh := Submodule.inner_left_of_mem_orthogonal hm hw
        simpa [PiLp.inner_apply, u] using hh
      have hpair (i j : Fin n) : (⟪ut i-ut j, crossE (X i) (X j)⟫ : ℝ) = 0 := by
        rw [← pair_inner]
        have ht := pair_tangent X i j
        have ht' : ∀ k, (⟪X k, pairVelocity X i j k⟫ : ℝ) = 0 := ht
        simpa [ut, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, ht'] using hpair0 i j
      obtain ⟨c, hc⟩ := common_offset X ut hX hconf.2 hut hpair
      have hz := common_offset_orthogonal X ut v c hc hvt hvc
      have hvt' : ∀ k, (⟪X k,v k⟫ : ℝ) = 0 := hvt
      have hwu : (∑ k, (⟪u k,v k⟫ : ℝ)) = 0 := by
        simpa [ut, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hvt'] using hz
      change (⟪w, WithLp.toLp 2 v⟫ : ℝ) = 0
      rw [PiLp.inner_apply]
      exact hwu
    have hk : WithLp.toLp 2 v ∈ K := by
      rw [K.orthogonal_orthogonal] at hdouble
      exact hdouble
    exact hk
  · intro hv
    exact span_le_centeredTangent X hv

end Sphere.Proofs
