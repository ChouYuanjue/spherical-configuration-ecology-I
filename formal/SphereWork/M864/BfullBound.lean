import SphereWork.M864.KernelPhi
import SphereWork.M864.GramLine
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! Kernel bound for `Bfull : blockIntersection X → (K → E)` using the
symmetric `3 × 3` parametrization and the outer-product rank. -/
noncomputable section
namespace Sphere.Proofs.M864Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

/-- Trace-type pairing on symmetric `3 × 3` matrices. -/
def pairSym3 (A B : sym3Sub) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, A.val a b * B.val a b

lemma pairSym3_self_eq_zero (A : sym3Sub) (h : pairSym3 A A = 0) : A = 0 := by
  apply Subtype.ext
  ext a b
  have hsum : (∑ x : Fin 3 × Fin 3, A.val x.1 x.2 * A.val x.1 x.2) = 0 := by
    simpa [pairSym3, Fintype.sum_prod_type] using h
  have hnonneg : ∀ x ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
      0 ≤ A.val x.1 x.2 * A.val x.1 x.2 := by
    intro x _; exact mul_self_nonneg _
  have hle := Finset.single_le_sum hnonneg (Finset.mem_univ (a, b))
  have hterm : A.val a b * A.val a b = 0 := le_antisymm (by linarith) (hnonneg (a, b) (Finset.mem_univ _))
  exact mul_self_eq_zero.mp hterm

lemma pairSym3_add_left (A B C : sym3Sub) :
    pairSym3 (A + B) C = pairSym3 A C + pairSym3 B C := by
  simp only [pairSym3, Submodule.coe_add, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

lemma pairSym3_smul_left (c : ℝ) (A B : sym3Sub) :
    pairSym3 (c • A) B = c * pairSym3 A B := by
  simp only [pairSym3, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

lemma pairSym3_add_right (A B C : sym3Sub) :
    pairSym3 A (B + C) = pairSym3 A B + pairSym3 A C := by
  simp only [pairSym3, Submodule.coe_add, Matrix.add_apply, mul_add,
    Finset.sum_add_distrib]

lemma pairSym3_smul_right (c : ℝ) (A B : sym3Sub) :
    pairSym3 A (c • B) = c * pairSym3 A B := by
  simp only [pairSym3, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

lemma pairSym3_sum_left {ι : Type*} (s : Finset ι) (A : ι → sym3Sub) (B : sym3Sub) :
    pairSym3 (∑ i ∈ s, A i) B = ∑ i ∈ s, pairSym3 (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairSym3]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, pairSym3_add_left, ih]

lemma pairSym3_comm (A B : sym3Sub) : pairSym3 A B = pairSym3 B A := by
  unfold pairSym3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [sym3Coord_symm_apply A.property b a, sym3Coord_symm_apply B.property b a]
  ring

/-- Evaluation of a symmetric `3 × 3` form at the seven points. -/
def eval3Lin (X : Points 7) : sym3Sub →ₗ[ℝ] (Fin 7 → ℝ) where
  toFun A i := quad3 A (X i)
  map_add' A B := by
    funext i
    simp [quad3_add]
  map_smul' c A := by
    funext i
    simp [quad3_smul]

@[simp] lemma eval3Lin_apply (X : Points 7) (A : sym3Sub) (i : Fin 7) :
    eval3Lin X A i = quad3 A (X i) := rfl

lemma eval3Lin_eq_pair (X : Points 7) (A : sym3Sub) (i : Fin 7) :
    eval3Lin X A i = pairSym3 A (sym3Outer (X i)) := by
  simp only [eval3Lin_apply, quad3, pairSym3, sym3Outer]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

/-- Linear combination of the seven outer products `x_i x_iᵀ`. -/
def outerLin (X : Points 7) : (Fin 7 → ℝ) →ₗ[ℝ] sym3Sub :=
  Fintype.linearCombination ℝ (fun i => sym3Outer (X i))

lemma outerLin_apply (X : Points 7) (c : Fin 7 → ℝ) :
    outerLin X c = ∑ i, c i • sym3Outer (X i) := by
  simp [outerLin, Fintype.linearCombination_apply]

lemma outerLin_range (X : Points 7) :
    (outerLin X).range = Submodule.span ℝ (Set.range (fun i => sym3Outer (X i))) :=
  Fintype.range_linearCombination _ _

lemma finrank_range_outerLin (X : Points 7) :
    Module.finrank ℝ (outerLin X).range = outerRank X := by
  rw [outerLin_range]
  have hmap : (Submodule.span ℝ (Set.range (fun i => sym3Outer (X i)))).map
        sym3Sub.subtype =
      Submodule.span ℝ (Set.range (outerSeven X)) := by
    rw [Submodule.map_span]
    congr 1
    ext B
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨sym3Outer (X i), ⟨i, rfl⟩, rfl⟩
  have h := Submodule.finrank_map_subtype_eq sym3Sub
    (Submodule.span ℝ (Set.range (fun i => sym3Outer (X i))))
  rw [hmap] at h
  unfold outerRank
  exact h.symm

/-- Coordinate extraction from a dual vector. -/
def coordExtract : Module.Dual ℝ (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) where
  toFun φ i := φ (fun j => if j = i then 1 else 0)
  map_add' φ ψ := by funext i; simp
  map_smul' c φ := by funext i; simp

/-- A vector induces a dual vector by dot product. -/
def dualCoordBack : (Fin 7 → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin 7 → ℝ) where
  toFun c :=
    { toFun := fun v => ∑ i, v i * c i
      map_add' v w := by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' a v := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring) }
  map_add' c d := by
    apply LinearMap.ext; intro v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' a c := by
    apply LinearMap.ext; intro v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl (fun i _ => by ring)

lemma coordExtract_dualCoordBack (c : Fin 7 → ℝ) :
    coordExtract (dualCoordBack c) = c := by
  funext i
  simp [coordExtract, dualCoordBack, Finset.sum_ite_eq']

lemma dualCoordBack_coordExtract (φ : Module.Dual ℝ (Fin 7 → ℝ)) :
    dualCoordBack (coordExtract φ) = φ := by
  apply LinearMap.ext
  intro v
  change ∑ i, v i * φ (fun j => if j = i then 1 else 0) = φ v
  have h : v = ∑ i, v i • (fun j : Fin 7 => if j = i then (1:ℝ) else 0) := by
    funext j
    simp [Finset.sum_ite_eq']
  conv_rhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The standard dot-product identification of `Fin 7 → ℝ` with its dual. -/
def vec7DualEquiv : (Fin 7 → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (Fin 7 → ℝ) :=
  LinearEquiv.ofLinear dualCoordBack coordExtract
    (LinearMap.ext fun φ => dualCoordBack_coordExtract φ)
    (LinearMap.ext fun c => coordExtract_dualCoordBack c)

/-- The nondegenerate pairing `pairSym3` as a map to the dual. -/
def sym3PairLin (A : sym3Sub) : Module.Dual ℝ sym3Sub where
  toFun B := pairSym3 A B
  map_add' B C := pairSym3_add_right A B C
  map_smul' c B := pairSym3_smul_right c A B

def sym3PairMap : sym3Sub →ₗ[ℝ] Module.Dual ℝ sym3Sub where
  toFun := sym3PairLin
  map_add' A B := by
    apply LinearMap.ext; intro C
    exact pairSym3_add_left A B C
  map_smul' c A := by
    apply LinearMap.ext; intro C
    exact pairSym3_smul_left c A C

@[simp] lemma sym3PairMap_apply (A B : sym3Sub) :
    sym3PairMap A B = pairSym3 A B := rfl

def sym3DualEquiv : sym3Sub ≃ₗ[ℝ] Module.Dual ℝ sym3Sub := by
  have hinj : Function.Injective sym3PairMap := by
    rw [injective_iff_map_eq_zero]
    intro A hA
    have h := congrArg (fun ψ : Module.Dual ℝ sym3Sub => ψ A) hA
    simp only [LinearMap.zero_apply, sym3PairMap_apply] at h
    exact pairSym3_self_eq_zero A h
  haveI : FiniteDimensional ℝ sym3Sub := inferInstance
  have hbij : Function.Bijective sym3PairMap := by
    constructor
    · exact hinj
    · rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinj, Subspace.dual_finrank_eq]
  exact LinearEquiv.ofBijective sym3PairMap hbij

@[simp] lemma sym3DualEquiv_apply (A B : sym3Sub) :
    sym3DualEquiv A B = pairSym3 A B := by
  simp [sym3DualEquiv, sym3PairMap, sym3PairLin]

lemma finrank_range_eval3Lin (X : Points 7) :
    Module.finrank ℝ (eval3Lin X).range = outerRank X := by
  have hcomp : (eval3Lin X).dualMap.comp vec7DualEquiv.toLinearMap =
      sym3DualEquiv.toLinearMap.comp (outerLin X) := by
    apply LinearMap.ext
    intro c
    apply LinearMap.ext
    intro A
    have hl : ((eval3Lin X).dualMap.comp vec7DualEquiv.toLinearMap) c A =
        ∑ i, (eval3Lin X A) i * c i := by
      simp [LinearMap.comp_apply, LinearMap.dualMap_apply, vec7DualEquiv, dualCoordBack]
    have hr : (sym3DualEquiv.toLinearMap.comp (outerLin X)) c A =
        pairSym3 (outerLin X c) A := by
      simp [sym3DualEquiv_apply]
    rw [hl, hr, outerLin_apply]
    have hsum : pairSym3 (∑ i, c i • sym3Outer (X i)) A =
        ∑ i, c i * pairSym3 (sym3Outer (X i)) A := by
      rw [pairSym3_sum_left]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [pairSym3_smul_left]
    rw [hsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [eval3Lin_eq_pair, pairSym3_comm]
    ring
  have h1 : Module.finrank ℝ (LinearMap.range
      ((eval3Lin X).dualMap.comp vec7DualEquiv.toLinearMap)) =
      Module.finrank ℝ (eval3Lin X).dualMap.range := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have h2 : Module.finrank ℝ (LinearMap.range
      (sym3DualEquiv.toLinearMap.comp (outerLin X))) =
      Module.finrank ℝ (outerLin X).range := by
    rw [LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq sym3DualEquiv (outerLin X).range
  rw [← LinearMap.finrank_range_dualMap_eq_finrank_range (eval3Lin X)]
  rw [← h1, hcomp, h2, finrank_range_outerLin]

lemma finrank_ker_eval3Lin (X : Points 7) :
    Module.finrank ℝ (eval3Lin X).ker = 6 - outerRank X := by
  have h := LinearMap.finrank_range_add_finrank_ker (eval3Lin X)
  rw [finrank_range_eval3Lin, finrank_sym3] at h
  omega

lemma eval3Lin_injective_of_outerRank_six {X : Points 7} (h : outerRank X = 6) :
    Function.Injective (eval3Lin X) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro A hA
  have hfin : Module.finrank ℝ (eval3Lin X).ker = 0 := by
    rw [finrank_ker_eval3Lin, h]
  have : A ∈ (⊥ : Submodule ℝ sym3Sub) := by
    rw [← Submodule.finrank_eq_zero.mp hfin]
    exact hA
  simpa using this

end Sphere.Proofs.M864Work
