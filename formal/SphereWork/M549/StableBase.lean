/- Adapted from SphereProofs/M501.lean by @ChouYuanjue,
   Phat-137/spherical-configuration-ecology-I #726, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. Retained stabilizer transport, the rank lemma and linear uniqueness. -/
import SphereWork.M549.LiftSym
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
namespace Sphere.Proofs.M549Work.Stability
open Sphere Sphere.Tasks Filter Topology
open scoped RealInnerProductSpace
variable {n : ℕ} {X : Points n}

lemma determined (rk : FullRank X) {A B : E →L[ℝ] E}
    (h : ∀ i, A (X i) = B (X i)) : A = B := by
  ext x : 1
  have hx : x ∈ Submodule.span ℝ (Set.range X) := by rw [rk];exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h i
  | zero => rw [map_zero,map_zero]
  | add x y _ _ a b => rw [map_add,map_add,a,b]
  | smul c x _ a => rw [map_smul,map_smul,a]


def Paired (X Y : Points n) := ∀ (Q : O) (σ : Equiv.Perm (Fin n)),
  (∀ i, X (σ i) = Q (X i)) ↔ (∀ i, Y (σ i) = Q (Y i))

private lemma perm {Y : Points n} (c : Configuration Y) (Q : O) :
    Preserves Y Q ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, Y (σ i) = Q (Y i) := by
  constructor
  · intro h
    have ex (i) : ∃ j, Y j = Q (Y i) := by
      change Q (Y i) ∈ Set.range Y
      rw [← h]
      exact ⟨Y i,⟨i,rfl⟩,rfl⟩
    choose σ hσ using ex
    have inj : Function.Injective σ := by
      intro i j e
      exact c.1 (Q.injective (by rw [← hσ,e,hσ]))
    exact ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨inj,rfl⟩),hσ⟩
  · rintro ⟨σ,hσ⟩
    ext y
    constructor
    · rintro ⟨x,⟨j,rfl⟩,rfl⟩
      exact ⟨σ j,hσ j⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact ⟨_,⟨j,rfl⟩,(hσ j).symm⟩

private lemma group_eq {Y : Points n} (cx : Configuration X) (cy : Configuration Y)
    (pair : Paired X Y) (R : O) :
    FullGroup (fun i => R (X i)) = FullGroup (fun i => R (Y i)) := by
  have conj (Z : Points n) (c : Configuration Z) (Q : O) :
      Preserves (fun i => R (Z i)) Q ↔ Preserves Z (R.trans (Q.trans R.symm)) := by
    have conf : Configuration (fun i => R (Z i)) :=
      ⟨R.injective.comp c.1,fun i => (R.norm_map _).trans (c.2 _)⟩
    rw [perm conf,perm c]
    exact exists_congr fun σ => forall_congr' fun i => R.eq_symm_apply.symm
  ext g
  simp only [FullGroup,Set.mem_ofPred_eq]
  refine and_congr_right ?_
  rintro ⟨Q,rfl⟩
  rw [conj _ cx,conj _ cy,perm cx,perm cy]
  exact exists_congr (pair _)

private def block (X : Points n) (i : Fin n) : Set (Fin n) :=
  {j | ∃ Q : O, ∃ σ : Equiv.Perm (Fin n), (∀ k, X (σ k) = Q (X k)) ∧ σ i = j}

private lemma image (cx : Configuration X) (i) :
    orbit (FullGroup X) (X i) = X '' block X i := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨Q,rfl⟩,h⟩,rfl⟩
    obtain ⟨σ,s⟩ := (perm cx Q).mp h
    exact ⟨σ i,⟨Q,σ,s,rfl⟩,s i⟩
  · rintro ⟨_,⟨Q,σ,s,rfl⟩,rfl⟩
    exact ⟨Q,⟨⟨Q,rfl⟩,(perm cx Q).mpr ⟨σ,s⟩⟩,(s i).symm⟩

lemma transport {Y : Points n} {G L} (cx : Configuration X) (cy : Configuration Y)
    (pair : Paired X Y) (hx : HasType X G L) : HasType Y G L := by
  obtain ⟨⟨R,g⟩,p,hp,cov⟩ := hx
  refine ⟨⟨R,(group_eq cx cy pair R).symm.trans g⟩,?_⟩
  have eq (i) : block X i = block Y i := by
    ext j
    exact exists_congr fun Q => exists_congr fun σ => and_congr_left' (pair Q σ)
  choose a ha using (show ∀ i, ∃ j, X j = p i from fun i => (hp i).1)
  refine ⟨fun i => Y (a i),fun i => ⟨⟨a i,rfl⟩,?_⟩,?_⟩
  · have e := (hp i).2
    rw [← ha,image cx,eq,Set.ncard_image_of_injective _ cx.1] at e
    rwa [image cy,Set.ncard_image_of_injective _ cy.1]
  · rintro _ ⟨j,rfl⟩
    apply (existsUnique_congr _).mp (cov (X j) ⟨j,rfl⟩)
    intro i
    have mem {Z : Points n} (c : Configuration Z) (s : Set (Fin n)) :
        Z j ∈ Z '' s ↔ j ∈ s := by
      constructor
      · rintro ⟨k,hk,e⟩
        rwa [← c.1 e]
      · exact fun h => ⟨j,h,rfl⟩
    rw [← ha,image cx,image cy,eq,mem cx,mem cy]


lemma rank_open (rk : FullRank X) : ∀ᶠ Y in 𝓝 X, FullRank Y := by
  let φ : Points n →ₗ[ℝ] E →L[ℝ] Vec n :=
    { toFun := fun Y => LinearMap.toContinuousLinearMap
        { toFun := fun v i => ⟪Y i,v⟫
          map_add' := by intro v w;funext i;exact inner_add_right _ _ _
          map_smul' := by intro c v;funext i;exact real_inner_smul_right _ _ _ }
      map_add' := by
        intro Y Z
        ext v i
        exact inner_add_left (Y i) (Z i) v
      map_smul' := by
        intro c Y
        ext v i
        exact real_inner_smul_left (Y i) v c }
  have inj : Function.Injective (φ X) := by
    intro x y eq
    have h : ∀ z : E, ⟪z,x-y⟫ = 0 := by
      intro z
      have hx : z ∈ Submodule.span ℝ (Set.range X) := by rw [rk];exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i,rfl⟩ := ha
        rw [inner_sub_right]
        exact sub_eq_zero.mpr (congrFun eq i)
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
      | smul c a _ ha => rw [real_inner_smul_left,ha,mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (h _))
  have ev : ∀ᶠ Y in 𝓝 X, Function.Injective (φ Y) :=
    φ.continuous_of_finiteDimensional.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem inj)
  filter_upwards [ev] with Y h
  unfold FullRank
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  change x = 0
  apply h
  rw [map_zero]
  exact funext fun i => hx _ (Submodule.subset_span ⟨i,rfl⟩)

end Sphere.Proofs.M549Work.Stability
