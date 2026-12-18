/-
Adapted by @inertia42 from @ChouYuanjue's M857 (PR #774) in this project,
formal/SphereProofs/M857.lean at f253febfae225ea21925f029953a994894a21b22.
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/774
CC BY-NC 4.0, see LICENSE and NOTICE.md in the repository root.
Original credit follows.
-/
/- The tangent and grouped-rank calculations were developed by GPT-6.3 Astra Persistent.
   The rank-only isotropic argument and completion are by GPT-6.2 Astra Ultra. -/
import SphereTasks.Part8C
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stress rank for M860

We retain the tangent, column and isotropic arguments needed from M857,
using only the inclusion of the infinitesimal rotations in the kernel.
The last step sharpens the radial defect estimate for a rank-three stress.
-/

namespace Sphere.Proofs.M860
open Sphere.Tasks Module
open scoped RealInnerProductSpace

noncomputable section
variable {n : ℕ}

private theorem map_rank {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ U]
    (T : Submodule ℝ U) (f : U →ₗ[ℝ] V) :
    finrank ℝ (T.map f) + finrank ℝ (T ⊓ f.ker : Submodule ℝ U) = finrank ℝ T := by
  have h := (f.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective T.subtype T.subtype_injective
      (f.ker.comap T.subtype)).finrank_eq,Submodule.map_comap_subtype] at h
  exact h

private def radial (X : Points n) : Points n →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ⟪X i,v i⟫
  map_add' v w := by ext i; simp [inner_add_right]
  map_smul' a v := by ext i; simp [real_inner_smul_right]

private theorem radial_ker (X v : Points n) :
    v ∈ (radial X).ker ↔ Tangent X v := LinearMap.mem_ker.trans funext_iff

private theorem tangent_dim {X : Points n} (hx : Configuration X) :
    finrank ℝ (radial X).ker = 2*n := by
  have surj : Function.Surjective (radial X) := by
    intro r
    refine ⟨fun i => r i • X i,?_⟩
    funext i
    simp [radial,real_inner_smul_right,hx.2]
  have h := (radial X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj] at h
  simp [Points,E,finrank_pi_fintype] at h
  exact Nat.add_left_cancel (h.trans (by ring))

private def spin (w : E) : E →ₗ[ℝ] E where
  toFun x := xyz (w 1*x 2 - w 2*x 1) (w 2*x 0 - w 0*x 2) (w 0*x 1 - w 1*x 0)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring

private theorem skew_spin (w x y : E) : ⟪spin w x,y⟫ + ⟪x,spin w y⟫ = 0 := by
  simp [spin,xyz,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

private def extract (A : E →ₗ[ℝ] E) : E :=
  xyz (A (xyz 0 1 0) 2) (A (xyz 0 0 1) 0) (A (xyz 1 0 0) 1)

private theorem extract_spin (w : E) : extract (spin w) = w := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [extract,spin,xyz]

private def rot (X : Points n) : E →ₗ[ℝ] Points n where
  toFun w i := spin w (X i)
  map_add' x y := by
    funext j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring
  map_smul' a v := by
    funext j
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spin,xyz] <;> ring

private theorem rot_inj {X : Points n} (hX : FullRank X) : Function.Injective (rot X) := by
  intro w z h
  have hs : spin w = spin z := LinearMap.ext_on_range hX (fun i => congrFun h i)
  exact (extract_spin w).symm.trans ((congrArg extract hs).trans (extract_spin z))

private def vel (X : Points n) : Points n →ₗ[ℝ] EdgeSpace n where
  toFun := edgeVelocity X
  map_add' v w := by
    funext e
    simp [edgeVelocity,edgeD,inner_add_right,inner_add_left]
    ring
  map_smul' a v := by
    funext e
    simp [edgeVelocity,edgeD,real_inner_smul_right,real_inner_smul_left]
    ring

private theorem gram_image (X : Points n) :
    gramTangent X = (radial X).ker.map (vel X) := by
  unfold gramTangent
  conv_rhs => rw [← Submodule.span_eq ((radial X).ker.map (vel X))]
  congr 1
  ext b
  change (∃ v, Tangent X v ∧ b = edgeVelocity X v) ↔ _
  simp only [SetLike.mem_coe,Submodule.mem_map,radial_ker]
  exact exists_congr fun v => and_congr_right fun _ => eq_comm


private theorem rotation_lower {X : Points 7} (hr : FullRank X) :
    3 ≤ finrank ℝ ((radial X).ker ⊓ (vel X).ker : Submodule ℝ (Points 7)) := by
  have h : (rot X).range ≤ (radial X).ker ⊓ (vel X).ker := by
    rintro _ ⟨w,rfl⟩
    constructor
    · apply (radial_ker X _).mpr
      intro i
      change ⟪X i,spin w (X i)⟫ = 0
      have ht := skew_spin w (X i) (X i)
      rw [real_inner_comm (X i)] at ht
      linarith
    · apply LinearMap.mem_ker.mpr
      funext e
      exact skew_spin w (X e.val.1) (X e.val.2)
  have h' := Submodule.finrank_mono h
  rw [LinearMap.finrank_range_of_inj (rot_inj hr),
    show finrank ℝ E = 3 from finrank_euclideanSpace_fin] at h'
  exact h'

private theorem full (hM855 : M855) {X} (h : smallSeven X) : FullRank X := by
  let i : Fin 4 → Fin 7 := Fin.castLE (by decide)
  have hi : Function.Injective i := Fin.castLE_injective _
  rw [FullRank,eq_top_iff,← (show Submodule.span ℝ (Set.range (X ∘ i)) = ⊤ from
    (hM855 X h).2.1 i hi)]
  exact Submodule.span_mono (Set.range_comp_subset_range _ _)

theorem tangent_upper (hM855 : M855) {X} (hx : smallSeven X) :
    finrank ℝ (gramTangent X) ≤ 11 := by
  have h := map_rank (radial X).ker (vel X)
  rw [← gram_image,tangent_dim hx.1] at h
  have h' := rotation_lower (full hM855 hx)
  omega

private def admiss (X : Points 7) := (radial X).ker ⊓ (edgeClasses X).comap (vel X)

private theorem free_dim (hM855 : M855) {X} (h : smallSeven X) :
    tangentRank7 X + 3 ≤ finrank ℝ (admiss X) := by
  have hh := map_rank (admiss X) (vel X)
  have he : (admiss X).map (vel X) = blockIntersection X := by
    rw [admiss,blockIntersection,gram_image]
    ext b
    constructor
    · rintro ⟨v,⟨hv,he⟩,rfl⟩
      exact ⟨⟨v,hv,rfl⟩,he⟩
    · rintro ⟨⟨v,hv,rfl⟩,he⟩
      exact ⟨v,⟨hv,he⟩,rfl⟩
  have hk : admiss X ⊓ (vel X).ker = (radial X).ker ⊓ (vel X).ker := by
    have hi : (vel X).ker ≤ (edgeClasses X).comap (vel X) := by
      intro v hv
      rw [Submodule.mem_comap,LinearMap.mem_ker.mp hv]
      exact Submodule.zero_mem _
    rw [admiss,inf_assoc,inf_eq_right.mpr hi]
  rw [he,hk] at hh
  rw [← hh]
  exact Nat.add_le_add_left (rotation_lower (full hM855 h)) _

abbrev I := Fin 7
abbrev W := Vec 7
abbrev V := Points 7
abbrev C := ChordIndex 7

/-- Symmetric stress matrix including its diagonal entries. -/
def stress (X : V) (a : EdgeSpace 7) : W →ₗ[ℝ] W where
  toFun z i := ∑ e : C, a e * (
    (if i = e.val.1 then z e.val.2 - gramEdges X e * z e.val.1 else 0) +
    (if i = e.val.2 then z e.val.1 - gramEdges X e * z e.val.2 else 0))
  map_add' u v := by
    funext i
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  map_smul' r u := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

private theorem matrix_form (X : V) (a : EdgeSpace 7) (v w : W) :
    stress X a v ⬝ᵥ w = ∑ e : C, a e *
      (v e.val.1*w e.val.2 + v e.val.2*w e.val.1 -
       gramEdges X e*(v e.val.1*w e.val.1 + v e.val.2*w e.val.2)) := by
  simp only [stress,dotProduct,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mul_add,add_mul,Finset.sum_add_distrib,mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

def Sym (M : W →ₗ[ℝ] W) : Prop := ∀ v w, M v ⬝ᵥ w = v ⬝ᵥ M w

theorem stress_sym (X : V) (a : EdgeSpace 7) : Sym (stress X a) := by
  intro v w
  rw [dotProduct_comm v,matrix_form,matrix_form]
  exact Finset.sum_congr rfl fun e _ => by ring

def one (i : I) : W := fun j => if j = i then 1 else 0

theorem coord (i : I) (z : W) : z ⬝ᵥ one i = z i := by simp [one,dotProduct]
theorem flip {M} (hs : Sym M) (i j) : M (one i) j = M (one j) i := by
  calc
    M (one i) j = M (one i) ⬝ᵥ one j := (coord j _).symm
    _ = one i ⬝ᵥ M (one j) := hs _ _
    _ = M (one j) ⬝ᵥ one i := dotProduct_comm _ _
    _ = M (one j) i := coord i _

private theorem diag (X : V) {a : EdgeSpace 7} (h : stressNull X a) :
    ∑ i, stress X a (one i) i = 0 := by
  simp only [stress,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_comm]
  have hm := h.2 (gramEdges X) (Submodule.subset_span (fun _ _ he => he))
  calc
    _ = -2 * edgeScalar a (gramEdges X) := by
      rw [edgeScalar,Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have he : e.val.1 ≠ e.val.2 := e.property.ne
      simp [mul_add,mul_ite,Finset.sum_add_distrib,one,he,he.symm]
      ring
    _ = 0 := by rw [hm,mul_zero]

theorem entry (X : V) (a : EdgeSpace 7) (e : C) :
    stress X a (one e.val.2) e.val.1 = a e := by
  simp only [stress,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_eq_single e]
  · have he := e.property.ne
    simp [one,he]
  · intro f _ hfe
    have h₁ : e.val.1 = f.val.1 → f.val.2 ≠ e.val.2 :=
      fun h h' => hfe (Subtype.ext (Prod.ext h.symm h'))
    have h₂ : e.val.1 = f.val.2 → f.val.1 ≠ e.val.2 := by
      intro h h'
      have he := e.property
      have hf := f.property
      omega
    have he := e.property.ne
    split_ifs with h k k
    · exact (f.property.ne (h.symm.trans k)).elim
    · simp [one,h₁ h,← h,he]
    · simp [one,h₂ k,← k,he]
    · ring
  · simp

private theorem dim_two {X : V} {a : EdgeSpace 7} (h : stressNull X a) (ha : a ≠ 0) :
    2 ≤ finrank ℝ (stress X a).range := by
  let M := stress X a
  have hp : ∃ e, a e ≠ 0 := by by_contra! hh;exact ha (funext hh)
  obtain ⟨e,he⟩ := hp
  let i := e.val.2
  let j := e.val.1
  have hn : M (one i) j ≠ 0 := (entry X a e).trans_ne he
  have hn' : M (one i) ≠ 0 := fun hh => hn (congrFun hh j)
  by_contra! hlt
  have eq : Submodule.span ℝ {M (one i)} = M.range := by
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨one i,rfl⟩)) ?_
    rw [finrank_span_singleton hn']
    exact Nat.le_of_lt_succ hlt
  have hs : Sym M := stress_sym X a
  have hx (k) : M (one i) k ^ 2 = M (one i) i * M (one k) k := by
    have hk : M (one k) ∈ Submodule.span ℝ {M (one i)} := eq.symm ▸ M.mem_range_self (one k)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hk
    rw [sq,flip hs i k,← hc]
    simp only [Pi.smul_apply,smul_eq_mul]
    have hu := flip hs i k
    rw [← hc,Pi.smul_apply,smul_eq_mul] at hu
    rw [hu]
    ring
  have ht : ∑ k, M (one i) k ^ 2 = 0 := by
    simp_rw [hx]
    rw [← Finset.mul_sum,diag X h,mul_zero]
  exact hn (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => sq_nonneg (M (one i) k))).mp ht j (Finset.mem_univ j)))
/-- Rank-only version of the isotropic-dimension argument without eigenvalues. -/
private theorem iso_bound {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (B : F →ₗ[ℝ] Module.Dual ℝ F) (sym : ∀ x y, B x y = B y x)
    (A T : Submodule ℝ F) (sub : A ≤ T)
    (iso : ∀ x ∈ A, ∀ y ∈ A, B x y = 0) :
    finrank ℝ B.range + 2 * finrank ℝ A ≤
      2 * (finrank ℝ (B.range ⊓ T.dualAnnihilator : Submodule ℝ (Module.Dual ℝ F)) + finrank ℝ T) := by
  let D := B.range
  let P := A.map B
  let Z := D ⊓ A.dualAnnihilator
  let H := D ⊓ T.dualAnnihilator
  have eq : P.dualCoannihilator = A.dualAnnihilator.comap B := by
    ext x
    simp only [Submodule.mem_dualCoannihilator,Submodule.mem_comap,Submodule.mem_dualAnnihilator]
    constructor
    · intro h y hy
      exact (sym _ _).trans (h (B y) ⟨y,hy,rfl⟩)
    · intro h _ hz
      obtain ⟨y,hy,rfl⟩ := hz
      exact (sym _ _).trans (h y hy)
  have hpz : P ≤ Z := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨⟨y,rfl⟩,(Submodule.mem_dualAnnihilator _).mpr (iso y hy)⟩
  have hr := map_rank P.dualCoannihilator B
  have he : P.dualCoannihilator.map B = Z := by
    rw [eq,Submodule.map_comap_eq]
  have hk : B.ker ≤ P.dualCoannihilator := by
    intro x hx
    rw [eq,Submodule.mem_comap,LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _
  rw [he,inf_eq_right.mpr hk] at hr
  have hc := Subspace.finrank_add_finrank_dualCoannihilator_eq P
  have hB := B.finrank_range_add_finrank_ker
  have hZ := Submodule.finrank_mono hpz
  have hZA : Z ⊔ T.dualAnnihilator ≤ A.dualAnnihilator :=
    sup_le inf_le_right (Submodule.dualAnnihilator_anti sub)
  have hi : Z ⊓ T.dualAnnihilator = H := by
    dsimp [Z,H]
    rw [inf_assoc,inf_eq_right.mpr (Submodule.dualAnnihilator_anti sub)]
  have hs := Submodule.finrank_sup_add_finrank_inf_eq Z T.dualAnnihilator
  rw [hi] at hs
  have hu := Submodule.finrank_mono hZA
  have ht := Subspace.finrank_add_finrank_dualAnnihilator_eq T
  have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  change _ ≤ 2 * (finrank ℝ H + finrank ℝ T)
  omega

abbrev J := Fin 3
def coords : V ≃ₗ[ℝ] (J → W) where
  toFun v j i := v i j
  invFun c i := xyz (c 0 i) (c 1 i) (c 2 i)
  left_inv v := by funext i; apply PiLp.ext; intro j; fin_cases j <;> rfl
  right_inv c := by funext j i; fin_cases j <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coords_apply (v : V) (j : J) (i : I) : coords v j i = v i j := rfl

private def cols (M : W →ₗ[ℝ] W) : (J → W) →ₗ[ℝ] (J → W) :=
  LinearMap.pi fun j => M.comp (LinearMap.proj j)

private theorem cols_dim (M : W →ₗ[ℝ] W) :
    finrank ℝ (cols M).range = 3 * finrank ℝ M.range := by
  let incl : (J → M.range) →ₗ[ℝ] (J → W) :=
    LinearMap.pi fun j => M.range.subtype.comp (LinearMap.proj j)
  have he : (cols M).range = incl.range := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨fun j => ⟨M (x j),x j,rfl⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      choose t ht using fun j => (x j).property
      exact ⟨t,funext ht⟩
  have hi : Function.Injective incl := by
    intro a b h
    exact funext fun j => Subtype.ext (congrFun h j)
  rw [he,LinearMap.finrank_range_of_inj hi,finrank_pi_fintype]
  simp

private def ip : V →ₗ[ℝ] Module.Dual ℝ V where
  toFun u := {
    toFun := fun v => ∑ i, ⟪u i,v i⟫
    map_add' := fun v w => by simp [inner_add_right,Finset.sum_add_distrib]
    map_smul' := fun a v => by simp [real_inner_smul_right,Finset.mul_sum] }
  map_add' u v := by ext w; simp [inner_add_left,Finset.sum_add_distrib]
  map_smul' a u := by ext w; simp [real_inner_smul_left,Finset.mul_sum]

private theorem ip_inj : Function.Injective ip := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : (∑ i, ⟪x i,x i⟫) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) x
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => real_inner_self_nonneg)] at hx'
  exact funext fun i => inner_self_eq_zero.mp (hx' i (Finset.mem_univ _))

private def form (M : W →ₗ[ℝ] W) : V →ₗ[ℝ] Module.Dual ℝ V :=
  ip.comp (coords.symm.toLinearMap.comp ((cols M).comp coords.toLinearMap))

private theorem form_dim (M : W →ₗ[ℝ] W) :
    finrank ℝ (form M).range = 3 * finrank ℝ M.range := by
  unfold form
  rw [LinearMap.range_comp,← (Submodule.equivMapOfInjective ip ip_inj _).finrank_eq,
    LinearMap.range_comp,← (Submodule.equivMapOfInjective coords.symm.toLinearMap coords.symm.injective _).finrank_eq,
    LinearMap.range_comp,LinearMap.range_eq_top.mpr coords.surjective,Submodule.map_top,cols_dim]
private def normal (X : V) : W →ₗ[ℝ] V where
  toFun c i := c i • X i
  map_add' s t := by funext i; simp [add_smul]
  map_smul' a t := by funext i; simp [smul_smul]

private theorem normal_inj {X : V} (hc : Configuration X) : Function.Injective (normal X) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro c hc'
  funext i
  have h : c i • X i = 0 := congrFun (LinearMap.mem_ker.mp hc') i
  have hn : X i ≠ 0 := fun h => by simpa [h] using (hc.2 i)
  exact (smul_eq_zero.mp h).resolve_right hn

private theorem normal_ann {X : V} (h : Configuration X) :
    (radial X).ker.dualAnnihilator = (ip.comp (normal X)).range := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨c,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    change (∑ i, ⟪c i • X i,v i⟫) = 0
    exact Finset.sum_eq_zero fun i _ => by
      change ⟪c i • X i,v i⟫ = 0
      rw [real_inner_smul_left,(radial_ker X v).mp hv i,mul_zero]
  · have hin : Function.Injective (ip.comp (normal X)) := fun _ _ e => (normal_inj h) (ip_inj e)
    rw [LinearMap.finrank_range_of_inj hin]
    have ht := tangent_dim h
    have hv : finrank ℝ V = 21 := by
      simp [E,finrank_pi_fintype]
    have hW : finrank ℝ W = 7 := by simp
    have hc := Subspace.finrank_add_finrank_dualAnnihilator_eq (radial X).ker
    rw [ht, hv] at hc
    rw [hW]
    exact (Nat.add_left_cancel (hc.trans (show (21:ℕ) = 2*7+7 by decide))).le

private theorem ixy (u v : E) : ⟪u,v⟫ = ∑ j, u j * v j := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem form_eval (M : W →ₗ[ℝ] W) (u v : V) :
    form M u v = ∑ j, M (coords u j) ⬝ᵥ coords v j := by
  let q := cols M (coords u)
  change (∑ i, ⟪coords.symm q i,v i⟫) = _
  simp_rw [ixy]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : coords (coords.symm q) j i = q j i := by rw [coords.apply_symm_apply]
  exact congrArg (fun x => x * v i j) he

private theorem form_sym (X : V) (a : EdgeSpace 7) (u v : V) :
    form (stress X a) u v = form (stress X a) v u := by
  rw [form_eval,form_eval]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (stress_sym X a _ _).trans (dotProduct_comm _ _)

private theorem form_iso {X : V} {a : EdgeSpace 7}
    (hz : ∀ v, Tangent X v → edgeVelocity X v ∈ edgeClasses X →
       (∑ e : C, a e * (2*⟪v e.val.1,v e.val.2⟫ - gramEdges X e*
         (‖v e.val.1‖^2+‖v e.val.2‖^2))) = 0) :
    ∀ u ∈ admiss X, ∀ v ∈ admiss X, form (stress X a) u v = 0 := by
  let B := form (stress X a)
  have hq (v) (hv : v ∈ admiss X) : B v v = 0 := by
    calc
      B v v = ∑ j, (∑ e : C, a e * (coords v j e.val.1 * coords v j e.val.2 +
        coords v j e.val.2 * coords v j e.val.1 - gramEdges X e *
        (coords v j e.val.1 * coords v j e.val.1 + coords v j e.val.2 * coords v j e.val.2))) := by
          rw [form_eval]; exact Finset.sum_congr rfl fun j _ => matrix_form X a _ _
      _ = _ := by
        rw [Finset.sum_comm,← hz v ((radial_ker X v).mp hv.1) hv.2]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.mul_sum,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
        simp only [ixy,coords_apply,
          Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
        congr 1
        simp only [Fin.sum_univ_three]
        ring
  intro u hu v hv
  have huv := hq (u+v) ((admiss X).add_mem hu hv)
  simp only [map_add,LinearMap.add_apply,hq u hu,hq v hv,add_zero,zero_add] at huv
  have hs := form_sym X a v u
  change B v u = B u v at hs
  change B u v = 0
  linarith

private def outerSum (X : V) : W →ₗ[ℝ] (J → J → ℝ) where
  toFun c := ∑ i, c i • outerSeven X i
  map_add' s t := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a t := by simp [Finset.smul_sum,smul_smul]

private theorem outer_ker_le (hM855 : M855) {X} (hx : smallSeven X) :
    finrank ℝ (outerSum X).ker ≤ 2 := by
  have hi : Submodule.span ℝ (Set.range (outerSeven X)) ≤ (outerSum X).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨one i,?_⟩
    change ∑ j, (if j = i then 1 else 0 : ℝ) • outerSeven X j = _
    simp [ite_smul]
  have he := (outerSum X).finrank_range_add_finrank_ker
  have hr := (hM855 X hx).2.2.2
  have hd := Submodule.finrank_mono hi
  change 5 ≤ finrank ℝ (Submodule.span ℝ (Set.range (outerSeven X))) at hr
  have hW : finrank ℝ W = 7 := by simp
  have hr2 : 5 ≤ finrank ℝ (outerSum X).range := hr.trans hd
  have he2 : finrank ℝ (outerSum X).range + finrank ℝ (outerSum X).ker = 7 := he.trans hW
  omega
private def basis (k : J) : E := EuclideanSpace.single k 1

theorem coord_in {X : V} (hx : Configuration X) {a : EdgeSpace 7} (hs : stressNull X a)
    (k : J) : stress X a (coords X k) = 0 := by
  let e := basis k
  have hk (x : E) : ⟪e,x⟫ = x k := by simp [e,basis,EuclideanSpace.inner_single_left]
  have hh (x : E) : ⟪x,e⟫ = x k := (real_inner_comm _ _).trans (hk _)
  have hsum (w : W) : stress X a (coords X k) ⬝ᵥ w = 0 := by
    let v : V := fun i => w i • (e - (X i k) • X i)
    have ht : Tangent X v := by
      intro i
      simp [v,real_inner_smul_right,inner_sub_right,hh,hx.2 i]
    have he := hs.1 (edgeVelocity X v) (Submodule.subset_span ⟨v,ht,rfl⟩)
    rw [matrix_form,← he,edgeScalar]
    refine Finset.sum_congr rfl fun j _ => ?_
    change a j * (_ + _ - _) =
      a j * (⟪v j.val.1,X j.val.2⟫ + ⟪X j.val.1,v j.val.2⟫)
    simp only [v,inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,hk,hh]
    change a j * (_+_ - ⟪X j.val.1,X j.val.2⟫ * _) = _
    simp only [coords_apply]
    ring
  funext i
  exact (coord i _).symm.trans (hsum (one i))

private theorem normal_range_aux {X : V} {a : EdgeSpace 7} {c : W}
    (hy : ip (normal X c) ∈ (form (stress X a)).range) :
    ∀ j, (fun i => c i * X i j) ∈ (stress X a).range := by
  obtain ⟨y,hy⟩ := hy
  have hc : coords.symm (cols (stress X a) (coords y)) = normal X c := ip_inj hy
  have hc' := congrArg coords hc
  rw [coords.apply_symm_apply] at hc'
  exact fun j => ⟨coords y j,congrFun hc' j⟩

private theorem normal_outer {X : V} (hx : Configuration X) {a : EdgeSpace 7}
    (hs : stressNull X a) {c : W} (hy : ip (normal X c) ∈ (form (stress X a)).range) :
    c ∈ (outerSum X).ker := by
  apply LinearMap.mem_ker.mpr
  funext j k
  obtain ⟨v,hv⟩ := normal_range_aux hy j
  have he := stress_sym X a v (coords X k)
  rw [hv,coord_in hx hs,dotProduct_zero] at he
  change (∑ i, c i • outerSeven X i) j k = 0
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,outerSeven]
  simpa only [dotProduct,coords_apply,mul_assoc] using he

private theorem radial_defect (hM855 : M855) {X : V} (hx : smallSeven X)
    {a : EdgeSpace 7} (hs : stressNull X a) :
    finrank ℝ ((form (stress X a)).range ⊓ (radial X).ker.dualAnnihilator :
      Submodule ℝ (Module.Dual ℝ V)) ≤ 2 := by
  have inc : (form (stress X a)).range ⊓ (radial X).ker.dualAnnihilator ≤
    (outerSum X).ker.map (ip.comp (normal X)) := by
    rintro b ⟨hb,hb'⟩
    rw [normal_ann hx.1] at hb'
    obtain ⟨c,rfl⟩ := hb'
    exact ⟨c,normal_outer hx.1 hs hb,rfl⟩
  exact (Submodule.finrank_mono inc).trans
    ((Submodule.finrank_map_le _ _).trans (outer_ker_le hM855 hx))
private theorem many_rows (hM855 : M855) {X : V} (hx : smallSeven X) {c : W}
    (hc : c ∈ (outerSum X).ker) (hn : c ≠ 0) :
    ∃ i : Fin 4 → I, Function.Injective i ∧ ∀ j, c (i j) ≠ 0 := by
  classical
  let S := Finset.univ.filter (fun i => c i ≠ 0)
  have h4 : 4 ≤ S.card := by
    by_contra! h
    obtain ⟨T,hT,_,h5⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
      (show S.card ≤ 5 by omega) (by decide : 5 ≤ (Finset.univ : Finset I).card)
    let e : Fin 5 ≃ T := (Fintype.equivFinOfCardEq (by simpa using h5)).symm
    let ix : Fin 5 → I := fun k => ↑(e k)
    have ii : Function.Injective ix := Subtype.val_injective.comp e.injective
    have hi := (hM855 X hx).2.2.1 ix ii
    have hz : ∑ j, c (ix j) • (outerSeven X ∘ ix) j = 0 := by
      calc
        _ = ∑ j : T, c j • outerSeven X j := e.sum_comp (fun j : T => c j • outerSeven X j)
        _ = ∑ j ∈ T, c j • outerSeven X j := Finset.sum_coe_sort T (fun j => c j • outerSeven X j)
        _ = ∑ j, c j • outerSeven X j := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have h0 : c j = 0 := by
            by_contra hne
            exact hj (hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩))
          rw [h0,zero_smul]
        _ = 0 := LinearMap.mem_ker.mp hc
    have hall := Fintype.linearIndependent_iff.mp hi (fun j => c (ix j)) hz
    apply hn
    funext j
    by_contra hh
    have hj : j ∈ T := hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    obtain ⟨k,hk⟩ := e.surjective ⟨j,hj⟩
    have he : ix k = j := congrArg Subtype.val hk
    exact hh (he ▸ hall k)
  obtain ⟨T,hT,hcT⟩ := Finset.exists_subset_card_eq h4
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simpa using hcT)).symm
  exact ⟨fun j => (e j).val,Subtype.val_injective.comp e.injective,
    fun j => (Finset.mem_filter.mp (hT (e j).property)).2⟩

private def weights (X : V) (c : W) : E →ₗ[ℝ] W where
  toFun z i := c i * ⟪X i,z⟫
  map_add' u v := by funext i; simp [inner_add_right,mul_add]
  map_smul' a v := by funext i; simp [real_inner_smul_right]; ring

private theorem weighted_range (hM855 : M855) {X : V} (hx : smallSeven X)
    {a : EdgeSpace 7} (hs : stressNull X a) (hrank : finrank ℝ (stress X a).range ≤ 3)
    {c : W} (hn : c ≠ 0) (hy : ip (normal X c) ∈ (form (stress X a)).range) :
    (weights X c).range = (stress X a).range := by
  obtain ⟨i,hi,hc⟩ := many_rows hM855 hx (normal_outer hx.1 hs hy) hn
  have hr := (hM855 X hx).2.1 i hi
  have inj : Function.Injective (weights X c) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    have ha : ∀ j, ⟪X (i j),z⟫ = 0 := by
      intro j
      have hj : c (i j) * ⟪X (i j),z⟫ = 0 := congrFun (LinearMap.mem_ker.mp hz) (i j)
      exact (mul_eq_zero.mp hj).resolve_left (hc j)
    have hker : ⊤ ≤ ((innerSL ℝ z).toLinearMap).ker := by
      rw [← (hr : Submodule.span ℝ (Set.range (X ∘ i)) = ⊤)]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (real_inner_comm _ _).trans (ha j)
    exact inner_self_eq_zero.mp (LinearMap.mem_ker.mp (hker (Submodule.mem_top : z ∈ ⊤)))
  have sub : (weights X c).range ≤ (stress X a).range := by
    rintro _ ⟨z,rfl⟩
    have eq : weights X c z = ∑ j, z j • (fun i => c i * X i j) := by
      funext i
      simp only [weights,LinearMap.coe_mk,AddHom.coe_mk,ixy,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (normal_range_aux hy j)
  apply Submodule.eq_of_le_of_finrank_le sub
  rw [LinearMap.finrank_range_of_inj inj,show finrank ℝ E = 3 from finrank_euclideanSpace_fin]
  exact hrank

/-- At rank at most three any nonzero radial vector in the image has nonzero
coefficient at every active row. Evaluating at one such row is injective. -/
private theorem radial_defect_one (hM855 : M855) {X : V} (hx : smallSeven X)
    {a : EdgeSpace 7} (hs : stressNull X a) (ha : a ≠ 0)
    (hrank : finrank ℝ (stress X a).range ≤ 3) :
    finrank ℝ ((form (stress X a)).range ⊓ (radial X).ker.dualAnnihilator :
      Submodule ℝ (Module.Dual ℝ V)) ≤ 1 := by
  obtain ⟨e,he⟩ : ∃ e, a e ≠ 0 := by by_contra! hh; exact ha (funext hh)
  let L := ip.comp (normal X)
  let F := (form (stress X a)).range
  let P := F.comap L
  let v : P →ₗ[ℝ] ℝ := (LinearMap.proj e.val.1).domRestrict P
  have hinj : Function.Injective v := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro c hc
    apply Subtype.ext
    change (c : W) = 0
    by_contra hn
    have hrow : (c : W) e.val.1 = 0 := LinearMap.mem_ker.mp hc
    have hm := (stress X a).mem_range_self (one e.val.2)
    rw [← weighted_range hM855 hx hs hrank hn c.property] at hm
    obtain ⟨z,hz⟩ := hm
    apply he
    rw [← entry X a e, ← hz]
    change (c : W) e.val.1 * ⟪X e.val.1,z⟫ = 0
    rw [hrow,zero_mul]
  rw [normal_ann hx.1, inf_comm, ← Submodule.map_comap_eq]
  refine (Submodule.finrank_map_le L P).trans ?_
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)

theorem stress_rank (hM855 : M855) (hM856 : M856)
    {X : V} (hx : smallSeven X) (hp : persistentAt X) (he : (repeatedEdges X).Nonempty)
    (ht : 8 ≤ tangentRank7 X) {a : EdgeSpace 7} (hs : stressNull X a) (hn : a ≠ 0) :
    finrank ℝ (stress X a).range = 2 := by
  let M := stress X a
  let A := admiss X
  let T := (radial X).ker
  let B := form M
  let Z := B.range ⊓ T.dualAnnihilator
  have h := iso_bound B (form_sym X a) A T inf_le_left
    (form_iso ((hM856 X hx hp he).2 a hs))
  have hA : tangentRank7 X + 3 ≤ finrank ℝ A := free_dim hM855 hx
  have hT : finrank ℝ T = 2 * 7 := tangent_dim hx.1
  have hR : finrank ℝ B.range = 3 * finrank ℝ M.range := form_dim M
  have hr : 2 ≤ finrank ℝ M.range := dim_two hs hn
  have hd : finrank ℝ Z ≤ 2 := radial_defect hM855 hx hs
  change finrank ℝ B.range + 2 * finrank ℝ A ≤ 2*(finrank ℝ Z + finrank ℝ T) at h
  change finrank ℝ M.range = 2
  have hr' : finrank ℝ M.range ≤ 3 := by omega
  have hd' : finrank ℝ Z ≤ 1 := radial_defect_one hM855 hx hs hn hr'
  omega

end
end Sphere.Proofs.M860
