/- The tangent and grouped-rank calculations were developed by GPT-6.3 Astra Persistent.
   The rank-only isotropic argument and completion are by GPT-6.2 Astra Ultra. -/
import SphereTasks.Part6
import SphereTasks.Part8C
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

namespace Sphere.Proofs
open Sphere.Tasks MeasureTheory Filter
open scoped RealInnerProductSpace

namespace M857
open Module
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

private theorem spin_extract {A : E →ₗ[ℝ] E} (ha : ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0) :
    spin (extract A) = A := by
  let e₀ := xyz 1 0 0
  let e₁ := xyz 0 1 0
  let e₂ := xyz 0 0 1
  have diag0 := ha e₀ e₀
  have diag1 := ha e₁ e₁
  have diag2 := ha e₂ e₂
  have h01 := ha e₀ e₁
  have h12 := ha e₁ e₂
  have h20 := ha e₂ e₀
  simp [e₀,e₁,e₂,xyz,PiLp.inner_apply,Fin.sum_univ_succ] at diag0 diag1 diag2 h01 h12 h20
  apply LinearMap.ext
  intro x
  have h0 := ha e₀ x
  have h1 := ha e₁ x
  have h2 := ha e₂ x
  simp [e₀,e₁,e₂,xyz,PiLp.inner_apply,Fin.sum_univ_succ] at h0 h1 h2
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spin,extract,xyz]
  · linear_combination -h0 + x 0*diag0 + x 2*h20
  · linear_combination -h1 + x 1*diag1 + x 0*h01
  · linear_combination -h2 + x 2*diag2 + x 1*h12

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

private theorem rot_mem {X v : Points n} :
    v ∈ (rot X).range ↔ Rotational X v := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨spin w,skew_spin w,fun _ => rfl⟩
  · rintro ⟨A,ha,hv⟩
    refine ⟨extract A,?_⟩
    ext i : 1
    change spin (extract A) (X i) = v i
    rw [spin_extract ha,hv]

private theorem rot_inj {X : Points n} (hX : FullRank X) : Function.Injective (rot X) := by
  intro w z h
  have hs : spin w = spin z := LinearMap.ext_on_range hX (fun i => congrFun h i)
  exact (extract_spin w).symm.trans ((congrArg extract hs).trans (extract_spin z))

private theorem rot_sub (X : Points n) : (rot X).range ≤ (radial X).ker := by
  intro v hv
  obtain ⟨A,ha,hv⟩ := rot_mem.mp hv
  apply (radial_ker X v).mpr
  intro i
  rw [hv]
  have ht := ha (X i) (X i)
  rw [real_inner_comm (X i)] at ht
  linarith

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


private theorem rigid (X v : Points n) (hr : FullRank X) (ht : Tangent X v) :
    (∀ i j, i < j → edgeD X v i j = 0) ↔ Rotational X v := by
  constructor
  · intro h
    have hs (i j) : ⟪v i,X j⟫ + ⟪X i,v j⟫ = 0 := by
      rcases lt_trichotomy i j with hij|rfl|hij
      · exact h i j hij
      · rw [real_inner_comm (X i),ht,zero_add]
      have hh := h j i hij
      rw [real_inner_comm (X j),real_inner_comm (v j),add_comm]
      exact hh
    let T := Fintype.linearCombination ℝ X
    let U := Fintype.linearCombination ℝ v
    have hsur : Function.Surjective T := by
      rw [← LinearMap.range_eq_top,Fintype.range_linearCombination]
      exact hr
    obtain ⟨G,hG⟩ := LinearMap.exists_rightInverse_of_surjective T (LinearMap.range_eq_top.mpr hsur)
    let A := U.comp G
    have hA (x i) : ⟪A x,X i⟫ + ⟪x,v i⟫ = 0 := by
      have hg : T (G x) = x := LinearMap.congr_fun hG x
      have hv (c) : ⟪U c,X i⟫ + ⟪T c,v i⟫ = 0 := by
        simp only [U,T,Fintype.linearCombination_apply,sum_inner,real_inner_smul_left,
          ← Finset.sum_add_distrib,← mul_add,hs,mul_zero,Finset.sum_const_zero]
      change ⟪U (G x), X i⟫ + ⟪x, v i⟫ = 0
      simpa only [hg] using hv (G x)
    have he (i) : v i = A (X i) := by
      apply ext_inner_left ℝ
      intro y
      obtain ⟨c,rfl⟩ := hsur y
      change ⟪∑ j, c j • X j,v i⟫ = ⟪∑ j, c j • X j,A (X i)⟫
      rw [sum_inner,sum_inner]
      exact Finset.sum_congr rfl fun j _ => by
        rw [real_inner_smul_left,real_inner_smul_left,real_inner_comm (A _) (X j)]
        exact congrArg (c j * ·) (by linarith only [hs j i,hA (X i) j,real_inner_comm (v j) (X i)])
    refine ⟨A,?_,he⟩
    intro x y
    obtain ⟨c,rfl⟩ := hsur y
    simp only [T,Fintype.linearCombination_apply,map_sum,map_smul,inner_sum,
      real_inner_smul_right,← Finset.sum_add_distrib,← mul_add]
    exact Finset.sum_eq_zero fun j _ => by rw [← he,hA,mul_zero]
  · rintro ⟨A,hA,he⟩ i j _
    unfold edgeD
    rw [he,he]
    exact hA _ _
private theorem gram_kernel (X : Points n)
    (hr : FullRank X) : (radial X).ker ⊓ (vel X).ker = (rot X).range := by
  ext v
  have hv : v ∈ (vel X).ker ↔ ∀ i j, i < j → edgeD X v i j = 0 := by
    rw [LinearMap.mem_ker]
    exact ⟨fun h i j hij => congrFun h ⟨(i,j),hij⟩,fun h =>
      funext fun e => h e.val.1 e.val.2 e.property⟩
  rw [Submodule.mem_inf,radial_ker,hv]
  constructor
  · exact fun h => rot_mem.mpr ((rigid X v hr h.1).mp h.2)
  · intro h
    have ht := (radial_ker X v).mp (rot_sub X h)
    exact ⟨ht,(rigid X v hr ht).mpr (rot_mem.mp h)⟩

private theorem gram_rank {X : Points 7} (hx : Configuration X)
    (hr : FullRank X) : finrank ℝ (gramTangent X) = 11 := by
  have h := map_rank (radial X).ker (vel X)
  rw [← gram_image,gram_kernel X hr,LinearMap.finrank_range_of_inj (rot_inj hr),
    tangent_dim hx] at h
  have he : finrank ℝ E = 3 := finrank_euclideanSpace_fin
  rw [he] at h
  omega

private def totals (X : Points n) : EdgeSpace n →ₗ[ℝ] (ℝ → ℝ) where
  toFun b t := ∑ e ∈ Finset.univ.filter (fun e => gramEdges X e = t), b e
  map_add' x y := by funext t; simp [Finset.sum_add_distrib]
  map_smul' a b := by funext t; simp [Finset.mul_sum]

private theorem totals_apply (X v : Points n) :
    totals X (edgeVelocity X v) = groupedD X v := by
  funext t
  let p := fun e : Fin n × Fin n => e.1 < e.2
  let f := fun e : Fin n × Fin n =>
    if ⟪X e.1,X e.2⟫ = t then edgeD X v e.1 e.2 else 0
  have h := Finset.sum_subtype (p:=p) (F:=inferInstanceAs (Fintype (ChordIndex n))) (Finset.univ.filter p)
    (by intro e; simp) f
  change (∑ e ∈ Finset.univ.filter (fun e => gramEdges X e = t), edgeVelocity X v e)
    = groupedD X v t
  rw [Finset.sum_filter]
  change (∑ e : Subtype p, f e.val) = _
  rw [← h,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [f,groupedD,Finset.sum_filter,ite_and]

private theorem mem_constant (s : ChordIndex n → ChordIndex n → Prop) (b : EdgeSpace n) :
    b ∈ constantOnEdges s ↔ ∀ i j, s i j → b i = b j := by
  refine ⟨?_, fun h => Submodule.subset_span h⟩
  intro hb
  induction hb using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun _ _ _ => rfl
  | add _ _ _ _ ih ik =>
    intro i j h
    simp only [Pi.add_apply, ih i j h, ik i j h]
  | smul _ _ _ ih =>
    intro i j h
    simp only [Pi.smul_apply, ih i j h]

/-- Restrict the ordinary dot product to the subspace and use its dual. -/
private theorem project {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (ι → ℝ)) (b : ι → ℝ) :
    ∃ w ∈ W, (∀ v ∈ W, (b-w) ⬝ᵥ v = 0) ∧
      ∀ u ∈ W, (∀ v ∈ W, (b-u) ⬝ᵥ v = 0) → u = w := by
  let L : (ι → ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
    W.subtype.dualMap ∘ₗ (dotProductEquiv ℝ ι).toLinearMap
  let D : W →ₗ[ℝ] Module.Dual ℝ W := L.domRestrict W
  have ev (x : ι → ℝ) (v : W) : L x v = x ⬝ᵥ v.val := by
    simp only [L, LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.subtype_apply,
      LinearEquiv.coe_coe, dotProductEquiv_apply_apply]
  have ev' (x : W) : D x = L x.val := rfl
  have inj : Function.Injective D := by
    intro x y h
    rw [ev',ev'] at h
    have hh := LinearMap.congr_fun h (x-y)
    rw [ev, ev, ← sub_eq_zero, ← sub_dotProduct, Submodule.coe_sub,
      dotProduct_self_eq_zero, sub_eq_zero] at hh
    exact Subtype.ext hh
  have rank : Module.finrank ℝ W = Module.finrank ℝ (Module.Dual ℝ W) :=
    Subspace.dual_finrank_eq.symm
  have surj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj
  obtain ⟨w, hw⟩ := surj (L b)
  refine ⟨w.val, w.property, ?_, ?_⟩
  · intro v hv
    rw [sub_dotProduct, sub_eq_zero, ← ev b ⟨v,hv⟩, ← ev w.val ⟨v,hv⟩, ← ev', hw]
  · intro u hu hv
    have eq : D ⟨u,hu⟩ = L b := by
      apply LinearMap.ext
      intro z
      rw [ev', ev, ev]
      have h := hv z.val z.property
      rw [sub_dotProduct, sub_eq_zero] at h
      exact h.symm
    exact congrArg Subtype.val (inj (eq.trans hw.symm))


private theorem totals_zero (X : Points n) (b : EdgeSpace n) :
    totals X b = 0 ↔ ∀ s ∈ edgeClasses X, s ⬝ᵥ b = 0 := by
  constructor
  · intro h s hs
    let J := Finset.univ.image (gramEdges X)
    have hj : ∀ i ∈ Finset.univ, gramEdges X i ∈ J := fun i hi => Finset.mem_image_of_mem _ hi
    unfold dotProduct
    rw [← Finset.sum_fiberwise_of_maps_to hj]
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp ht
    have hf : ∑ i ∈ Finset.univ.filter (fun i => gramEdges X i = t), b i = 0 := congrFun h t
    rw [← mul_zero (s e),← hf,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have heq := (mem_constant _ s).mp hs i e ((Finset.mem_filter.mp hi).2.trans he.symm)
    rw [heq]
  · intro h
    funext t
    let s := fun i => if gramEdges X i = t then (1:ℝ) else 0
    have hs : s ∈ edgeClasses X := by
      refine (mem_constant _ _).mpr ?_
      intro i j h
      simp only [s,h]
    simpa [totals,dotProduct,s,Finset.sum_filter,ite_mul] using (h s hs)

private theorem totals_inj (X : Points n) :
    finrank ℝ ((blockIntersection X).map (totals X)) = finrank ℝ (blockIntersection X) := by
  have hk : blockIntersection X ⊓ (totals X).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro b hb
    exact dotProduct_self_eq_zero.mp
      ((totals_zero X b).mp (LinearMap.mem_ker.mp hb.2) b hb.1.2)
  have h := map_rank (blockIntersection X) (totals X)
  rw [hk] at h
  simpa using h

private theorem image_eq (X : Points n) :
    (blockIntersection X).map (totals X) = (gramTangent X).map (totals X) ↔
      preservesClasses X (edgeClasses X) := by
  constructor
  · intro heq s hs
    obtain ⟨w,hw,hr,_⟩ := project (gramTangent X) s
    have hm : totals X w ∈ (blockIntersection X).map (totals X) := by
      rw [heq]
      exact ⟨w,hw,rfl⟩
    obtain ⟨y,hy,he⟩ := hm
    have hv : w-y ∈ gramTangent X := (gramTangent X).sub_mem hw hy.1
    have h0 := (totals_zero X (w-y)).mp (by rw [map_sub,he,sub_self])
    have hd := hr (w-y) hv
    rw [sub_dotProduct,h0 s hs,zero_sub,neg_eq_zero] at hd
    have hwye : w = y := sub_eq_zero.mp (dotProduct_self_eq_zero.mp (by
      rw [sub_dotProduct,hd,h0 y hy.2,sub_self]))
    exact ⟨w,hw,hwye.symm ▸ hy.2,hr⟩
  · intro hp
    refine le_antisymm (Submodule.map_mono inf_le_left) ?_
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨y,hy,hr,_⟩ := project (blockIntersection X) w
    refine ⟨y,hy,Eq.symm ?_⟩
    rw [← sub_eq_zero,← map_sub,totals_zero]
    intro s hs
    obtain ⟨u,hu,hsu,hr'⟩ := hp s hs
    have hu0 : (s-u) ⬝ᵥ (w-y) = 0 := hr' (w-y) ((gramTangent X).sub_mem hw hy.1)
    rw [sub_dotProduct,dotProduct_comm u,hr u ⟨hu,hsu⟩,sub_zero] at hu0
    exact hu0

private theorem group_image {X : Points 7} (hp : preservesClasses X (edgeClasses X)) :
    finrank ℝ ((gramTangent X).map (totals X)) = tangentRank7 X := by
  rw [← (image_eq X).mpr hp,totals_inj]
  rfl

private theorem group_max {X : Points 7} {r} (hp : preservesClasses X (edgeClasses X))
    (h : EdgeRank X r) : r ≤ tangentRank7 X := by
  let V := (gramTangent X).map (totals X)
  obtain ⟨v,hv,hi⟩ := h
  let b : Fin r → V := fun i => ⟨groupedD X (v i),edgeVelocity X (v i),
    Submodule.subset_span ⟨v i,hv i,rfl⟩,totals_apply X (v i)⟩
  have hb : LinearIndependent ℝ b := LinearIndependent.of_comp V.subtype hi
  rw [← group_image hp]
  simpa using hb.fintype_card_le_finrank

private theorem group_min {X : Points 7} (hp : preservesClasses X (edgeClasses X)) :
    EdgeRank X (tangentRank7 X) := by
  rw [← group_image hp]
  let V := (gramTangent X).map (totals X)
  let b := Module.finBasis ℝ V
  have hv (i) : ∃ v, Tangent X v ∧ groupedD X v = (b i).val := by
    obtain ⟨x,hx,he⟩ := (b i).property
    rw [gram_image] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    exact ⟨v,(radial_ker X v).mp hv,(totals_apply X v).symm.trans he⟩
  choose v hv he using hv
  refine ⟨v,hv,?_⟩
  simp_rw [he]
  exact b.linearIndependent.map' V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)

private theorem full (hM855 : M855) {X} (h : smallSeven X) : FullRank X := by
  let i : Fin 4 → Fin 7 := Fin.castLE (by decide)
  have hi : Function.Injective i := Fin.castLE_injective _
  rw [FullRank,eq_top_iff,← (show Submodule.span ℝ (Set.range (X ∘ i)) = ⊤ from
    (hM855 X h).2.1 i hi)]
  exact Submodule.span_mono (Set.range_comp_subset_range _ _)

private theorem no_repeat (hM855 : M855) {X} (h : smallSeven X) (he : repeatedEdges X = ∅) :
    tangentRank7 X = 11 := by
  have ht : edgeClasses X = ⊤ := by
    rw [eq_top_iff]
    intro a _
    apply (mem_constant _ _).mpr
    intro i j hg
    by_cases hij : i = j
    · rw [hij]
    have hh : i ∈ repeatedEdges X := ⟨j,hij,hg⟩
    rw [he] at hh
    exact hh.elim
  rw [tangentRank7,blockIntersection,ht,inf_top_eq]
  exact gram_rank h.1 (full hM855 h)

private def admiss (X : Points 7) := (radial X).ker ⊓ (edgeClasses X).comap (vel X)

private theorem free_dim (hM855 : M855) {X} (h : smallSeven X) :
    finrank ℝ (admiss X) = tangentRank7 X + 3 := by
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
  have hf := full hM855 h
  rw [he,hk,gram_kernel X hf,LinearMap.finrank_range_of_inj (rot_inj hf)] at hh
  have hd : finrank ℝ E = 3 := finrank_euclideanSpace_fin
  rw [hd] at hh
  exact hh.symm

private abbrev I := Fin 7
private abbrev W := Vec 7
private abbrev V := Points 7
private abbrev C := ChordIndex 7

/-- Symmetric stress matrix including its diagonal entries. -/
private def stress (X : V) (a : EdgeSpace 7) : W →ₗ[ℝ] W where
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
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

private def Sym (M : W →ₗ[ℝ] W) : Prop := ∀ v w, M v ⬝ᵥ w = v ⬝ᵥ M w

private theorem stress_sym (X : V) (a : EdgeSpace 7) : Sym (stress X a) := by
  intro v w
  rw [dotProduct_comm v,matrix_form,matrix_form]
  exact Finset.sum_congr rfl fun e _ => by ring

private def one (i : I) : W := fun j => if j = i then 1 else 0

private theorem coord (i : I) (z : W) : z ⬝ᵥ one i = z i := by simp [one,dotProduct]
private theorem flip {M} (hs : Sym M) (i j) : M (one i) j = M (one j) i := by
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

private theorem entry (X : V) (a : EdgeSpace 7) (e : C) :
    stress X a (one e.val.2) e.val.1 = a e := by
  simp only [stress,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_eq_single e]
  · have he := e.property.ne
    simp [one,he,he.symm]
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
/-- Rank-only version of the isotropic-dimension argument; no eigenvalues are needed. -/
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

private abbrev J := Fin 3
private def coords : V ≃ₗ[ℝ] (J → W) where
  toFun v j i := v i j
  invFun c i := xyz (c 0 i) (c 1 i) (c 2 i)
  left_inv v := by funext i; apply PiLp.ext; intro j; fin_cases j <;> rfl
  right_inv c := by funext j i; fin_cases j <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coords_apply (v : V) (j : J) (i : I) : coords v j i = v i j := rfl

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
      simp [Points,E,finrank_pi_fintype,finrank_euclideanSpace_fin]
    have hW : finrank ℝ W = 7 := by simp [finrank_pi_fintype]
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
  have hW : finrank ℝ W = 7 := by simp [finrank_pi_fintype]
  have hr2 : 5 ≤ finrank ℝ (outerSum X).range := hr.trans hd
  have he2 : finrank ℝ (outerSum X).range + finrank ℝ (outerSum X).ker = 7 := he.trans hW
  omega
private def basis (k : J) : E := EuclideanSpace.single k 1

private theorem coord_in {X : V} (hx : Configuration X) {a : EdgeSpace 7} (hs : stressNull X a)
    (k : J) : stress X a (coords X k) = 0 := by
  let e := basis k
  have hk (x : E) : ⟪e,x⟫ = x k := by simp [e,basis,EuclideanSpace.inner_single_left]
  have hh (x : E) : ⟪x,e⟫ = x k := (real_inner_comm _ _).trans (hk _)
  have hsum (w : W) : stress X a (coords X k) ⬝ᵥ w = 0 := by
    let v : V := fun i => w i • (e - (X i k) • X i)
    have ht : Tangent X v := by
      intro i
      simp [v,real_inner_smul_right,inner_sub_right,hh,real_inner_self_eq_norm_sq,hx.2 i]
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

private theorem normal_forces_three (hM855 : M855) {X : V} (hx : smallSeven X)
    {a : EdgeSpace 7} (hs : stressNull X a) {c : W} (hn : c ≠ 0)
    (hy : ip (normal X c) ∈ (form (stress X a)).range) :
    3 ≤ finrank ℝ (stress X a).range := by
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
  have h := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,show finrank ℝ E = 3 from finrank_euclideanSpace_fin] at h
  exact h

private theorem deficit {X : V} (hM855 : M855) (hM856 : M856)
    (hx : smallSeven X) (hp : persistentAt X) (he : (repeatedEdges X).Nonempty) :
    tangentRank7 X ≤ 8 := by
  obtain ⟨hz,hq⟩ := hM856 X hx hp he
  obtain ⟨a,hs,hn⟩ := hz
  let M := stress X a
  let A := admiss X
  let T := (radial X).ker
  let B := form M
  let Z := B.range ⊓ T.dualAnnihilator
  have h := iso_bound B (form_sym X a) A T inf_le_left (form_iso (hq a hs))
  have hA := free_dim hM855 hx
  have hT := tangent_dim hx.1
  have hR := form_dim M
  have hr : 2 ≤ finrank ℝ M.range := dim_two hs hn
  have hd : finrank ℝ Z ≤ 2 := radial_defect hM855 hx hs
  change finrank ℝ B.range + 2 * finrank ℝ A ≤ 2*(finrank ℝ Z + finrank ℝ T) at h
  change finrank ℝ A = tangentRank7 X + 3 at hA
  change finrank ℝ T = 2 * 7 at hT
  change finrank ℝ B.range = 3 * finrank ℝ M.range at hR
  by_cases h3 : 3 ≤ finrank ℝ M.range
  · omega
  have heq : Z = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro b ⟨hb,hb'⟩
    change b ∈ (radial X).ker.dualAnnihilator at hb'
    rw [normal_ann hx.1] at hb'
    obtain ⟨c,rfl⟩ := hb'
    by_cases hc : c = 0
    · simp [hc]
    · exact (h3 (normal_forces_three hM855 hx hs hc hb)).elim
  rw [heq,finrank_bot] at hd
  rw [heq,finrank_bot] at h
  omega

end

end M857

theorem verifiedM857 (hM634 : M634) (hM852 : M852) (hM855 : M855) (hM856 : M856) : M857 := by
  intro X hx hp
  obtain ⟨m,U,Y,f,a,hy,ha,he⟩ := hp
  have hr := (hM852 7 m U Y f hy a ha).1
  rw [← he] at hr
  refine ⟨M857.group_min hr,fun h => (Nat.not_succ_le_self _) (M857.group_max hr h),
    M857.no_repeat hM855 hx,fun he' => ⟨M857.group_max hr ((hM634 X hx.1 hx.2.1 hx.2.2).2.2),?_⟩⟩
  exact M857.deficit hM855 hM856 hx ⟨m,U,Y,f,a,hy,ha,he⟩ he'

end Sphere.Proofs
