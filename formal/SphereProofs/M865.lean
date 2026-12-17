import SphereTasks.Part1B
import SphereTasks.Part8C
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M865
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

private theorem gram_kernel (hM129 : M129) (X : Points n) (hx : Configuration X)
    (hr : FullRank X) : (radial X).ker ⊓ (vel X).ker = (rot X).range := by
  ext v
  have hv : v ∈ (vel X).ker ↔ ∀ i j, i < j → edgeD X v i j = 0 := by
    rw [LinearMap.mem_ker]
    exact ⟨fun h i j hij => congrFun h ⟨(i,j),hij⟩,fun h =>
      funext fun e => h e.val.1 e.val.2 e.property⟩
  rw [Submodule.mem_inf,radial_ker,hv]
  constructor
  · exact fun h => rot_mem.mpr ((hM129 n X v hx hr h.1).mp h.2)
  · intro h
    have ht := (radial_ker X v).mp (rot_sub X h)
    exact ⟨ht,(hM129 n X v hx hr ht).mpr (rot_mem.mp h)⟩

private theorem gram_rank (hM129 : M129) {X : Points 7} (hx : Configuration X)
    (hr : FullRank X) : finrank ℝ (gramTangent X) = 11 := by
  have h := map_rank (radial X).ker (vel X)
  rw [← gram_image,gram_kernel hM129 X hx hr,LinearMap.finrank_range_of_inj (rot_inj hr),
    tangent_dim hx] at h
  have he : finrank ℝ E = 3 := finrank_euclideanSpace_fin
  rw [he] at h
  omega

private def diff (X : Points n) : EdgeSpace n →ₗ[ℝ] (ChordIndex n → EdgeSpace n) where
  toFun b e f := if gramEdges X e = gramEdges X f then b e - b f else 0
  map_add' x y := by
    funext e f
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' a x := by
    funext e f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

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

private theorem diff_rank (X : Points 7) :
    groupDifference X = finrank ℝ ((gramTangent X).map (diff X)) := by
  rw [gramTangent,Submodule.map_span]
  unfold groupDifference
  apply congrArg (fun s : Set (ChordIndex 7 → EdgeSpace 7) => finrank ℝ (Submodule.span ℝ s))
  ext b
  constructor
  · rintro ⟨v,hv,hb⟩
    exact ⟨_,⟨v,hv,rfl⟩,(funext fun e => funext (hb e)).symm⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,fun _ _ => rfl⟩

private theorem control_rank (X : Points 7) :
    groupControl X = finrank ℝ ((gramTangent X).map (totals X)) := by
  rw [gramTangent,Submodule.map_span]
  unfold groupControl
  apply congrArg (fun s : Set (ℝ → ℝ) => finrank ℝ (Submodule.span ℝ s))
  ext b
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,totals_apply X v⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,totals_apply X v⟩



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


private theorem diff_ker (X : Points n) : (diff X).ker = edgeClasses X := by
  ext b
  rw [LinearMap.mem_ker,edgeClasses,mem_constant]
  constructor
  · intro h i j hij
    have hij' := congrFun (congrFun h i) j
    simpa [diff,hij,sub_eq_zero] using hij'
  · intro h
    funext i j
    by_cases he : gramEdges X i = gramEdges X j
    · simp [diff,he,h i j he]
    · simp [diff,he]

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

end
end M865

theorem verifiedM865 (hM129 : M129) : M865 := by
  intro X hx hr
  have diff := M865.map_rank (gramTangent X) (M865.diff X)
  rw [M865.diff_ker, M865.gram_rank hM129 hx hr, ← M865.diff_rank] at diff
  change groupDifference X + tangentRank7 X = 11 at diff
  have hin := M865.totals_inj X
  have le : (blockIntersection X).map (M865.totals X) ≤
      (gramTangent X).map (M865.totals X) := Submodule.map_mono inf_le_left
  have hle := Submodule.finrank_mono le
  rw [hin,← M865.control_rank] at hle
  change tangentRank7 X ≤ groupControl X at hle
  refine ⟨by omega, ?_, by omega⟩
  rw [← M865.image_eq]
  constructor
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq le
    rw [hin,← M865.control_rank]
    change tangentRank7 X = groupControl X
    omega
  · intro he
    rw [he,← M865.control_rank] at hin
    change groupControl X = tangentRank7 X at hin
    omega

end Sphere.Proofs
