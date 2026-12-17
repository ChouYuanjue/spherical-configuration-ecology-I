import SphereTasks.Part1B
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M138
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


private theorem rot_sub (X : Points n) : (rot X).range ≤ (radial X).ker := by
  rintro _ ⟨w,rfl⟩
  apply (radial_ker X _).mpr
  intro i
  change ⟪X i,spin w (X i)⟫ = 0
  have h := skew_spin w (X i) (X i)
  rw [real_inner_comm (X i)] at h
  linarith

private def center : Points n →ₗ[ℝ] E where
  toFun v := ∑ i,v i
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum]

private def dirs (X : Points n) : Submodule ℝ (Points n) :=
  (radial X).ker ⊓ center.ker

private theorem center_onto {X : Points 8} (hx : Configuration X) :
    ((radial X).ker.map center) = ⊤ := by
  have h : ∃ j, X 0 - ⟪X j,X 0⟫ • X j ≠ 0 := by
    by_contra! hf
    have hj (j : Fin 8) (hne : j ≠ 0) : X j = - X 0 := by
      have he := sub_eq_zero.mp (hf j)
      have hh := congrArg norm he
      rw [norm_smul,hx.2,hx.2,mul_one,Real.norm_eq_abs] at hh
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hh.symm with hp|hp
      · rw [hp,one_smul] at he
        exact (hne (hx.1 he.symm)).elim
      · rw [hp,neg_one_smul] at he
        rw [he,neg_neg]
    exact (by decide : (1 : Fin 8) ≠ 2)
      (hx.1 ((hj 1 (by decide)).trans (hj 2 (by decide)).symm))
  obtain ⟨j,hj⟩ := h
  let y := X 0 - ⟪X j,X 0⟫ • X j
  have hy : ⟪X j,y⟫ = 0 := by
    simp [y,inner_sub_right,real_inner_smul_right,hx.2]
  have hp : ⟪X 0,y⟫ ≠ 0 := by
    have he : ⟪y,y⟫ = ⟪X 0,y⟫ := by
      conv_lhs => lhs; unfold y
      simp [inner_sub_left,real_inner_smul_left,hy]
    rw [← he,real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hj)
  apply eq_top_iff.mpr
  intro z _
  let u := (⟪X 0,z⟫ / ⟪X 0,y⟫) • y
  have hu : ⟪X 0,z-u⟫ = 0 := by
    simp only [u,inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hp,sub_self]
  have hv : ⟪X j,u⟫ = 0 := by simp [u,real_inner_smul_right,hy]
  refine ⟨fun i => (if i = 0 then z-u else 0) + (if i = j then u else 0),?_,?_⟩
  · apply (radial_ker X _).mpr
    intro i
    rw [inner_add_right]
    split_ifs with h k k
    · rw [h,hu,← h,k,hv,add_zero]
    · rw [h,hu,inner_zero_right,add_zero]
    · rw [k,hv,inner_zero_right,add_zero]
    · simp
  · simp [center,Finset.sum_add_distrib]

private theorem dirs_rank {X : Points 8} (hx : Configuration X) :
    finrank ℝ (dirs X) = 13 := by
  have h := map_rank (radial X).ker center
  rw [center_onto hx,tangent_dim hx,finrank_top] at h
  have he : finrank ℝ E = 3 := finrank_euclideanSpace_fin
  rw [he] at h
  unfold dirs
  omega

private theorem full_rot (X : Points n) (hc : Centered X) :
    (rot X).range ≤ dirs X := by
  rintro _ ⟨w,rfl⟩
  refine ⟨rot_sub X (LinearMap.mem_range_self _ _),LinearMap.mem_ker.mpr ?_⟩
  change ∑ i,spin w (X i) = 0
  rw [← map_sum,show ∑ i, X i = 0 from hc,map_zero]

private theorem slice {X : Points 8} (hx : Configuration X) (hr : FullRank X)
    (hc : Centered X) : ∃ T : Submodule ℝ (Points 8),
    (rot X).range ⊔ T = dirs X ∧ finrank ℝ T = 10 := by
  obtain ⟨K,hK⟩ := (rot X).range.exists_isCompl
  let T := K ⊓ dirs X
  have ht : (rot X).range ⊔ T = dirs X := by
    unfold T
    rw [← sup_inf_assoc_of_le _ (full_rot X hc),hK.sup_eq_top,top_inf_eq]
  have hi : (rot X).range ⊓ T = ⊥ := by
    unfold T
    rw [← inf_assoc,hK.inf_eq_bot,bot_inf_eq]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (rot X).range T
  rw [ht,hi,dirs_rank hx,LinearMap.finrank_range_of_inj (rot_inj hr)] at h
  have he : finrank ℝ E = 3 := finrank_euclideanSpace_fin
  rw [he] at h
  simp only [finrank_bot,add_zero] at h
  exact ⟨T,ht,by omega⟩
private def edgeL (X : Points n) (i j : Fin n) : Points n →ₗ[ℝ] ℝ where
  toFun v := edgeD X v i j
  map_add' v w := by simp [edgeD,inner_add_left,inner_add_right]; ring
  map_smul' a v := by simp [edgeD,real_inner_smul_left,real_inner_smul_right]; ring

private abbrev Index (n : ℕ) := Option (Fin n × Fin n)
private def active (X : Points n) (q : ℝ) : Index n → Prop
  | none => True
  | some (i,j) => i < j ∧ ⟪X i,X j⟫ = q

private def col (X : Points n) : Index n → Points n →ₗ[ℝ] ℝ
  | none => ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      (deriv (fun t : ℝ => t^2) ⟪X i,X j⟫) • edgeL X i j
  | some (i,j) => edgeL X i j

private theorem col_none (X v : Points n) : col X none v = firstVar (fun t => t^2) X v := by
  simp [col,LinearMap.sum_apply,firstVar,edgeL]

/-- Apply Carathéodory to the active columns, then collect coefficients at
    their original indices. The support can only shrink. -/
private theorem sparse {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (v : ι → V) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1) (hz : ∑ i, c i • v i = 0) :
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i ∧ (0 < d i → 0 < c i)) ∧ ∑ i, d i = 1 ∧
      ∑ i, d i • v i = 0 ∧
      (Finset.univ.filter fun i => 0 < d i).card ≤ finrank ℝ V + 1 := by
  classical
  let J := Finset.univ.filter fun i => 0 < c i
  let S := {x : V | ∃ i, 0 < c i ∧ v i = x}
  have h1 : ∑ i ∈ J, c i = 1 := by
    rw [← hs]
    exact Finset.sum_filter_of_ne fun i _ hi => lt_of_le_of_ne (hc i) (Ne.symm hi)
  have h2 : ∑ i ∈ J, c i • v i = 0 := by
    rw [← hz]
    exact Finset.sum_filter_of_ne fun i _ hi =>
      lt_of_le_of_ne (hc i) (fun h => hi (by rw [← h, zero_smul]))
  have hm : (0:V) ∈ convexHull ℝ S := by
    have h := J.centerMass_mem_convexHull (w:=c) (z:=v) (s:=S) (fun i _ => hc i)
      (by rw [h1]; norm_num) (fun i hi => ⟨i,(Finset.mem_filter.mp hi).2,rfl⟩)
    rwa [Finset.centerMass_eq_of_sum_1 _ _ h1,h2] at h
  obtain ⟨κ,inst,z,w,hz',ha,hw,hw1,hw2⟩ := eq_pos_convex_span_of_mem_convexHull hm
  have pick (j : κ) : ∃ i, 0 < c i ∧ v i = z j := hz' (Set.mem_range_self j)
  choose u hu hv using pick
  let d := fun i => ∑ j, if u j = i then w j else 0
  have him (i : ι) (hi : 0 < d i) : i ∈ Finset.univ.image u := by
    by_contra h
    have hi' (j : κ) : u j ≠ i := fun e => h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩)
    simp [d,hi'] at hi
  refine ⟨d,?_,?_,?_,?_⟩
  · intro i
    refine ⟨Finset.sum_nonneg (fun j _ => ?_),fun h => ?_⟩
    · split
      · exact (hw j).le
      · exact le_rfl
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (him i h)
      exact hu j
  · unfold d
    rw [Finset.sum_comm]
    simpa using hw1
  · unfold d
    simp only [Finset.sum_smul,ite_smul,zero_smul]
    rw [Finset.sum_comm]
    simpa [hv] using hw2
  · calc
      _ ≤ (Finset.univ.image u).card :=
        Finset.card_le_card fun i hi => him i (Finset.mem_filter.mp hi).2
      _ ≤ Fintype.card κ := Finset.card_image_le
      _ ≤ _ := ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)


private theorem col_rot {X v : Points n} (h : v ∈ (rot X).range) (i : Index n) :
    col X i v = 0 := by
  obtain ⟨w,rfl⟩ := h
  have he (j k) : edgeD X (rot X w) j k = 0 := skew_spin w (X j) (X k)
  cases i with
  | none => simp [col_none,firstVar,he]
  | some p => exact he p.1 p.2

private def coef (a : ℝ) (w : GramMat n) : Index n → ℝ
  | none => a
  | some (i,j) => w i j

private theorem pack (X v : Points n) (d : Index n → ℝ) :
    ∑ i, d i * col X i v = d none * firstVar (fun t => t^2) X v +
      ∑ i, ∑ j, d (some (i,j)) * edgeD X v i j := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,col_none]
  rfl

private theorem count (d : Index n → ℝ) (hd : 0 ≤ d none) :
    (if d none = 0 then 0 else 1) +
    {p : Fin n × Fin n | 0 < d (some p)}.ncard =
    (Finset.univ.filter fun i => 0 < d i).card := by
  have he : {p : Fin n × Fin n | 0 < d (some p)}.toFinset =
      Finset.univ.filter fun p => 0 < d (some p) := by ext; simp
  rw [Set.ncard_eq_toFinset_card',he,Finset.card_filter,Finset.card_filter,
    Fintype.sum_option]
  rcases hd.eq_or_lt with h|h
  · simp [← h]
  · simp [h,h.ne']

end

end M138

theorem verifiedM138 (hM130 : M130) (hM137 : M137) : M138 := by
  intro X q a w hx hr hc hw
  obtain ⟨T,hT,ht⟩ := M138.slice hx hr hc
  let c := M138.coef a w
  let D : M138.Index 8 → Module.Dual ℝ T := fun i => (M138.col X i).domRestrict T
  have hmask (i) : 0 ≤ c i ∧ (0 < c i → M138.active X q i) := by
    cases i with
    | none => exact ⟨hw.1,fun _ => trivial⟩
    | some p => exact hw.2.1 p.1 p.2
  have h1 : ∑ i,c i = 1 := by
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    exact hw.2.2.1
  have h2 : ∑ i,c i • D i = 0 := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    change ∑ i,c i * M138.col X i v.val = 0
    have hv : v.val ∈ M138.dirs X := by
      rw [← hT]
      exact Submodule.mem_sup_right v.property
    rw [M138.pack]
    exact hw.2.2.2 v.val ((M138.radial_ker _ _).mp hv.1) (LinearMap.mem_ker.mp hv.2)
  obtain ⟨d,hd,hs,hz,hcard⟩ := M138.sparse D c (fun i => (hmask i).1) h1 h2
  refine ⟨d none,Matrix.of (fun i j => d (some (i,j))),⟨(hd none).1,?_,?_,?_⟩,?_⟩
  · intro i j
    exact ⟨(hd _).1,fun h => (hmask _).2 ((hd _).2 h)⟩
  · rw [Fintype.sum_option,Fintype.sum_prod_type] at hs
    exact hs
  · intro v ht hv
    have hv' : v ∈ (M138.rot X).range ⊔ T := by
      rw [hT]
      exact ⟨(M138.radial_ker _ _).mpr ht,LinearMap.mem_ker.mpr hv⟩
    obtain ⟨r,hr',t,ht',rfl⟩ := Submodule.mem_sup.mp hv'
    have h := LinearMap.congr_fun hz ⟨t,ht'⟩
    rw [LinearMap.sum_apply] at h
    change ∑ i,d i * M138.col X i t = 0 at h
    change d none * firstVar (fun s => s^2) X (r+t) +
      ∑ i, ∑ j, d (some (i,j)) * edgeD X (r+t) i j = 0
    rw [← M138.pack]
    simpa only [map_add,M138.col_rot hr',zero_add] using h
  · rw [Subspace.dual_finrank_eq,ht] at hcard
    exact le_trans (M138.count d (hd none).1).le hcard

end Sphere.Proofs
