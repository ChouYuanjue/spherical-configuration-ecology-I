import SphereWork.M581.LinearRank

/- Adapted from @qq290637843, PR #815, ConstraintMap.lean at d66cd83f (CC BY-NC 4.0).
   The calculation is included here in the independent M581 namespace. -/
namespace Sphere.Proofs.M581Work

open Sphere Sphere.Tasks Module
open scoped BigOperators RealInnerProductSpace

noncomputable section

def radialMap (X : Points 8) : Points 8 →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun v i := ⟪X i,v i⟫
  map_add' v w := by ext i; simp [inner_add_right]
  map_smul' a v := by ext i; simp [real_inner_smul_right]

def centerMap : Points 8 →ₗ[ℝ] E where
  toFun v := ∑ i : Fin 8, v i
  map_add' v w := by
    change (∑ i : Fin 8, (v i+w i)) = (∑ i : Fin 8, v i)+(∑ i : Fin 8, w i)
    rw [Finset.sum_add_distrib]
  map_smul' a v := by
    change (∑ i : Fin 8, a • v i) = a • (∑ i : Fin 8, v i)
    rw [Finset.smul_sum]

def constraintMap (X : Points 8) : Points 8 →ₗ[ℝ] ((Fin 8 → ℝ) × E) :=
  (radialMap X).prod centerMap

theorem constraint_ker (X v : Points 8) :
    v ∈ (constraintMap X).ker ↔ Tangent X v ∧ Centered v := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨fun i => congrFun (congrArg Prod.fst h) i, congrArg Prod.snd h⟩
  · rintro ⟨ht,hc⟩
    exact Prod.ext (funext ht) hc

def edgesMap {I : Type*} (X : Points 8) (edge : I → Fin 8 × Fin 8) :
    Points 8 →ₗ[ℝ] (I → ℝ) where
  toFun v e := edgeD X v (edge e).1 (edge e).2
  map_add' v w := by
    ext e
    simp [edgeD,inner_add_left,inner_add_right]; ring
  map_smul' a v := by
    ext e
    simp [edgeD,real_inner_smul_left,real_inner_smul_right]; ring

def activeMap (X : Points 8) (q : ℝ) :
    (constraintMap X).ker →ₗ[ℝ] (activeAt X q → ℝ) :=
  (edgesMap X (fun e : activeAt X q => e.val)).domRestrict (constraintMap X).ker

def tangentCenteredEquiv (X : Points 8) :
    (constraintMap X).ker ≃ {v : Points 8 // Tangent X v ∧ Centered v} where
  toFun v := ⟨v.val,(constraint_ker X v.val).mp v.property⟩
  invFun v := ⟨v.val,(constraint_ker X v.val).mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def precompose {U V : Type*} (e : U ≃ V) : (V → ℝ) ≃ₗ[ℝ] (U → ℝ) where
  toFun f := f ∘ e
  invFun f := f ∘ e.symm
  left_inv f := by funext x; simp
  right_inv f := by funext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem officialRank_eq_range (X : Points 8) (q : ℝ) :
    centeredContactRank X q = finrank ℝ (LinearMap.range (activeMap X q)) := by
  classical
  let rows := fun e : activeAt X q => fun v : {w : Points 8 // Tangent X w ∧ Centered w} =>
    edgeD X v.val e.val.1 e.val.2
  let L := precompose (tangentCenteredEquiv X)
  have hspan :
      (Submodule.span ℝ (Set.range rows)).map L.toLinearMap =
        Submodule.span ℝ (Set.range (fun i => fun x => activeMap X q x i)) := by
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨rows i,⟨i,rfl⟩,rfl⟩
  have e := (Submodule.equivMapOfInjective L.toLinearMap L.injective
    (Submodule.span ℝ (Set.range rows))).finrank_eq
  change finrank ℝ (Submodule.span ℝ (Set.range rows)) = _
  rw [e,hspan]
  exact finrank_function_rows (activeMap X q)

private theorem tangent_adjust (X : Points 8) (i j : Fin 8) (hne : i ≠ j)
    (hi : ⟪X i,X i⟫ = 1) (hj : ⟪X j,X j⟫ = 1)
    (hsep : |⟪X i,X j⟫| < 1) (w : E) :
    ∃ v : Points 8, Tangent X v ∧ centerMap v = w := by
  let c := ⟪X i,X j⟫
  let d := 1-c^2
  let b := X i-c • X j
  have hc : ⟪X j,X i⟫ = c := real_inner_comm (X i) (X j)
  have hd : d ≠ 0 := by
    have hh : |c| < 1 := hsep
    have hn : 1-c^2 > 0 := by
      have hs := abs_lt.mp hh
      nlinarith only [mul_pos (show 0 < 1-c by linarith [hs.2])
        (show 0 < 1+c by linarith [hs.1])]
    exact hn.ne'
  have hbJ : ⟪X j,b⟫ = 0 := by
    change ⟪X j,X i-c • X j⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,hc,hj,mul_one,sub_self]
  have hbI : ⟪X i,b⟫ = d := by
    change ⟪X i,X i-c • X j⟫ = 1-c^2
    rw [inner_sub_right,real_inner_smul_right,hi]
    change 1-c*c = 1-c^2
    ring
  let u := (⟪X i,w⟫ / d) • b
  have huJ : ⟪X j,u⟫ = 0 := by simp [u,real_inner_smul_right,hbJ]
  have huI : ⟪X i,w-u⟫ = 0 := by
    rw [inner_sub_right]
    have he : ⟪X i,u⟫ = ⟪X i,w⟫ := by
      change ⟪X i,(⟪X i,w⟫/d) • b⟫ = _
      rw [real_inner_smul_right,hbI,div_mul_cancel₀ _ hd]
    rw [he,sub_self]
  let v : Points 8 := fun k => (if k=i then w-u else 0)+(if k=j then u else 0)
  refine ⟨v,?_,?_⟩
  · intro k
    by_cases hki : k=i
    · subst k
      simp [v,hne,huI]
    · by_cases hkj : k=j
      · subst k
        simp [v,hki,huJ]
      · simp [v,hki,hkj]
  · change (∑ k : Fin 8, ((if k=i then w-u else 0)+(if k=j then u else 0))) = w
    rw [Finset.sum_add_distrib]
    simp

theorem constraint_surjective (X : Points 8) (hX : UnitPoints X)
    (i j : Fin 8) (hne : i ≠ j) (hsep : |⟪X i,X j⟫| < 1) :
    Function.Surjective (constraintMap X) := by
  rintro ⟨rad,z⟩
  have hinner (k : Fin 8) : ⟪X k,X k⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,hX k,one_pow]
  let v₀ : Points 8 := fun k => rad k • X k
  have hr : radialMap X v₀ = rad := by
    funext k
    change ⟪X k,rad k • X k⟫ = rad k
    rw [real_inner_smul_right,hinner k,mul_one]
  obtain ⟨v,ht,hv⟩ :=
    tangent_adjust X i j hne (hinner i) (hinner j) hsep (z-centerMap v₀)
  have h0 : radialMap X v = 0 := funext ht
  refine ⟨v+v₀,Prod.ext ?_ ?_⟩
  · change radialMap X (v+v₀) = rad
    rw [map_add,h0,hr,zero_add]
  · change centerMap (v+v₀) = z
    rw [map_add,hv,sub_add_cancel]

theorem constraint_dim (X : Points 8) (hs : Function.Surjective (constraintMap X)) :
    finrank ℝ (constraintMap X).ker = 13 := by
  have h := (constraintMap X).finrank_range_add_finrank_ker
  have hE : finrank ℝ E = 3 := by simp [E]
  have hP : finrank ℝ (Points 8) = 24 := by
    norm_num [Points,finrank_pi_fintype,hE]
  have hQ : finrank ℝ ((Fin 8 → ℝ) × E) = 11 := by
    norm_num [finrank_prod,Module.finrank_fin_fun,hE]
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,hP,hQ] at h
  omega

end

end Sphere.Proofs.M581Work
