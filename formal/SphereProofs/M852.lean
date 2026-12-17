import SphereTasks.Part1B
import SphereTasks.Part8C
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M852
open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
variable {n m : ℕ}

private theorem edge_sum (g : Fin n → Fin n → ℝ) :
    (∑ e : ChordIndex n, g e.val.1 e.val.2) =
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
  let p := fun e : Fin n × Fin n => e.1 < e.2
  have h := Finset.sum_subtype (p:=p) (F:=inferInstanceAs (Fintype (ChordIndex n)))
    (Finset.univ.filter p) (by intro e; simp) (fun e => g e.1 e.2)
  rw [← h,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Finset.sum_filter]

private theorem along_edge {Y : ℝ → Points n} {X v : Points n} (hy : Y 0 = X)
    (hd : ∀ i, HasDerivAt (fun t => Y t i) (v i) 0) (e : ChordIndex n) :
    HasDerivAt (fun t => gramEdges (Y t) e) (edgeVelocity X v e) 0 := by
  simpa only [hy,gramEdges,edgeVelocity,edgeD,add_comm] using
    HasDerivAt.inner ℝ (hd e.val.1) (hd e.val.2)

private theorem line {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (a p : B) : HasDerivAt (fun s : ℝ => a+s • p) p 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const p).const_add a

private theorem along {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : Vec m → B} {a : Vec m} (h : DifferentiableAt ℝ F a) (p : Vec m) :
    HasDerivAt (fun s : ℝ => F (a+s • p)) (fderiv ℝ F a p) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line a p) (by simp)

private theorem force {F : Vec m → ℝ → ℝ} {a : Vec m} {x u : ℝ}
    (ha : DifferentiableAt ℝ (fun p : Vec m × ℝ => deriv (F p.1) p.2) (a,x))
    (p : Vec m) {z : ℝ → ℝ} (hz : z 0 = x) (hd : HasDerivAt z u 0) :
    HasDerivAt (fun s => deriv (F (a+s • p)) (z s))
      (fderiv ℝ (fun y => deriv (F y) x) a p + iteratedDeriv 2 (F a) x * u) 0 := by
  let H := fun y : Vec m × ℝ => deriv (F y.1) y.2
  let L := fderiv ℝ H (a,x)
  have hF : HasFDerivAt H L (a,x) := ha.hasFDerivAt
  have h1 : L (p,0) = fderiv ℝ (fun y => deriv (F y) x) a p := by
    have hg : DifferentiableAt ℝ (fun y => deriv (F y) x) a := by
      have hg1 : DifferentiableAt ℝ (fun y : Vec m => (y,x)) a := by fun_prop
      have hg2 : DifferentiableAt ℝ H ((fun y : Vec m => (y,x)) a) := ha
      exact hg2.comp a hg1
    exact (hF.comp_hasDerivAt_of_eq 0
      ((line a p).prodMk (hasDerivAt_const _ x)) (by simp)).unique (along hg p)
  have h2 : L (0,1) = iteratedDeriv 2 (F a) x := by
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact (hF.comp_hasDerivAt_of_eq x
      ((hasDerivAt_const _ a).prodMk (hasDerivAt_id' x)) rfl).deriv.symm
  have ht : HasDerivAt (fun s => deriv (F (a+s • p)) (z s)) (L (p,u)) 0 :=
    hF.comp_hasDerivAt_of_eq 0 ((line a p).prodMk hd) (by simp [hz])
  rw [show (p,u) = (p,(0:ℝ)) + u • ((0:Vec m),(1:ℝ)) by ext <;> simp,
    map_add,map_smul,h1,h2,smul_eq_mul,mul_comm u] at ht
  exact ht

private theorem test_path {Y : ℝ → Points n} {X v : Points n} (hy : Y 0 = X)
    (hd : ∀ i, HasDerivAt (fun t => Y t i) (v i) 0)
    (hc : ∀ᶠ s in 𝓝 (0:ℝ), Configuration (Y s))
    (w d : Points n) (hw : Tangent X w) (hdw : ∀ i, ⟪X i,d i⟫ + ⟪v i,w i⟫ = 0) :
    ∃ Z : ℝ → Points n, Z 0 = w ∧ (∀ i, HasDerivAt (fun t => Z t i) (d i) 0) ∧
      ∀ᶠ s in 𝓝 (0:ℝ), Tangent (Y s) (Z s) := by
  let R := fun s : ℝ => fun i => w i + s • d i
  let Z := fun s i => R s i - ⟪Y s i,R s i⟫ • Y s i
  refine ⟨Z,?_,?_,?_⟩
  · funext i
    simp [Z,R,hy,hw i]
  · intro i
    have hR : HasDerivAt (fun t => R t i) (d i) 0 := line _ _
    have hz : HasDerivAt (fun t => ⟪Y t i,R t i⟫) 0 0 := by
      simpa [hy,show R 0 i = w i by simp [R],hdw i] using HasDerivAt.inner ℝ (hd i) hR
    simpa [Z,hy,show R 0 i = w i by simp [R],hw i] using hR.fun_sub (hz.fun_smul (hd i))
  · filter_upwards [hc] with s hs
    intro i
    simp [Z,inner_sub_right,real_inner_smul_right,hs.2 i]

private theorem moving_edge {Y Z : ℝ → Points n} {X v w d : Points n}
    (hy : Y 0 = X) (hz : Z 0 = w)
    (hd : ∀ i, HasDerivAt (fun t => Y t i) (v i) 0)
    (he : ∀ i, HasDerivAt (fun t => Z t i) (d i) 0)
    (e : ChordIndex n) :
    HasDerivAt (fun t => edgeVelocity (Y t) (Z t) e)
      (edgeVelocity X d e + edgeVelocity v w e) 0 := by
  let i := e.val.1
  let j := e.val.2
  have h := (HasDerivAt.inner ℝ (he i) (hd j)).fun_add (HasDerivAt.inner ℝ (hd i) (he j))
  rw [hy,hz] at h
  change HasDerivAt _ (edgeD X d i j + edgeD v w i j) 0
  unfold edgeD
  rw [show ⟪d i,X j⟫ + ⟪X i,d j⟫ + (⟪w i,v j⟫ + ⟪v i,w j⟫) =
    ⟪w i,v j⟫ + ⟪d i,X j⟫ + (⟪X i,d j⟫ + ⟪v i,w j⟫) by ring]
  exact h

private def Response (f : ℝ → ℝ) (X v : Points n) (b : EdgeSpace n) : Prop :=
  ∀ w d : Points n, Tangent X w → (∀ i, ⟪X i,d i⟫ + ⟪v i,w i⟫ = 0) →
    b ⬝ᵥ edgeVelocity X w +
      ∑ e, (iteratedDeriv 2 f (gramEdges X e) * edgeVelocity X v e * edgeVelocity X w e +
        deriv f (gramEdges X e) * (edgeVelocity X d e + edgeVelocity v w e)) = 0

private theorem response {Y : ℝ → Points n} {X v : Points n} (hy : Y 0 = X)
    (hd : ∀ i, HasDerivAt (fun t => Y t i) (v i) 0)
    (hc : ∀ᶠ s in 𝓝 (0:ℝ), Configuration (Y s))
    (F : ℝ → ℝ → ℝ) (hstat : ∀ᶠ s in 𝓝 (0:ℝ), Stationary (F s) (Y s))
    (b : EdgeSpace n) (hf : ∀ e, HasDerivAt (fun s => deriv (F s) (gramEdges (Y s) e))
      (b e + iteratedDeriv 2 (F 0) (gramEdges X e) * edgeVelocity X v e) 0) :
    Response (F 0) X v b := by
  intro w d hw hdw
  obtain ⟨Z,hz,he,ht⟩ := test_path hy hd hc w d hw hdw
  let g := fun (e : ChordIndex n) (s : ℝ) => deriv (F s) (gramEdges (Y s) e) *
    edgeVelocity (Y s) (Z s) e
  let r := fun (e : ChordIndex n) =>
    (b e + iteratedDeriv 2 (F 0) (gramEdges X e) * edgeVelocity X v e) *
      edgeVelocity X w e + deriv (F 0) (gramEdges X e) *
        (edgeVelocity X d e + edgeVelocity v w e)
  have hg (e) : HasDerivAt (g e) (r e) 0 := by
    simpa only [g,r,hy,hz] using (hf e).fun_mul (moving_edge hy hz hd he e)
  have hsum := HasDerivAt.fun_sum (A:=g) (A':=r) (u:=Finset.univ) (fun e _ => hg e)
  have heq : (fun s => ∑ e, g e s) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    filter_upwards [hstat,ht] with s hstat' ht'
    have h := hstat' _ ht'
    unfold firstVar at h
    rw [← edge_sum (fun i j => deriv (F s) ⟪Y s i,Y s j⟫ * edgeD (Y s) (Z s) i j)] at h
    exact h
  have hzero := hsum.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq heq)
  simp only [r,add_mul,add_assoc,Finset.sum_add_distrib] at hzero
  simpa only [dotProduct,Finset.sum_add_distrib] using hzero

private theorem zero_response {f : ℝ → ℝ} {X v : Points n} {b : EdgeSpace n}
    (hx : Configuration X) (hr : Response f X v b) (ht : Tangent X v) (hn : Nondegenerate f X)
    (hb : b ⬝ᵥ edgeVelocity X v = 0) : Rotational X v := by
  by_contra h
  let d := fun i => -(‖v i‖^2) • X i
  have hd (i) : ⟪X i,d i⟫ + ⟪v i,v i⟫ = 0 := by
    simp [d,real_inner_smul_right,hx.2]
  have h0 := hr v d ht hd
  rw [hb,zero_add] at h0
  have he : secondVar f X v = 0 := by
    unfold secondVar
    rw [← edge_sum (fun i j => iteratedDeriv 2 f ⟪X i,X j⟫ * (edgeD X v i j)^2 +
      deriv f ⟪X i,X j⟫ * (2 * ⟪v i,v j⟫ - ⟪X i,X j⟫ * (‖v i‖^2 + ‖v j‖^2)))]
    refine Eq.trans (Finset.sum_congr rfl ?_) h0
    intro e _
    simp only [edgeVelocity,gramEdges,edgeD,d,real_inner_smul_left,real_inner_smul_right]
    ring
  exact (hn _ ht h).ne' he

private theorem rotation_response {f : ℝ → ℝ} {X v : Points n} {b : EdgeSpace n}
    (hr : Response f X v b) (hrot : Rotational X v) :
    ∀ y ∈ gramTangent X, b ⬝ᵥ y = 0 := by
  obtain ⟨A,ha,hv⟩ := hrot
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,hw,rfl⟩ := hy
    let d := fun i => A (w i)
    have h1 (i) : ⟪X i,d i⟫ + ⟪v i,w i⟫ = 0 := by
      rw [hv,add_comm]
      exact ha _ _
    have h2 (e : ChordIndex n) : edgeVelocity X v e = 0 := by
      simp only [edgeVelocity,edgeD,hv]
      exact ha _ _
    have h3 (e : ChordIndex n) : edgeVelocity X d e + edgeVelocity v w e = 0 := by
      simp only [edgeVelocity,edgeD,d,hv]
      linarith only [ha (w e.val.1) (X e.val.2),ha (X e.val.1) (w e.val.2)]
    simpa [h2,h3] using hr w d hw h1
  | zero => simp
  | add _ _ _ _ ih ik => rw [dotProduct_add,ih,ik,add_zero]
  | smul _ _ _ ih => simp [dotProduct_smul,ih]

private theorem differential {U : Set (Vec m)} {Y : Vec m → Points n}
    {f : Vec m → ℝ → ℝ} (hf : edgeAnalyticFamily U Y f)
    {a : Vec m} (ha : stableGrouping U Y a) (p : Vec m) :
    let D := fderiv ℝ (fun x => gramEdges (Y x)) a
    ∃ v, Tangent (Y a) v ∧ D p = edgeVelocity (Y a) v ∧ D p ∈ edgeClasses (Y a) ∧
      ∀ b : EdgeSpace n,
        (∀ e, fderiv ℝ (fun x => deriv (f x) (gramEdges (Y a) e)) a p = b e) →
        Response (f a) (Y a) v b := by
  intro D
  obtain ⟨hy,_,_,_,_,_,hj,_⟩ := hf.2.2.2 a ha.1
  let γ := fun s : ℝ => a+s • p
  let Z := fun s => Y (γ s)
  let F := fun s => f (γ s)
  have hγ : γ 0 = a := by simp [γ]
  have hz : Z 0 = Y a := by rw [show Z 0 = Y (γ 0) from rfl,hγ]
  have hF : F 0 = f a := by rw [show F 0 = f (γ 0) from rfl,hγ]
  have hu : ∀ᶠ s in 𝓝 (0:ℝ), γ s ∈ U :=
    (line a p).continuousAt.eventually (hf.1.eventually_mem (by simpa using ha.1))
  have hc : ∀ᶠ s in 𝓝 (0:ℝ), Configuration (Z s) :=
    hu.mono fun _ h => (hf.2.2.2 _ h).2.1
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), Stationary (F s) (Z s) :=
    hu.mono fun _ h => (hf.2.2.2 _ h).2.2.2.2.1
  let v := fderiv ℝ Y a p
  have hd : ∀ i, HasDerivAt (fun s => Z s i) (v i) 0 :=
    hasDerivAt_pi.mp (along hy.differentiableAt p)
  have hg : DifferentiableAt ℝ (fun x => gramEdges (Y x)) a := by
    have h := differentiableAt_pi.mp hy.differentiableAt
    exact differentiableAt_pi.mpr (fun e => DifferentiableAt.inner ℝ (h e.val.1) (h e.val.2))
  have hD : ∀ e, HasDerivAt (fun s => gramEdges (Z s) e) (D p e) 0 :=
    hasDerivAt_pi.mp (along hg p)
  refine ⟨v,?_,funext (fun e => (hD e).unique (along_edge hz hd e)),?_,?_⟩
  · intro i
    have he : (fun s => ⟪Z s i,Z s i⟫) =ᶠ[𝓝 (0:ℝ)] fun _ => (1:ℝ) :=
      hc.mono fun s h => by simp [h.2]
    have h := (HasDerivAt.inner ℝ (hd i) (hd i)).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
    rw [hz,real_inner_comm (Y a i)] at h
    linarith
  · apply Submodule.subset_span
    intro i j h
    exact (hD i).unique ((hD j).congr_of_eventuallyEq
      (hu.mono fun _ hb => ha.2 i j h _ hb))
  · intro b hb
    rw [← hF]
    refine response hz hd hc F hs b ?_
    intro e
    have hm : gramEdges (Y a) e ∈ InnerValues (Y a) := ⟨_,_,e.property,rfl⟩
    have h := force (F:=f) (hj _ hm).differentiableAt p
      (z:=fun s => gramEdges (Z s) e) (by rw [hz]) (along_edge hz hd e)
    rw [hb] at h
    rw [hF]
    exact h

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


end

end M852

theorem verifiedM852 (hM125 : M125) (hM129 : M129) (hM130 : M130) : M852 := by
  intro n m U Y f hf a ha
  let X := Y a
  let D := fderiv ℝ (fun x => gramEdges (Y x)) a
  let R := D.toLinearMap.range
  obtain ⟨_,hx,_,_,_,hn,_,hspan⟩ := hf.2.2.2 a ha.1
  have sub : R ≤ gramTangent X ⊓ edgeClasses X := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨v,ht,he,hs,_⟩ := M852.differential hf ha p
    exact ⟨Submodule.subset_span ⟨v,ht,he⟩,hs⟩
  -- An admissible force orthogonal to the observed motions cannot move
  -- the critical point except by rotation, so it annihilates all motions.
  have orth (b : EdgeSpace n) (hb : b ∈ edgeClasses X)
      (hr : ∀ r ∈ R, b ⬝ᵥ r = 0) : ∀ y ∈ gramTangent X, b ⬝ᵥ y = 0 := by
    obtain ⟨p,hp⟩ := hspan b hb
    obtain ⟨v,ht,he,_,hres⟩ := M852.differential hf ha p
    have h0 := hr _ (show D p ∈ R from ⟨p,rfl⟩)
    change D p = _ at he
    rw [he] at h0
    exact M852.rotation_response (hres b hp)
      (M852.zero_response hx (hres b hp) ht hn h0)
  have project (b : EdgeSpace n) (hb : b ∈ edgeClasses X) :
      ∃ w ∈ R, ∀ y ∈ gramTangent X, (b-w) ⬝ᵥ y = 0 := by
    obtain ⟨w,hw,ho,_⟩ := M852.project R b
    exact ⟨w,hw,orth _ ((edgeClasses X).sub_mem hb (sub hw).2) ho⟩
  constructor
  · intro b hb
    obtain ⟨w,hw,ho⟩ := project b hb
    exact ⟨w,(sub hw).1,(sub hw).2,ho⟩
  · ext b
    change b ∈ R ↔ b ∈ gramTangent X ∧ b ∈ edgeClasses X
    refine ⟨fun h => sub h,?_⟩
    rintro ⟨hx',hs⟩
    obtain ⟨w,hw,ho⟩ := project b hs
    have eq : b = w := sub_eq_zero.mp (dotProduct_self_eq_zero.mp
      (ho _ ((gramTangent X).sub_mem hx' (sub hw).1)))
    rwa [eq]

end Sphere.Proofs
