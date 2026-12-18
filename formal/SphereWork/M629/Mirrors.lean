import SphereWork.M629.GroupReduction
import SphereFinite
import SphereTasks.Part3
import SphereTasks.Part4
import SphereTasks.Part7
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp

/-! Reflection-label counting adapts the M440 proof, PR #808, by qq290637843
with a GPT-6.2 Astra collaborator (CC BY-NC 4.0). -/
noncomputable section
namespace Sphere.Proofs.M629Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private theorem mirrorPartner_inner {u : E} (hu : ‖u‖ = 1) (x : E) :
    ⟪reflection u x, u⟫ = -⟪x,u⟫ := by
  have hn : ⟪u,u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  rw [reflection, inner_sub_left, real_inner_smul_left, hn]
  ring

theorem mirrorPartner_involutive {u : E} (hu : ‖u‖ = 1) :
    Function.Involutive (reflection u) := by
  intro x
  change reflection u x - (2 * ⟪reflection u x,u⟫) • u = x
  rw [mirrorPartner_inner hu, reflection]
  have hh : 2 * -⟪x,u⟫ = -(2 * ⟪x,u⟫) := by ring
  rw [hh, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem mirrorLabelInvolution {n : ℕ} {X : Points n} {u : E}
    (hx : Configuration X) (hm : Mirror X u) :
    ∃ f : Fin n → Fin n, Function.Involutive f ∧
      ∀ i, X (f i) = reflection u (X i) := by
  classical
  have hp : ∀ i, ∃ j, X j = reflection u (X i) := by
    intro i
    have h : reflection u (X i) ∈ reflection u '' Set.range X :=
      ⟨X i, ⟨i,rfl⟩, rfl⟩
    rw [hm.2] at h
    exact h
  choose f hf using hp
  refine ⟨f, ?_, hf⟩
  intro i
  apply hx.1
  calc
    X (f (f i)) = reflection u (X (f i)) := hf (f i)
    _ = reflection u (reflection u (X i)) := by rw [hf i]
    _ = X i := mirrorPartner_involutive hm.1 (X i)

theorem mirrorLabel_height {n : ℕ} {X : Points n} {u : E} {f : Fin n → Fin n}
    (hm : Mirror X u) (hf : ∀ i, X (f i) = reflection u (X i)) (i : Fin n) :
    ⟪X (f i),u⟫ = -⟪X i,u⟫ := by
  rw [hf, mirrorPartner_inner hm.1]

theorem mirror_fixed_ncard_eq_height {n : ℕ} {X : Points n} {u : E}
    (hx : Configuration X) (hm : Mirror X u) :
    (fixed X u).ncard = {i | ⟪X i,u⟫ = 0}.ncard := by
  have e : fixed X u = X '' {i | ⟪X i,u⟫ = 0} := by
    ext x
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩
      refine ⟨i, ?_, rfl⟩
      change ⟪X i,u⟫ = 0
      have z := mirrorPartner_inner hm.1 (X i)
      rw [h] at z
      linarith
    · rintro ⟨i,hi,rfl⟩
      have h : ⟪X i,u⟫ = 0 := hi
      exact ⟨⟨i,rfl⟩, by simp [reflection,h]⟩
  rw [e, Set.ncard_image_of_injective _ hx.1]

theorem mirror_card_split {n : ℕ} {X : Points n} {u : E}
    (hx : Configuration X) (hm : Mirror X u) :
    2 * (Finset.univ.filter (fun i => 0 < ⟪X i,u⟫)).card +
      (fixed X u).ncard = n := by
  classical
  obtain ⟨f,hInv,hf⟩ := mirrorLabelInvolution hx hm
  let P : Finset (Fin n) := Finset.univ.filter fun i => 0 < ⟪X i,u⟫
  let N : Finset (Fin n) := Finset.univ.filter fun i => ⟪X i,u⟫ < 0
  let Z : Finset (Fin n) := Finset.univ.filter fun i => ⟪X i,u⟫ = 0
  have hp (i : Fin n) : i ∈ P ↔ 0 < ⟪X i,u⟫ := by simp [P]
  have hn (i : Fin n) : i ∈ N ↔ ⟪X i,u⟫ < 0 := by simp [N]
  have hz (i : Fin n) : i ∈ Z ↔ ⟪X i,u⟫ = 0 := by simp [Z]
  have hi : P.image f = N := by
    ext i
    rw [Finset.mem_image, hn]
    constructor
    · rintro ⟨j,hj,rfl⟩
      rw [mirrorLabel_height hm hf]
      linarith [(hp j).1 hj]
    · intro h
      refine ⟨f i, (hp _).2 ?_, hInv i⟩
      rw [mirrorLabel_height hm hf]
      linarith
  have hc : N.card = P.card := by
    rw [← hi, Finset.card_image_of_injective _ hInv.injective]
  have hpN : Disjoint P N := Finset.disjoint_left.mpr (by
    intro i a b
    linarith [(hp i).1 a, (hn i).1 b])
  have hpZ : Disjoint (P ∪ N) Z := Finset.disjoint_left.mpr (by
    intro i a b
    have b' := (hz i).1 b
    rcases Finset.mem_union.mp a with p | q
    · linarith [(hp i).1 p]
    · linarith [(hn i).1 q])
  have hall : P ∪ N ∪ Z = Finset.univ := by
    ext i
    simp only [Finset.mem_union,hp,hn,hz,Finset.mem_univ,iff_true]
    rcases lt_trichotomy ⟪X i,u⟫ 0 with l | eq | g
    · exact Or.inl (Or.inr l)
    · exact Or.inr eq
    · exact Or.inl (Or.inl g)
  have cf : (fixed X u).ncard = Z.card := by
    rw [mirror_fixed_ncard_eq_height hx hm, ← Set.ncard_coe_finset Z]
    congr 1
    ext i
    exact (hz i).symm
  rw [cf]
  change 2 * P.card + Z.card = n
  calc
    2 * P.card + Z.card = (P.card + N.card) + Z.card := by omega
    _ = (P ∪ N ∪ Z).card := by rw [Finset.card_union_of_disjoint hpZ, Finset.card_union_of_disjoint hpN]
    _ = n := by rw [hall, Finset.card_univ, Fintype.card_fin]



def mirror_as_iso (u : E) (hu : ‖u‖ = 1) : O := by
  let L : E →ₗ[ℝ] E :=
    { toFun := reflection u
      map_add' := fun x y => by
        simp only [reflection,inner_add_left,mul_add,add_smul]
        module
      map_smul' := fun t x => by
        simp only [reflection,real_inner_smul_left,RingHom.id_apply]
        module }
  have hnorm (x : E) : ‖L x‖ = ‖x‖ := by
    have huu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
    have hs : ‖L x‖^2 = ‖x‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      change ⟪reflection u x,reflection u x⟫ = ⟪x,x⟫
      simp only [reflection,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,huu]
      rw [real_inner_comm x u]
      ring
    nlinarith [norm_nonneg (L x),norm_nonneg x]
  exact (⟨L,hnorm⟩ : E →ₗᵢ[ℝ] E).toLinearIsometryEquiv rfl

@[simp] lemma mirror_as_iso_apply (u : E) (hu : ‖u‖=1) (x : E) :
    mirror_as_iso u hu x = reflection u x := rfl

lemma no_central_inversion (X : Points 7) (hx : Configuration X) (f : O)
    (hf : Preserves X f) (hneg : ∀ x, f x = -x) : False := by
  classical
  obtain ⟨σ,hσ⟩ := labels_of_preserves hx f hf
  have hp (i : Fin 7) : X (σ i) = -X i := (hσ i).symm.trans (hneg _)
  have hinv (i : Fin 7) : σ (σ i) = i := by
    apply hx.1
    rw [hp,hp,neg_neg]
  have hne (i : Fin 7) : σ i ≠ i := by
    intro he
    have h := hp i
    rw [he] at h
    have hz : X i = 0 := by
      have h' : (2:ℝ) • X i = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
      exact (smul_eq_zero.mp h').resolve_left (by norm_num)
    simpa [hz] using hx.2 i
  let P : Finset (Fin 7) := Finset.univ.filter (fun i => i < σ i)
  let N : Finset (Fin 7) := Finset.univ.filter (fun i => σ i < i)
  have hP (i : Fin 7) : i ∈ P ↔ i < σ i := by simp [P]
  have hN (i : Fin 7) : i ∈ N ↔ σ i < i := by simp [N]
  have him : P.image σ = N := by
    ext i
    rw [Finset.mem_image,hN]
    constructor
    · rintro ⟨j,hj,rfl⟩
      rw [hinv]
      exact (hP j).mp hj
    · intro hi
      refine ⟨σ i,(hP _).mpr ?_,hinv i⟩
      rwa [hinv]
  have he : P.card=N.card := by rw [←him,Finset.card_image_of_injective _ σ.injective]
  have hdis : Disjoint P N := Finset.disjoint_left.mpr fun i p n =>
    lt_asymm ((hP i).mp p) ((hN i).mp n)
  have hun : P∪N = Finset.univ := by
    ext i
    simpa only [Finset.mem_union,hP,hN,Finset.mem_univ,iff_true] using (lt_or_gt_of_ne (hne i).symm)
  have hcard := Finset.card_union_of_disjoint hdis
  rw [hun,Finset.card_univ,Fintype.card_fin] at hcard
  omega

lemma explicit_spectrum : Spectrum explicitSeven := by
  let w : Fin 2 → ℝ := ![2, (1/(10:ℝ)^8)*Real.exp (-(10:ℝ)^8*(111/500))]
  let lam : Fin 2 → ℝ := ![1/2, (10:ℝ)^8]
  let V (d : ℝ) := ∑ j, w j * Real.exp (lam j*(1-d/2))
  have hw (j : Fin 2) : 0 < w j ∧ 0 < lam j := by
    fin_cases j <;> constructor <;> dsimp [w,lam] <;> positivity
  refine ⟨V, admissible_mixture (by decide) w lam hw, 0, fun t _ => ?_⟩
  have ht : 1-(2-2*t)/2 = t := by ring
  simp only [V,ht,Fin.sum_univ_two,w,lam,Matrix.cons_val_zero,Matrix.cons_val_one,add_zero]
  unfold explicitSeven
  have he : (10:ℝ)^8*(t-111/500) = -(10:ℝ)^8*(111/500)+(10:ℝ)^8*t := by ring
  rw [he,Real.exp_add,show (1/2:ℝ)*t = t/2 by ring]
  ring

lemma explicit_shift (h401 : M401) : ShiftSeries explicitSeven := by
  obtain ⟨c,hc,hs⟩ := h401 explicitSeven explicit_spectrum
  exact ⟨c,hc 1 (by decide),hc 2 (by decide),hc 3 (by decide),
    fun j hj => (hc j (by omega)).le,fun t h1 h2 => (hs t ⟨h1,h2⟩).1⟩

lemma reference_above_budget (h628 : M628) (h320 : M320) :
    sevenBudget < Energy (dot explicitSeven) reference7 := by
  by_contra! hh
  have hm := (h628.2 reference7 h320.1.2 hh).2
  obtain ⟨hmax, i,j,hij,he⟩ := h320.2.2.2.1
  have hi := hm i j hij
  have hlo := h320.2.2.2.2.1
  unfold sevenCut at hi
  linarith only [hi,he,hlo]

lemma mirror_fixed_le_four {X : Points 7} {u : E} (hx : Configuration X)
    (hm : Mirror X u) (hmax : MaxLt X sevenCut) : (fixed X u).ncard ≤ 4 := by
  classical
  let Z : Finset (Fin 7) := Finset.univ.filter (fun i => ⟪X i,u⟫ = 0)
  have hz (i : Fin 7) : i ∈ Z ↔ ⟪X i,u⟫ = 0 := by simp [Z]
  have he : (fixed X u).ncard = Z.card := by
    rw [mirror_fixed_ncard_eq_height hx hm, ← Set.ncard_coe_finset Z]
    congr 1
    ext i
    exact (hz i).symm
  by_contra! hh
  have h5 : 5 ≤ Z.card := by omega
  let I : Fin 5 → Fin 7 := fun i => ((Finset.equivFinOfCardEq (s := Z) rfl).symm (Fin.castLE h5 i)).val
  have hI (i : Fin 5) : I i ∈ Z := by exact Subtype.property _
  have hInj : Function.Injective I := by
    intro a b Hab
    apply Fin.castLE_injective h5
    exact (Finset.equivFinOfCardEq (s := Z) rfl).symm.injective (Subtype.ext Hab)
  let P : Points 5 := X ∘ I
  have hP : UnitPoints P := fun i => hx.2 (I i)
  have ho : ∀ i, ⟪P i,u⟫ = 0 := fun i => (hz (I i)).1 (hI i)
  have hcap : MaxLt P sevenCut :=
    fun i j hij => maxLt_ne hmax (I i) (I j) (fun h => hij.ne (hInj h))
  exact plane_five P u hm.1 hP ho hcap

lemma mirror_fixed_one_or_three {X : Points 7} {u : E} (hx : Configuration X)
    (hm : Mirror X u) (hmax : MaxLt X sevenCut) :
    (fixed X u).ncard = 1 ∨ (fixed X u).ncard = 3 := by
  have hcount := mirror_card_split hx hm
  have hle := mirror_fixed_le_four hx hm hmax
  omega

lemma fixed_pair_invariant {X Y : Points 7} {u : E} {σ : Equiv.Perm (Fin 7)}
    (hx : Configuration X) (hy : Configuration Y) (hu : ‖u‖=1)
    (hpX : Paired X u σ) (hpY : Paired Y u σ) :
    (fixed X u).ncard = (fixed Y u).ncard := by
  have hmx : Mirror X u := ⟨hu,preserves_of_labels X _ σ hpX⟩
  have hmy : Mirror Y u := ⟨hu,preserves_of_labels Y _ σ hpY⟩
  rw [mirror_fixed_ncard_eq_height hx hmx,mirror_fixed_ncard_eq_height hy hmy]
  have hZ (W : Points 7) (hW : Configuration W) (hpr : Paired W u σ) (i : Fin 7) :
      ⟪W i,u⟫ = 0 ↔ σ i = i := by
    constructor
    · intro hz
      apply hW.1
      rw [← hpr i]
      simp [reflection,hz]
    · intro hfix
      have hr : reflection u (W i) = W i := by rw [hpr i,hfix]
      have hh := mirrorPartner_inner hu (W i)
      rw [hr] at hh
      linarith
  congr 1
  ext i
  exact (hZ X hx hpX i).trans (hZ Y hy hpY i).symm

private lemma paired_compact (u : E) (σ : Equiv.Perm (Fin 7)) :
    IsCompact {X : Points 7 | UnitPoints X ∧ Paired X u σ} := by
  let S := {X : Points 7 | UnitPoints X ∧ Paired X u σ}
  have hf (i : Fin 7) : Continuous (fun X : Points 7 => reflection u (X i)) := by
    unfold reflection
    fun_prop
  have hclosed1 : IsClosed {X : Points 7 | UnitPoints X} := by
    change IsClosed {X : Points 7 | ∀ i, ‖X i‖=1}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq ((continuous_apply i).norm) continuous_const
  have hclosed2 : IsClosed {X : Points 7 | Paired X u σ} := by
    change IsClosed {X : Points 7 | ∀ i, reflection u (X i) = X (σ i)}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (hf i) (continuous_apply (σ i))
  have hc : IsClosed S := hclosed1.inter hclosed2
  refine (isCompact_closedBall (0:Points 7) 1).of_isClosed_subset hc ?_
  intro X hX
  exact Metric.mem_closedBall.mpr ((dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1)).mpr
    (fun i => by simpa [dist_zero_right] using (hX.1 i).le))

open scoped Topology in
lemma paired_reference_competitor (h628 : M628) (h716 : M716) (h320 : M320)
    (h401 : M401) {X : Points 7} {u : E} (hx : Configuration X) (hm : Mirror X u)
    (h1 : (fixed X u).ncard = 1) (hb : Energy (dot explicitSeven) X ≤ sevenBudget) :
    ∃ Y : Points 7, Configuration Y ∧ MaxLt Y sevenCut ∧
      Mirror Y u ∧ (∃ v, Perpendicular Y u v) ∧ Energy (dot explicitSeven) Y ≤ Energy (dot explicitSeven) X := by
  have hIso : (fun x : E => mirror_as_iso u hm.1 x) = reflection u :=
    funext (mirror_as_iso_apply u hm.1)
  have hpres : Preserves X (mirror_as_iso u hm.1) := by
    change Preserves X (fun x : E => mirror_as_iso u hm.1 x)
    rw [hIso]
    exact hm.2
  obtain ⟨σ,hσ⟩ := labels_of_preserves hx (mirror_as_iso u hm.1) hpres
  have hpaX : Paired X u σ := fun i => by
    simpa only [mirror_as_iso_apply] using hσ i
  let S := {Z : Points 7 | UnitPoints Z ∧ Paired Z u σ}
  let E0 : Points 7 → ℝ := Energy (dot explicitSeven)
  have hct : Continuous E0 := by
    unfold E0 Energy dot explicitSeven
    fun_prop
  have hXS : X ∈ S := ⟨hx.2,hpaX⟩
  obtain ⟨Y,hY,hmin⟩ := (paired_compact u σ).exists_isMinOn ⟨X,hXS⟩ hct.continuousOn
  have hY' : Y ∈ S := hY
  have hYX : E0 Y ≤ E0 X := hmin hXS
  have hYb := hYX.trans hb
  obtain ⟨hy,hyMax⟩ := h628.2 Y hY'.1 hYb
  have hYm : Mirror Y u := ⟨hm.1,preserves_of_labels Y _ σ hY'.2⟩
  have hY1 : (fixed Y u).ncard = 1 := (fixed_pair_invariant hx hy hm.1 hpaX hY'.2).symm.trans h1
  have hstationary : PairedStationary explicitSeven Y u σ := by
    intro γ hγ0 hdiff hev
    have hd : DifferentiableAt ℝ (fun t => Energy (dot explicitSeven) (γ t)) 0 := by
      have di (i : Fin 7) : DifferentiableAt ℝ (fun t => γ t i) 0 :=
        differentiableAt_pi.mp hdiff i
      unfold Energy dot explicitSeven
      apply DifferentiableAt.fun_sum
      intro i _
      apply DifferentiableAt.fun_sum
      intro j _
      have dij := DifferentiableAt.inner ℝ (di i) (di j)
      have dl := (dij.div_const 2).exp
      have dr := ((dij.sub_const (111/500)).const_mul ((10:ℝ)^8)).exp
      exact (dl.const_mul (2:ℝ)).add (dr.const_mul (1/(10:ℝ)^8))
    have hloc : IsLocalMin (fun t => Energy (dot explicitSeven) (γ t)) 0 := by
      filter_upwards [hev] with t ht
      rw [hγ0]
      exact hmin (show γ t ∈ S from ⟨ht.1.2,ht.2⟩)
    have hh := hd.hasDerivAt
    simpa only [hloc.hasDerivAt_eq_zero hh] using hh
  exact ⟨Y,hy,hyMax,hYm,h716 explicitSeven Y u σ (explicit_shift h401) hy hYm hY1 hY'.2
    hstationary (hYb.trans (reference_above_budget h628 h320).le),hYX⟩

end Sphere.Proofs.M629Work
