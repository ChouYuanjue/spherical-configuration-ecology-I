import SphereTasks.Part1B
import SphereTasks.Part3
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

noncomputable section
open Filter Set
open scoped RealInnerProductSpace Topology

namespace Sphere.Proofs
open Sphere.Tasks

namespace M325Aux

abbrev I := Fin 7
abbrev P := Points 7
variable {X Y : P}

lemma inner_finite (X : P) : (InnerValues X).Finite := by
  refine (Set.finite_range fun a : I × I => ⟪X a.1,X a.2⟫).subset ?_
  rintro x ⟨i,j,_,rfl⟩
  exact ⟨(i,j),rfl⟩

lemma below (X : P) : MaxLe X (maxDot X) :=
  fun i j hij => le_csSup (inner_finite X).bddAbove ⟨i,j,hij,rfl⟩

lemma max_eq {q : ℝ} (h : MaxEq X q) : maxDot X = q := by
  refine le_antisymm (csSup_le ⟨q,h.2⟩ ?_) (le_csSup (inner_finite X).bddAbove h.2)
  rintro t ⟨i,j,hij,rfl⟩
  exact h.1 _ _ hij

lemma values_sub (h : shape X = shape Y) : InnerValues X ⊆ InnerValues Y := by
  obtain ⟨Q,σ,hq⟩ := (shape_eq_iff _ _).mp h
  rintro t ⟨i,j,hij,rfl⟩
  rw [hq,hq,Q.inner_map_map]
  rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h|h
  · exact ⟨_,_,h,rfl⟩
  · exact ⟨_,_,h,real_inner_comm _ _⟩

lemma max_shape (h : shape X = shape Y) : maxDot X = maxDot Y :=
  congrArg sSup (Set.Subset.antisymm (values_sub h) (values_sub h.symm))

lemma sharp (hM320 : M320) (hM323 : M323) (hM324 : M324) (X : P) (hx : design7 X) :
    qRef ≤ maxDot X ∧ (maxDot X = qRef ↔ shape X = shape reference7) := by
  have he := max_eq hM320.2.2.2.1
  have hs (h : maxDot X ≤ qRef) : shape X = shape reference7 := by
    have hm : MaxLe X qRef := fun i j hij => (below X i j hij).trans h
    exact hM323 _ hx hm (hM324 _ hx hm)
  have hh (h : shape X = shape reference7) : maxDot X = qRef := (max_shape h).trans he
  refine ⟨?_,fun h => hs h.le,hh⟩
  exact le_of_not_gt fun h => h.ne (hh (hs h.le))

lemma design_form {n : ℕ} (X : Points n)
    (hd : ∀ a b : Fin 3, (∑ i, X i a * X i b) = if a = b then (n : ℝ)/3 else 0)
    (u v : E) :
    ∑ i, ⟪X i,u⟫ * ⟪X i,v⟫ = (n:ℝ)/3 * ⟪u,v⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have ht (b : Fin 3) :
      ∑ i, X i a * u a * (X i b * v b) =
        (if a = b then (n:ℝ)/3 else 0) * (u a * v b) := by
    rw [← hd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp [ht,ite_mul]

lemma isotropic {Q : O} {σ : Equiv.Perm I} (hx : design7 X) :
    design7 (fun i => Q (X (σ i))) := by
  refine ⟨fun i => (Q.norm_map _).trans (hx.1 _),?_,?_⟩
  · change ∑ i,Q (X (σ i)) = 0
    rw [← map_sum,Equiv.sum_comp,hx.2.1,map_zero]
  intro a b
  let e := EuclideanSpace.single (𝕜 := ℝ) (ι := Fin 3)
  let f (i : I) := ⟪X i,Q.symm (e a 1)⟫ * ⟪X i,Q.symm (e b 1)⟫
  have he (i : I) (j : Fin 3) : ⟪X i,Q.symm (e j 1)⟫ = Q (X i) j := by
    rw [← Q.inner_map_map,Q.apply_symm_apply]
    simp [e,EuclideanSpace.inner_single_right]
  have hd : ∑ i,f (σ i) = (7:ℝ)/3 * ⟪e a 1,e b 1⟫ := by
    rw [Equiv.sum_comp]
    unfold f
    rw [design_form X hx.2.2,Q.symm.inner_map_map]
    norm_num
  simp only [f,he] at hd
  rw [hd]
  by_cases h : a = b
  · subst b
    simp [e]
  · simp [e,EuclideanSpace.inner_single_right,h,Ne.symm h]

lemma match_ref (X : P) (hx : design7 X) :
    ∃ Y : P,design7 Y ∧ shape Y = shape X ∧
      ∀ i,‖Y i - reference7 i‖ ≤ dist (shape X) (shape reference7) := by
  obtain ⟨Q,σ,hq⟩ := (shape_dist_le_iff reference7 X dist_nonneg).mp le_rfl
  refine ⟨fun i => Q (X (σ i)),isotropic hx,(shape_eq_iff _ _).mpr ⟨Q,σ,fun _ => rfl⟩,?_⟩
  intro i
  rw [norm_sub_rev,dist_comm]
  exact hq i

-- The Cayley transform realizes a skew field to first order without
-- differentiating either a choice of optimal matching or an exponential.
abbrev Op := E →ₗ[ℝ] E
def Skew (A : Op) : Prop := ∀ x y,⟪A x,y⟫ + ⟪x,A y⟫ = 0

lemma cayley {A : Op} (h : Skew A) (t : ℝ) :
    ∃ Q : O,∀ x,Q (x - t • A x) = x + t • A x := by
  let F := (LinearMap.id : Op) - t • A
  have ho (x : E) : ⟪x,t • A x⟫ = 0 := by
    have hh := h x x
    rw [real_inner_comm x] at hh
    rw [real_inner_smul_right,show ⟪x,A x⟫ = 0 by linarith,mul_zero]
  have hi : Function.Injective F := by
    intro x y he
    have hxy : x-y-t • A (x-y) = 0 := by
      change F (x-y) = 0
      rw [map_sub,he,sub_self]
    have hz := ho (x-y)
    rw [← sub_eq_zero.mp hxy] at hz
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  have hs : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f := F)).mp hi
  let e := LinearEquiv.ofBijective F ⟨hi,hs⟩
  let B := ((LinearMap.id : Op) + t • A).comp e.symm.toLinearMap
  have hb (x : E) : B (e x) = x + t • A x := by
    change e.symm (e x) + t • A (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  have hn (y : E) : ‖B y‖ = ‖y‖ := by
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [hb]
    change ‖x + t • A x‖ = ‖x - t • A x‖
    have he : ‖x + t • A x‖^2 = ‖x - t • A x‖^2 := by
      rw [norm_add_sq_real,norm_sub_sq_real,ho];ring
    nlinarith [norm_nonneg (x + t • A x),norm_nonneg (x - t • A x)]
  let R : E →ₗᵢ[ℝ] E := ⟨B,hn⟩
  have hr : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := R.toLinearMap)).mp R.injective
  exact ⟨LinearIsometryEquiv.ofSurjective R hr,hb⟩

lemma cayley_error {A : Op} {d : ℝ} (hd : 0 < d) {Q : O}
    (h : ∀ x,Q (x - (d/2) • A x) = x + (d/2) • A x) (x v : E) :
    ‖x + d • v - Q x‖ ≤ d*(‖v - A x‖ + d/2 * ‖A (A x)‖) := by
  have he (y : E) : Q y - y = (d/2) • (A y + Q (A y)) := by
    have eq := h y
    rw [map_sub,map_smul] at eq
    rw [sub_eq_iff_eq_add.mp eq]
    module
  have hb : ‖Q (A x) - A x‖ ≤ d * ‖A (A x)‖ := by
    rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]
    have hl := norm_add_le (A (A x)) (Q (A (A x)))
    rw [Q.norm_map] at hl
    nlinarith
  have he' : x + d • v - Q x = d • (v - A x) - (d/2) • (Q (A x) - A x) := by
    rw [show Q x = (d/2) • (A x + Q (A x)) + x from sub_eq_iff_eq_add.mp (he x)]
    module
  rw [he']
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hd.le,Real.norm_of_nonneg (by positivity)]
  nlinarith

def near (v : P) (d : ℝ) : P := fun i => reference7 i + d • v i

structure Trial (d c : ℝ) (v : P) : Prop where
  pos : 0 < d
  design : design7 (near v d)
  distance : dist (shape (near v d)) (shape reference7) = d
  small : maxDot (near v d) < qRef + c*d

variable {d c : ℝ} {v : P}

lemma Trial.forbids (h : Trial d c v) (A : Op) (ha : Skew A) :
    ¬ ∀ i, ‖v i - A (reference7 i)‖ + d/2 * ‖A (A (reference7 i))‖ < 1 := by
  intro hsmall
  obtain ⟨Q,hQ⟩ := cayley ha (d/2)
  let D (i : I) := ‖near v d i - Q (reference7 i)‖
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image D Finset.univ_nonempty
  have hd : dist (shape (near v d)) (shape reference7) ≤ D i :=
    (shape_dist_le_iff _ _ (norm_nonneg _)).mpr ⟨Q,Equiv.refl _,fun j =>
      hi j (Finset.mem_univ _)⟩
  rw [h.distance] at hd
  have hb : D i < d := (cayley_error h.pos hQ _ _).trans_lt
    (mul_lt_of_lt_one_right h.pos (hsmall i))
  exact hb.not_ge hd

lemma Trial.radial (h : Trial d c v) (hu : UnitPoints reference7) (i : I) :
    2 * ⟪reference7 i,v i⟫ + d*‖v i‖^2 = 0 := by
  have hs := congrArg (fun r : ℝ => r^2) (h.design.1 i)
  change ‖reference7 i + d • v i‖^2 = 1^2 at hs
  rw [norm_add_sq_real,hu i,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right] at hs
  apply (mul_eq_zero.mp (show d * (2 * ⟪reference7 i,v i⟫ + d*‖v i‖^2) = 0 by
    linarith)).resolve_left h.pos.ne'

lemma Trial.centered (h : Trial d c v) (hx : IsDesign2 reference7) : Centered v := by
  have he := h.design.2.1
  unfold Centered near at he
  rw [Finset.sum_add_distrib,← Finset.smul_sum,hx.1,zero_add] at he
  exact (smul_eq_zero.mp he).resolve_left h.pos.ne'

lemma Trial.second (h : Trial d c v) (hx : IsDesign2 reference7) (a b : Fin 3) :
    dSecond reference7 v a b + d * (∑ i,v i a * v i b) = 0 := by
  have he := (h.design.2.2 a b).trans (hx.2 a b).symm
  have hh : d * (dSecond reference7 v a b + d * (∑ i,v i a * v i b)) = 0 := by
    rw [← sub_eq_zero.mpr he]
    unfold dSecond
    rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [near,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  exact (mul_eq_zero.mp hh).resolve_left h.pos.ne'

lemma Trial.edge (h : Trial d c v) (hM320 : M320) (k : Fin 4) :
    activeVariation v k + d*dGram v (activeRef k).1 (activeRef k).2 < c := by
  let i := (activeRef k).1
  let j := (activeRef k).2
  have hij : i < j := by fin_cases k <;> decide
  have he := (hM320.2.2.2.2.2.2.2 i j hij).mpr ⟨k,rfl⟩
  have hb := (below (near v d) i j hij).trans_lt h.small
  simp only [near,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right] at hb
  unfold dGram at he
  change edgeD reference7 v i j + d*dGram v i j < c
  unfold dGram edgeD
  apply (mul_lt_mul_iff_right₀ h.pos).mp
  linarith

-- A normalized sequence losing the linear bound would converge to an
-- infinitesimal design deformation with no positive active edge speed.
lemma limit_trial (hM320 : M320) (hM322 : M322)
    {d c : ℕ → ℝ} {v : ℕ → P} {u : P}
    (hd : Tendsto d atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 u)) (ht : ∀ n,Trial (d n) (c n) (v n)) : False := by
  have hpair : Tendsto (fun n => (d n,v n)) atTop (𝓝 (0,u)) := hd.prodMk_nhds hv
  have lim (f : ℝ × P → ℝ) (h : Continuous f) (he : ∀ n,f (d n,v n) = 0) : f (0,u) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq ((h.tendsto _).comp hpair) tendsto_const_nhds
      (Eventually.of_forall he)
  have hx := hM320.2.1
  have hvel : designVelocity u := by
    refine ⟨fun i => ?_,?_,?_⟩
    · have hh := lim (fun p => 2 * ⟪reference7 i,p.2 i⟫ + p.1*‖p.2 i‖^2)
        (by fun_prop) (fun n => (ht n).radial hM320.1.2 i)
      simpa using hh
    · have h : Continuous (fun x : P => ∑ i,x i) := by fun_prop
      exact tendsto_nhds_unique_of_eventuallyEq ((h.tendsto _).comp hv) tendsto_const_nhds
        (Eventually.of_forall fun n => (ht n).centered hx)
    · funext a b
      have hh := lim (fun p => dSecond reference7 p.2 a b + p.1 * ∑ i,p.2 i a * p.2 i b)
        (by unfold dSecond;fun_prop) (fun n => (ht n).second hx a b)
      simpa using hh
  have hle (k : Fin 4) : activeVariation u k ≤ 0 := by
    let f (p : ℝ × P) := activeVariation p.2 k + p.1*dGram p.2 (activeRef k).1 (activeRef k).2
    have hf : Continuous f := by unfold f activeVariation dGram edgeD;fun_prop
    have hh := le_of_tendsto_of_tendsto' ((hf.tendsto _).comp hpair) hc
      (fun n => ((ht n).edge hM320 k).le)
    simpa [f] using hh
  obtain ⟨hs,hr⟩ := hM322.1 u hvel
  have hz (i : Fin 4) : activeVariation u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hle j)).mp hs i (Finset.mem_univ _)
  obtain ⟨A,ha,hA⟩ := hr hz
  have hsmall : ∀ᶠ n in atTop,∀ i, ‖v n i - A (reference7 i)‖ +
      d n / 2 * ‖A (A (reference7 i))‖ < 1 := by
    apply eventually_all.mpr
    intro i
    let f (p : ℝ × P) := ‖p.2 i - A (reference7 i)‖ + p.1 / 2 * ‖A (A (reference7 i))‖
    have hf : Continuous f := by unfold f;fun_prop
    exact ((hf.tendsto _).comp hpair).eventually_lt_const (by simp [f,hA])
  obtain ⟨n,hn⟩ := hsmall.exists
  exact (ht n).forbids A ha hn

lemma normalized_trial (hx : design7 X) (hc : 0 < c)
    (hge : qRef ≤ maxDot X)
    (hsmall : maxDot X < qRef + c*dist (shape X) (shape reference7)) :
    ∃ v : P,‖v‖ ≤ 1 ∧ Trial (dist (shape X) (shape reference7)) c v := by
  let d := dist (shape X) (shape reference7)
  have hd : 0 < d := pos_of_mul_pos_right
    (by change 0 < c*dist (shape X) (shape reference7); linarith) hc.le
  obtain ⟨Y,hy,he,hb⟩ := match_ref X hx
  let v : P := fun i => d⁻¹ • (Y i - reference7 i)
  have hnorm : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,
      inv_mul_le_iff₀ hd,mul_one]
    exact hb i
  have hv : near v d = Y := by
    funext i
    unfold near v
    rw [smul_inv_smul₀ hd.ne',add_sub_cancel]
  refine ⟨v,hnorm,hd,?_,?_,?_⟩
  · change design7 (near v d)
    rwa [hv]
  · change dist (shape (near v d)) _ = _
    rw [hv,he]
  · change maxDot (near v d) < _
    rw [hv,max_shape he]
    exact hsmall

lemma linear_bound (hM320 : M320) (hM322 : M322)
    (hge : ∀ X, design7 X → qRef ≤ maxDot X) :
    ∃ c r : ℝ,0 < c ∧ 0 < r ∧ ∀ X,design7 X → dist (shape X) (shape reference7) < r →
      qRef + c*dist (shape X) (shape reference7) ≤ maxDot X := by
  by_contra! h
  let c (j : ℕ) := 1 / ((j:ℝ)+1)
  have hc (j : ℕ) : 0 < c j := by unfold c;positivity
  have trials (j : ℕ) : ∃ (d : ℝ) (v : P),d < c j ∧ ‖v‖ ≤ 1 ∧ Trial d (c j) v := by
    obtain ⟨X,hx,hd,he⟩ := h (c j) (c j) (hc j) (hc j)
    obtain ⟨v,hv,ht⟩ := normalized_trial hx (hc j) (hge _ hx) he
    exact ⟨_,v,hd,hv,ht⟩
  choose d v hd hv ht using trials
  have hb (j : ℕ) : v j ∈ Metric.closedBall (0 : P) 1 := by simpa using hv j
  obtain ⟨u,_,φ,hφ,hu⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hc' : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd' := squeeze_zero (fun j => (ht j).pos.le) (fun j => (hd j).le) hc'
  exact limit_trial hM320 hM322 (hd'.comp hφ.tendsto_atTop)
    (hc'.comp hφ.tendsto_atTop) hu (fun j => ht (φ j))

end M325Aux

open M325Aux

theorem verifiedM325 (hM320 : M320) (hM322 : M322) (hM323 : M323) (hM324 : M324)
    (hM146 : M146) (hM310 : M310) : M325 := by
  have h := sharp hM320 hM323 hM324
  exact ⟨⟨hM320.1.2,hM320.2.1⟩,hM320.2.2.2.1,h,linear_bound hM320 hM322 (fun X hx => (h X hx).1)⟩

end Sphere.Proofs
