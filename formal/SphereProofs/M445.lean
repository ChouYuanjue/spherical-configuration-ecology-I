import SphereTasks.Part2
import SphereTasks.Part4
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter Classical
namespace M445Work
noncomputable section
variable {n : ℕ} {X Y : Points n} {a b θ : ℝ}


private lemma ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]



private lemma ordered {n : ℕ} (X : Points n) (f : ℝ → ℝ) :
    2 * Energy (dot f) X = ∑ i, ((∑ j, f ⟪X i,X j⟫)-f ⟪X i,X i⟫) := by
  let g := fun i j : Fin n => if i < j then f ⟪X i,X j⟫ else 0
  have e : Energy (dot f) X = ∑ i, ∑ j, g i j := by
    simp only [Energy,dot,Finset.sum_filter,g]
  have rev : Energy (dot f) X = ∑ i, ∑ j, g j i := by rw [e,Finset.sum_comm]
  rw [two_mul]
  conv_lhs => lhs;rw [e]
  conv_lhs => rhs;rw [rev]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  have eq : f ⟪X i,X i⟫ = ∑ j, if i=j then f ⟪X i,X j⟫ else 0 := by simp
  conv_rhs => rhs;rw [eq]
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [g,h,h.not_gt,h.ne]
  · simp [g]
  · simp [g,h,h.not_gt,h.ne',real_inner_comm (X i) (X j)]

private lemma energy_eq {n : ℕ} {X Y : Points n} (e : shape X=shape Y) (f : ℝ → ℝ) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff X Y).mp e
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [ordered,ordered]
  simp_rw [hσ,Q.inner_map_map]
  have he (i : Fin n) : ∑ j, f ⟪Y (σ i),Y (σ j)⟫ =
      ∑ j, f ⟪Y (σ i),Y j⟫ :=
    Equiv.sum_comp σ (fun j => f ⟪Y (σ i),Y j⟫)
  simp_rw [he]
  exact Equiv.sum_comp σ (fun i => (∑ j, f ⟪Y i,Y j⟫)-f ⟪Y i,Y i⟫)



private def kernel (V : ℝ → ℝ) (t : ℝ) := V (2-2*t)

private lemma chord_eq (V : ℝ → ℝ) (hu : UnitPoints X) :
    Energy (chord V) X = Energy (dot (kernel V)) X := by
  unfold Energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [chord,dot,kernel,norm_sub_sq_real,hu,hu]
  congr 1
  ring


private lemma minimum {V : ℝ → ℝ} (h : Minimum (chord V) X) (e : shape X=shape Y) :
    Minimum (dot (kernel V)) Y := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff Y X).mp e.symm
  constructor
  · constructor
    · intro i j he
      rw [hσ,hσ] at he
      exact σ.injective (h.1.1 (Q.injective he))
    · intro i
      rw [hσ,Q.norm_map,h.1.2]
  · intro Z hz
    rw [←energy_eq e,←chord_eq V h.1.2,←chord_eq V hz.2]
    exact h.2 Z hz

private def lo (i : Fin 4) : Fin 8 := Fin.castAdd 4 i
private def hi (i : Fin 4) : Fin 8 := Fin.natAdd 4 i
private def angle (i : Fin 4) : ℝ := i.val*(π/2)
private def ringPt (a θ : ℝ) (i : Fin 4) := polar a (θ+angle i)
private def cost (f : ℝ → ℝ) (a b θ : ℝ) := ∑ j, f (crossRing 4 a b θ j)
private def within (f : ℝ → ℝ) (a : ℝ) := 2*f (a^2)+f (2*a^2-1)

private lemma low (a b θ : ℝ) (i : Fin 4) :
    doubleSquares a b θ (lo i) = ringPt a 0 i := by
  change (if i.val < 4 then polar a (i.val*(π/2)) else _) = _
  rw [ite_eq_left i.isLt,ringPt,zero_add];rfl
private lemma high (a b θ : ℝ) (i : Fin 4) :
    doubleSquares a b θ (hi i) = ringPt b θ i := by
  simp [doubleSquares,hi,ringPt,angle,add_comm]

private lemma cyclic (i j : Fin 4) (θ : ℝ) :
    cos (θ+angle (i+j)-angle i) = cos (θ+angle j) := by
  have e : (i+j).val=i.val+j.val ∨ (i+j).val+4=i.val+j.val := by
    rw [Fin.val_add];omega
  rcases e with h|h
  · unfold angle
    rw [h,Nat.cast_add]
    congr 1;ring
  · have he : ((i+j).val : ℝ)+4=i.val+j.val := by exact_mod_cast h
    rw [show θ+angle (i+j)-angle i=θ+angle j-2*π by
      unfold angle
      linear_combination (π/2)*he]
    exact Real.cos_sub_two_pi _

private lemma polar_dot (a b α β : ℝ) : ⟪polar a α,polar b β⟫ =
    a*b + √(1-a^2)*√(1-b^2)*cos (β-α) := by
  rw [ip,cos_sub]
  simp [polar,xyz]
  ring

private lemma mixed (a b θ : ℝ) (i j : Fin 4) :
    ⟪ringPt a 0 i,ringPt b θ (i+j)⟫ = crossRing 4 a b θ j := by
  rw [ringPt,ringPt,polar_dot,zero_add,cyclic]
  unfold crossRing angle
  rw [Nat.cast_ofNat,show 2*π*j.val/4=(j.val:ℝ)*(π/2) by ring]

private lemma internal (ha : a^2 < 1) (θ : ℝ) (i j : Fin 4) :
    ⟪ringPt a θ i,ringPt a θ (i+j)⟫ = a^2+(1-a^2)*cos (angle j) := by
  rw [ringPt,ringPt,polar_dot,add_sub_add_left_eq_sub,←sq,←sq,
    Real.sq_sqrt (sub_nonneg.mpr ha.le)]
  have e := cyclic i j 0
  simp only [zero_add] at e
  rw [e]

private lemma row (ha : a^2 < 1) (θ : ℝ) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f ⟪ringPt a θ i,ringPt a θ j⟫ = f 1 + within f a := by
  rw [←Equiv.sum_comp (Equiv.addLeft i) (fun j => f ⟪ringPt a θ i,ringPt a θ j⟫)]
  have h₀ : cos (angle 0)=1 := by simp [angle]
  have h₁ : cos (angle 1)=0 := by simp [angle]
  have h₂ : cos (angle 2) = -1 := by rw [show angle 2=π by norm_num [angle];ring,cos_pi]
  have h₃ : cos (angle 3)=0 := by
    rw [show angle 3=π+π/2 by norm_num [angle];ring,cos_add]
    simp
  change (∑ j, f ⟪ringPt a θ i,ringPt a θ (i+j)⟫) = _
  simp only [internal ha,Fin.sum_univ_four,h₀,h₁,h₂,h₃]
  simp [within]
  ring

private lemma across (a b θ : ℝ) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f ⟪ringPt a 0 i,ringPt b θ j⟫ = cost f a b θ := by
  rw [←Equiv.sum_comp (Equiv.addLeft i) (fun j => f ⟪ringPt a 0 i,ringPt b θ j⟫)]
  change (∑ j, f ⟪ringPt a 0 i,ringPt b θ (i+j)⟫) = _
  simp only [mixed,cost]

private lemma total (ha : a^2 < 1) (hb : b^2 < 1) (θ : ℝ) (f : ℝ → ℝ) :
    Energy (dot f) (doubleSquares a b θ) =
      2*(within f a+within f b)+4*cost f a b θ := by
  let W := doubleSquares a b θ
  have diag (z t : ℝ) (h : z^2 < 1) (i : Fin 4) :
      ⟪ringPt z t i,ringPt z t i⟫ = 1 := by
    simpa [angle] using internal h t i 0
  have h₁ (i : Fin 4) :
      (∑ j, f ⟪W (lo i),W j⟫)-f ⟪W (lo i),W (lo i)⟫=within f a+cost f a b θ := by
    rw [Fin.sum_univ_add (a:=4) (b:=4)]
    simp only [W,←show lo=Fin.castAdd 4 from rfl,←show hi=Fin.natAdd 4 from rfl,
      low,high,diag _ _ ha,row ha,across]
    ring
  have h₂ (i : Fin 4) :
      (∑ j, f ⟪W (hi i),W j⟫)-f ⟪W (hi i),W (hi i)⟫ =
        within f b+∑ j, f ⟪ringPt a 0 j,ringPt b θ i⟫ := by
    rw [Fin.sum_univ_add (a:=4) (b:=4)]
    simp only [W,←show lo=Fin.castAdd 4 from rfl,←show hi=Fin.natAdd 4 from rfl,
      low,high,diag _ _ hb,row hb,real_inner_comm (ringPt a 0 _) (ringPt b θ i)]
    ring
  have he := ordered W f
  rw [Fin.sum_univ_add (a:=4) (b:=4)] at he
  simp only [←show lo=Fin.castAdd 4 from rfl,←show hi=Fin.natAdd 4 from rfl,h₁,h₂,
    Finset.sum_add_distrib] at he
  rw [Finset.sum_comm] at he
  simp only [across,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  norm_num at he
  change Energy _ W = _
  linarith only [he]

private lemma angle_lt (j : Fin 4) (hj : j≠0) : cos (angle j)<1 := by
  have he : angle j ∈ Set.Ioo 0 (2*π) := by
    have hp : (0:ℝ) < j.val := by exact_mod_cast Fin.pos_of_ne_zero hj
    have hu : (j.val:ℝ) < 4 := by exact_mod_cast j.isLt
    unfold angle
    constructor
    · positivity
    · nlinarith [Real.pi_pos]
  have hm := Real.cos_le_one (angle j)
  apply lt_of_le_of_ne hm
  intro h
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp h
  have hlo : (0:ℝ)<k := by
    apply pos_of_mul_pos_left _ (by positivity : 0 ≤ 2*π)
    rw [hk];exact he.1
  have hhi : (k:ℝ)<1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*π)
    rw [hk,one_mul];exact he.2
  have h₁ : 0<k := by exact_mod_cast hlo
  have h₂ : k<1 := by exact_mod_cast hhi
  omega

private lemma far (j : Fin 4) : cos (π/4+2*π*j.val/4)<1 := by
  have hx : 2*(π/4+2*π*j.val/4)=(((j.val:ℤ)+1):ℤ)*π-π/2 := by push_cast;ring
  have he : cos (2*(π/4+2*π*j.val/4))=0 := by
    rw [hx,Real.cos_int_mul_pi_sub,cos_pi_div_two,mul_zero]
  rw [cos_two_mul] at he
  nlinarith

private lemma cross_lt (ha : a^2 < 1) (hb : b^2 < 1) (j : Fin 4) :
    crossRing 4 a b (π/4) j < 1 := by
  have h₁ := Real.sq_sqrt (sub_nonneg.mpr ha.le)
  have h₂ := Real.sq_sqrt (sub_nonneg.mpr hb.le)
  have e : a*b+√(1-a^2)*√(1-b^2) ≤ 1 := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (√(1-a^2)-√(1-b^2)),h₁,h₂]
  have hp := mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr ha)) (Real.sqrt_pos.mpr (sub_pos.mpr hb))
  rw [crossRing,Nat.cast_ofNat]
  exact (add_lt_add_right (mul_lt_of_lt_one_right hp (far j)) _).trans_le e

private lemma unit_ring (ha : a^2<1) (θ : ℝ) (i : Fin 4) : ‖ringPt a θ i‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq]
  simpa [angle] using internal ha θ i 0

private lemma ring_inj (ha : a^2<1) (θ : ℝ) : Function.Injective (ringPt a θ) := by
  intro i j e
  have h := internal ha θ i (j-i)
  rw [add_sub_cancel,←e,real_inner_self_eq_norm_sq,unit_ring ha] at h
  by_contra hn
  have he := angle_lt (j-i) (sub_ne_zero.mpr (Ne.symm hn))
  linarith only [h,mul_pos (sub_pos.mpr ha) (sub_pos.mpr he)]

private lemma index (i : Fin 8) : (∃ j, i=lo j) ∨ ∃ j, i=hi j := by
  by_cases h : i.val < 4
  · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
  · exact Or.inr ⟨⟨i.val-4,by omega⟩,Fin.ext (by simp [hi];omega)⟩

private lemma cfg (ha : a^2 < 1) (hb : b^2 < 1) :
    Configuration (doubleSquares a b (π/4)) := by
  have ne (i j : Fin 4) : ringPt a 0 i ≠ ringPt b (π/4) j := by
    intro e
    have h := mixed a b (π/4) i (j-i)
    rw [add_sub_cancel,←e,real_inner_self_eq_norm_sq,unit_ring ha,one_pow] at h
    exact (cross_lt ha hb (j-i)).ne' h
  constructor
  · intro i j e
    rcases index i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases index j with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
      simp only [low,high] at e
    · exact congrArg lo (ring_inj ha 0 e)
    · exact (ne _ _ e).elim
    · exact (ne _ _ e.symm).elim
    · exact congrArg hi (ring_inj hb _ e)
  · intro i
    rcases index i with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [low];exact unit_ring ha _ _
    · rw [high];exact unit_ring hb _ _

private lemma off {i j : Fin n} (hx : Configuration X) (hne : i≠j) :
    ⟪X i,X j⟫ < 1 := by
  have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1.ne hne)))
  rw [norm_sub_sq_real,hx.2,hx.2] at hn
  linarith



/- Strict increase and a supporting tangent for every admissible spectrum. -/
private lemma up {F G : ℝ → ℝ}
    (hd : ∀ t, t < 1 → HasDerivAt F (G t) t) (hp : ∀ t, t < 1 → 0 < G t) :
    StrictMonoOn F (Set.Iio 1) := by
  intro a ha b hb hab
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F G hab
    (fun t h => (hd t (h.2.trans_lt hb)).continuousAt.continuousWithinAt)
    (fun t h => hd t (h.2.trans hb))
  have hi := hp t (ht.2.trans hb)
  rw [e,lt_div_iff₀ (sub_pos.mpr hab),zero_mul] at hi
  exact sub_pos.mp hi

private lemma laplace (h₁ : M201) (h₂ : M202) {f : ℝ → ℝ} (hf : Spectrum f) :
    StrictMonoOn f (Set.Iio 1) ∧
    ∀ m : ℝ, m < 1 → ∃ g : ℝ, ∀ x, x < 1 → f m + g*(x-m) ≤ f x := by
  obtain ⟨μ,c,hμ,eq⟩ := (h₁ f).mp hf
  have d (k : ℕ) (t : ℝ) (ht : t < 1) :
      HasDerivAt (iteratedDeriv k (Laplace μ)) (iteratedDeriv (k+1) (Laplace μ) t) t := by
    rw [iteratedDeriv_succ]
    exact (h₂ μ hμ k t ht).1.hasDerivAt
  have up₀ : StrictMonoOn (Laplace μ) (Set.Iio 1) := by
    simpa only [iteratedDeriv_zero] using
      up (d 0) (fun t ht => (h₂ μ hμ 1 t ht).2.2)
  have up₁ := up (d 1) (fun t ht => (h₂ μ hμ 2 t ht).2.2)
  have slope (a b : ℝ) (hab : a < b) (hb : b < 1) :
      ∃ t ∈ Set.Ioo a b, iteratedDeriv 1 (Laplace μ) t * (b-a) = f b-f a := by
    have hd (t : ℝ) (ht : t < 1) :
        HasDerivAt (Laplace μ) (iteratedDeriv 1 (Laplace μ) t) t := d 0 _ ht
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (Laplace μ) (iteratedDeriv 1 (Laplace μ)) hab
      (fun t h => (hd t (h.2.trans_lt hb)).continuousAt.continuousWithinAt)
      (fun t h => hd t (h.2.trans hb))
    refine ⟨t,ht,?_⟩
    rw [eq _ hb,eq _ (hab.trans hb),add_sub_add_left_eq_sub,e,
      div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
  constructor
  · intro x hx y hy hxy
    rw [eq x hx,eq y hy]
    exact add_lt_add_right (up₀ hx hy hxy) _
  · intro m hm
    refine ⟨iteratedDeriv 1 (Laplace μ) m,fun x hx => ?_⟩
    rcases lt_trichotomy x m with he|rfl|he
    · obtain ⟨t,ht,ht'⟩ := slope x m he hm
      have h := up₁ (ht.2.trans hm) hm ht.2
      linarith only [ht',mul_le_mul_of_nonpos_right h.le (sub_nonpos.mpr he.le)]
    · simp
    · obtain ⟨t,ht,ht'⟩ := slope m x he hx
      have h := up₁ hm (ht.2.trans hx) ht.1
      linarith only [ht',mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr he.le)]

private lemma adjacent {i : Fin 4} (ha : a^2<1) (θ : ℝ) :
    ⟪ringPt a θ i,ringPt a θ (i+1)⟫ = a^2 := by
  rw [internal ha]
  simp [angle]

private lemma half (ha : a^2<1) (hb : b^2<1) (hp : profileOK (doubleSquares a b θ)) :
    a^2 < 1/2 ∧ b^2 < 1/2 := by
  let W := doubleSquares a b θ
  have hl : meanBelow W 3 0.480 := hp.1 2
  have ea (i : Fin 4) : dGram W (lo i) (lo (i+1)) = a^2 := by
    unfold dGram W
    rw [low,low,adjacent ha]
  have eb (i : Fin 4) : dGram W (hi i) (hi (i+1)) = b^2 := by
    unfold dGram W
    rw [high,high,adjacent hb]
  constructor
  · have he := hl {(lo 0,lo (0+1)),(lo 1,lo (1+1)),(lo 2,lo (2+1))} (by decide) (by decide)
    rw [Finset.sum_insert (by decide),Finset.sum_pair (by decide),ea,ea,ea] at he
    norm_num at he
    linarith only [he]
  · have he := hl {(hi 0,hi (0+1)),(hi 1,hi (1+1)),(hi 2,hi (2+1))} (by decide) (by decide)
    rw [Finset.sum_insert (by decide),Finset.sum_pair (by decide),eb,eb,eb] at he
    norm_num at he
    linarith only [he]

private lemma phase {f : ℝ → ℝ} (h₄ : M444) (ha : |a|<1) (hb : |b|<1)
    (ht : θ ∈ Set.Icc 0 (π/4)) (hf : Spectrum f) (hm : Minimum (dot f) (doubleSquares a b θ)) :
    θ=π/4 := by
  have ha' : a^2<1 := by nlinarith [abs_lt.mp ha |>.1,abs_lt.mp ha |>.2]
  have hb' : b^2<1 := by nlinarith [abs_lt.mp hb |>.1,abs_lt.mp hb |>.2]
  by_contra hn
  have he : ∀ i, crossRing 4 a b θ i < 1 := by
    intro i
    rw [←mixed _ _ _ 0,←low a b θ,←high a b θ]
    exact off hm.1 (by intro e;have he := congrArg Fin.val e;simp [lo,hi] at he)
  have hs : cost f a b (π/4) < cost f a b θ :=
    (h₄ 4 a b θ f (by decide) ha hb ht.1 (lt_of_le_of_ne ht.2 hn) he hf).1
  have h := hm.2 _ (cfg ha' hb')
  rw [total ha' hb',total ha' hb'] at h
  linarith only [h,hs]

/- The squared sine of the half-difference of latitudes is t; the
   half-sum contributes q. These identities avoid choosing angle branches. -/
private lemma sym_data (ha : a^2<1/2) (hb : b^2<1/2) (hn : a ≠ -b) :
    ∃ t q : ℝ, 0 ≤ t ∧ t < 1 ∧ t ≤ (a^2+b^2)/2 ∧ 0 < q ∧
      a*b=q-t ∧ √(1-a^2)*√(1-b^2)=1-t-q := by
  let r := √(1-a^2)
  let s := √(1-b^2)
  have hr : r^2=1-a^2 := Real.sq_sqrt (by linarith)
  have hs : s^2=1-b^2 := Real.sq_sqrt (by linarith)
  have hr' : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hs' : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have h₁ : 0 < a*b+r*s := by
    have e : (r*s)^2-(a*b)^2=1-a^2-b^2 := by rw [mul_pow,hr,hs];ring
    have hm : (a*b)^2 < (r*s)^2 := by linarith
    contrapose! hm
    nlinarith only [hm,mul_pos hr' hs']
  have h₂ : 0 ≤ 1-a*b-r*s := by
    nlinarith only [hr,hs,sq_nonneg (a-b),sq_nonneg (r-s)]
  have h₃ : 0 < 1+a*b-r*s := by
    have he : a+b ≠ 0 := fun e => hn (eq_neg_of_add_eq_zero_left e)
    nlinarith only [hr,hs,sq_pos_of_ne_zero he,sq_nonneg (r-s)]
  let t := (1-a*b-r*s)/2
  let q := (1+a*b-r*s)/2
  have he : (a^2+b^2)/2=t+q*(a*b+r*s) := by
    unfold t q
    linear_combination (s^2/2)*hr + ((1-a^2)/2)*hs
  have hq : 0 < q := half_pos h₃
  refine ⟨t,q,div_nonneg h₂ (by norm_num),?_,?_,hq,?_,?_⟩
  · unfold t
    linarith
  · rw [he]
    exact le_add_of_nonneg_right (mul_pos hq h₁).le
  · unfold q t;ring
  · change r*s=_
    unfold q t;ring

private lemma inside {f : ℝ → ℝ} (h₁ : M201) (h₂ : M202) (hf : Spectrum f)
    (ha : a^2<1) (hb : b^2<1) {t : ℝ} (ht : 0 ≤ t) (he : t ≤ (a^2+b^2)/2) :
    within f (√t)+within f (-√t) ≤ within f a+within f b := by
  obtain ⟨hm,hs⟩ := laplace h₁ h₂ hf
  have j (x y w : ℝ) (hx : x<1) (hy : y<1) (hw : w ≤ (x+y)/2) :
      2*f w ≤ f x+f y := by
    have hu : (x+y)/2 < 1 := by linarith
    obtain ⟨g,hg⟩ := hs _ hu
    have h : f w ≤ f ((x+y)/2) := hm.monotoneOn (hw.trans_lt hu) hu hw
    linarith only [hg x hx,hg y hy,h]
  unfold within
  rw [neg_sq,Real.sq_sqrt ht]
  linarith only [j _ _ _ ha hb he,
    j (2*a^2-1) (2*b^2-1) (2*t-1) (by linarith) (by linarith) (by linarith)]

private lemma crossing {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Iio 1))
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0<q)
    (ha : a^2<1) (hb : b^2<1) (he : a*b=q-t) (hr : √(1-a^2)*√(1-b^2)=1-t-q) :
    cost f (√t) (-√t) (π/4) < cost f a b (π/4) := by
  have hu : t < 1 := by
    have h := mul_nonneg (Real.sqrt_nonneg (1-a^2)) (Real.sqrt_nonneg (1-b^2))
    linarith
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro j _
  have hh : crossRing 4 (√t) (-√t) (π/4) j < crossRing 4 a b (π/4) j := by
    unfold crossRing
    rw [he,hr,mul_neg,←sq,neg_sq,Real.sq_sqrt ht,←sq,
      Real.sq_sqrt (sub_nonneg.mpr hu.le),Nat.cast_ofNat]
    linarith only [mul_pos hq (sub_pos.mpr (far j))]
  exact hf (hh.trans (cross_lt ha hb j)) (cross_lt ha hb j) hh

private lemma reflect (a b : ℝ) :
    shape (doubleSquares a b (π/4))=shape (doubleSquares (-a) (-b) (π/4)) := by
  let axisNormal : E := xyz 0 0 1
  let Q : O := (Submodule.span ℝ ({axisNormal} : Set E))ᗮ.reflection
  have H (x t : ℝ) : Q (polar (-x) t)=polar x t := by
    have he : ‖axisNormal‖=1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [←real_inner_self_eq_norm_sq,ip]
      norm_num [axisNormal,xyz]
    unfold Q
    have h₀ : ⟪axisNormal,polar (-x) t⟫ = -x := by simp [ip,axisNormal,polar,xyz]
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,he,h₀]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [polar,axisNormal,xyz] <;> ring
  refine (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,?_⟩
  intro i
  change _ = Q (doubleSquares _ _ _ i)
  unfold doubleSquares
  split <;> rw [H]

private lemma identify (h : ℝ) :
    antiprism h = doubleSquares (√h) (-√h) (π/4) := by
  funext i
  unfold antiprism doubleSquares
  split_ifs with hi
  · rfl
  · rw [Nat.cast_sub (le_of_not_gt hi),Nat.cast_ofNat]

private lemma balance (h₁ : M201) (h₂ : M202) {f : ℝ → ℝ} (hf : Spectrum f)
    (ha : a^2<1/2) (hb : b^2<1/2)
    (hm : Minimum (dot f) (doubleSquares a b (π/4))) : a = -b := by
  by_contra hn
  obtain ⟨t,q,ht,ht',hle,hq,he,hr⟩ := sym_data ha hb hn
  have ha' : a^2 < 1 := by linarith
  have hb' : b^2 < 1 := by linarith
  have hu : (√t)^2 < 1 := by rwa [Real.sq_sqrt ht]
  have hv : (-√t)^2 < 1 := by rwa [neg_sq]
  have hlow := inside h₁ h₂ hf ha' hb' ht hle
  have hhigh := crossing (laplace h₁ h₂ hf).1 ht hq ha' hb' he hr
  have h := hm.2 _ (cfg hu hv)
  rw [total ha' hb',total hu hv] at h
  linarith only [h,hlow,hhigh]

end
end M445Work
open M445Work

theorem verifiedM445 (hM443 : M443) (hM444 : M444) (hM410 : M410) (hM202 : M202) (hM201 : M201) : M445 := by
  intro X hr hh
  obtain ⟨_,a,b,θ,ha,hb,hθ,hsh⟩ := hM443.2 X hr hh
  obtain ⟨V,hv,hm⟩ := hr
  have hf : Spectrum (kernel V) := ⟨V,hv,0,fun _ _ => (add_zero _).symm⟩
  have hc := minimum hm hsh
  have he := phase hM444 ha hb hθ hf hc
  subst θ
  have hr : Realizable (doubleSquares a b (π/4)) := by
    refine ⟨V,hv,hc.1,?_⟩
    intro Z hz
    rw [chord_eq V hc.1.2,chord_eq V hz.2]
    exact hc.2 Z hz
  have ha' : a^2 < 1 := by nlinarith [(abs_lt.mp ha).1,(abs_lt.mp ha).2]
  have hb' : b^2 < 1 := by nlinarith [(abs_lt.mp hb).1,(abs_lt.mp hb).2]
  obtain ⟨hal,hbl⟩ := half ha' hb' ((hM410 8 (Or.inr rfl) _).1 hr)
  have h := balance hM201 hM202 hf hal hbl hc
  have h' : b = -a := by linarith
  refine ⟨a^2,sq_nonneg _,ha',?_⟩
  rw [identify,Real.sqrt_sq_eq_abs]
  rcases le_total 0 a with h₀|h₀
  · rw [abs_of_nonneg h₀,←h']
    exact hsh
  · rw [abs_of_nonpos h₀]
    have hh' := hsh.trans (reflect a b)
    rw [h'] at hh'
    exact hh'

end Sphere.Proofs
