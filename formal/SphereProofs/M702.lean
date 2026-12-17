import SphereTasks.Part4
import SphereTasks.Part7
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M702Work
open Real Classical
noncomputable section

/- An elementary strictness argument for a completely monotone potential:
   all forward differences of its signed derivatives are nonnegative. If a
   signed derivative vanishes on a tail, the differences one step before
   that tail force vanishing further to the left, without a representation
   theorem or a strictness assumption on the potential. -/
private def signD (V : ℝ → ℝ) (k : ℕ) (x : ℝ) :=
  (-1:ℝ)^k * iteratedDeriv k V x
private def delta (h : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0,g => g
  | n+1,g => fun x => delta h n g x-delta h n g (x+h)

variable {V : ℝ → ℝ} {x y h : ℝ}

private lemma dsign (hv : Admissible V) (k : ℕ) (hx : 0 < x) :
    HasDerivAt (signD V k) (-signD V (k+1) x) x := by
  have e := (hv.2 k x hx).1.hasDerivAt.const_mul ((-1:ℝ)^k)
  exact e.congr_deriv (by unfold signD;rw [pow_succ,iteratedDeriv_succ];ring)

private lemma ddelta (hv : Admissible V) (hh : 0 < h) (n k : ℕ) (hx : 0 < x) :
    HasDerivAt (delta h n (signD V k)) (-delta h n (signD V (k+1)) x) x := by
  induction n generalizing x with
  | zero => exact dsign hv k hx
  | succ n ih =>
    have d := (ih (add_pos hx hh)).comp x ((hasDerivAt_id' x).add_const h)
    exact ((ih hx).sub d).congr_deriv (by rw [delta];ring)

private lemma anti {f g : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (-g x) x)
    (hg : ∀ x, 0 < x → 0 ≤ g x) : AntitoneOn f (Set.Ioi 0) := by
  intro a ha b hb h
  rcases h.eq_or_lt with e|e
  · rw [e]
  have ht (t : ℝ) (h : t ∈ Set.Icc a b) := hd t (lt_of_lt_of_le ha h.1)
  obtain ⟨t,hs,he⟩ := exists_hasDerivAt_eq_slope f (fun t => -g t) e
    (fun t h => (ht t h).continuousAt.continuousWithinAt)
    (fun t h => ht t (Set.Ioo_subset_Icc_self h))
  have h₀ := neg_nonpos.mpr (hg t (lt_trans ha hs.1))
  rw [he,div_le_iff₀ (sub_pos.mpr e),zero_mul] at h₀
  exact sub_nonpos.mp h₀

private lemma delta_pos (hv : Admissible V) (hh : 0 < h) (n k : ℕ) (hx : 0 < x) :
    0 ≤ delta h n (signD V k) x := by
  induction n generalizing k x with
  | zero => exact (hv.2 k x hx).2
  | succ n ih =>
    have ha := anti (fun t ht => ddelta hv hh n k ht) (fun t ht => ih (k+1) ht)
    rw [delta]
    exact sub_nonneg.mpr (ha hx (add_pos hx hh) (le_add_of_nonneg_right hh.le))

private lemma step_pos (hv : Admissible V) (hh : 0 < h) (hx : h < x)
    (hp : 0 < signD V 1 x) : 0 < signD V 1 (x+h) := by
  let W := signD V 1
  have ha := anti (fun t ht => dsign hv 1 ht) (fun t ht => (hv.2 2 t ht).2)
  have hx' := hh.trans hx
  by_contra! hn
  have flat (n : ℕ) (t : ℝ) (ht : x+h ≤ t) : delta h n W t = 0 := by
    induction n generalizing t with
    | zero =>
      have ht' := (add_pos hx' hh).trans_le ht
      exact le_antisymm ((ha (add_pos hx' hh) ht' ht).trans hn) (hv.2 1 t ht').2
    | succ n ih =>
      rw [delta];dsimp only;rw [ih _ ht,ih _ (by linarith),sub_self]
  have at_x (n : ℕ) : delta h n W x = W x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [delta];dsimp only;rw [ih,flat _ _ le_rfl,sub_zero]
  have before (n : ℕ) : delta h n W (x-h) = W (x-h)-n*W x := by
    induction n with
    | zero => simp [delta]
    | succ n ih => rw [delta];dsimp only;rw [ih,sub_add_cancel,at_x,Nat.cast_succ];ring
  obtain ⟨n,hn⟩ := exists_nat_gt (W (x-h) / W x)
  rw [div_lt_iff₀ hp] at hn
  exact (not_le.mpr hn) (sub_nonneg.mp ((before n) ▸ delta_pos hv hh n 1 (sub_pos.mpr hx)))

private lemma neg (hv : Admissible V) (hx : 0 < x) : deriv V x < 0 := by
  have ex : ∃ t : ℝ, 0 < t ∧ 0 < signD V 1 t := by
    by_contra! no
    have flat (a b : ℝ) (ha : 0 < a) (hab : a < b) : V a = V b := by
      have hd (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt V 0 t := by
        have ht' := ha.trans_le ht.1
        have h₀ : signD V 1 t = 0 := le_antisymm (no t ht') (hv.2 1 t ht').2
        simp [signD,iteratedDeriv_one] at h₀
        have h := (hv.2 0 t ht').1.hasDerivAt
        rw [iteratedDeriv_zero,h₀] at h
        exact h
      obtain ⟨t,_,e⟩ := exists_hasDerivAt_eq_slope V (fun _ => 0) hab
        (fun t h => (hd t h).continuousAt.continuousWithinAt)
        (fun t h => hd t (Set.Ioo_subset_Icc_self h))
      exact (sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right
        (sub_pos.mpr hab).ne')).symm
    obtain ⟨a,b,ha,hb,hab⟩ := hv.1
    apply hab
    rcases lt_trichotomy a b with h|rfl|h
    · exact flat _ _ ha h
    · rfl
    · exact (flat _ _ hb h).symm
  obtain ⟨t,ht,hp⟩ := ex
  have all (n : ℕ) : 0 < signD V 1 (t+n*(t/2)) := by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact step_pos hv (by linarith) (by linarith [show 0 ≤ (n:ℝ)*(t/2) by positivity]) ih
  obtain ⟨n,hn⟩ := exists_nat_gt (x/(t/2))
  rw [div_lt_iff₀ (by positivity : 0 < t/2)] at hn
  have ha := anti (fun t ht => dsign hv 1 ht) (fun t ht => (hv.2 2 t ht).2)
  have e := (all n).trans_le (ha hx (show 0 < t+n*(t/2) by positivity) (by linarith))
  simpa [signD,iteratedDeriv_one] using e

private def oddPart (V : ℝ → ℝ) (t : ℝ) := V (2-2*t)-V (2+2*t)
private def oddSlope (V : ℝ → ℝ) (t : ℝ) :=
  2*(signD V 1 (2-2*t)+signD V 1 (2+2*t))

private lemma dOdd (hv : Admissible V) (hx : 0 < x) (hu : x < 1) :
    HasDerivAt (oddPart V) (oddSlope V x) x := by
  have hd : HasDerivAt (fun t : ℝ => 2*t) 2 x :=
    ((hasDerivAt_id' x).const_mul (2:ℝ)).congr_deriv (mul_one _)
  have h₁ := (dsign hv 0 (show 0 < 2-2*x by linarith)).comp x (hd.const_sub (2:ℝ))
  have h₂ := (dsign hv 0 (show 0 < 2+2*x by linarith)).comp x (hd.const_add (2:ℝ))
  have he : signD V 0 = V := by funext t;simp [signD]
  rw [he] at h₁ h₂
  have h' := h₁.sub h₂
  refine h'.congr_deriv ?_
  norm_num [oddSlope]
  ring

private lemma dSlope (hv : Admissible V) (hx : 0 < x) (hu : x < 1) :
    HasDerivAt (oddSlope V) (4*(signD V 2 (2-2*x)-signD V 2 (2+2*x))) x := by
  have hd := (hasDerivAt_id' x).const_mul 2
  have h₁ := (dsign hv 1 (show 0 < 2-2*x by linarith)).comp x (hd.const_sub 2)
  have h₂ := (dsign hv 1 (show 0 < 2+2*x by linarith)).comp x (hd.const_add 2)
  exact ((h₁.add h₂).const_mul 2).congr_deriv (by norm_num;ring)

private lemma slopePos (hv : Admissible V) (hx : 0 < x) (hu : x < 1) :
    0 < oddSlope V x := by
  simp [oddSlope,signD,iteratedDeriv_one]
  linarith only [neg hv (show 0 < 2-2*x by linarith),neg hv (show 0 < 2+2*x by linarith)]

private lemma slopeMono (hv : Admissible V) (hx : 0 < x) (hu : y < 1) (h : x < y) :
    oddSlope V x ≤ oddSlope V y := by
  let D := fun t => 4*(signD V 2 (2-2*t)-signD V 2 (2+2*t))
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt (oddSlope V) (D t) t :=
    dSlope hv (hx.trans_le ht.1) (ht.2.trans_lt hu)
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (oddSlope V) D h
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  have ha := anti (fun t ht => dsign hv 2 ht) (fun t ht => (hv.2 3 t ht).2)
  have ht' := ha (show 0 < 2-2*t by linarith [ht.2])
    (show 0 < 2+2*t by linarith [ht.1]) (show 2-2*t ≤ 2+2*t by linarith [ht.1])
  have hn : 0 ≤ D t := mul_nonneg (by norm_num) (sub_nonneg.mpr ht')
  rw [e,le_div_iff₀ (sub_pos.mpr h),zero_mul] at hn
  exact sub_nonneg.mp hn

private lemma flip_better (hv : Admissible V) {a b c d : ℝ}
    (hb : 0 < b) (hba : b < a) (ha : a < 1) (hd : 0 < d) (hdc : d < c) (hc : c < 1) :
    0 < oddPart V (a*c)-oddPart V (a*d)-oddPart V (b*c)+oddPart V (b*d) := by
  let H := fun t => oddPart V (t*c)-oddPart V (t*d)
  let G := fun t => oddSlope V (t*c)*c-oddSlope V (t*d)*d
  have hh (t : ℝ) (ht : t ∈ Set.Icc b a) : HasDerivAt H (G t) t ∧ 0 < G t := by
    have hp := hb.trans_le ht.1
    have ht₁ := mul_pos hp hd
    have ht₂ := mul_lt_mul_of_pos_left hdc hp
    have ht₃ := (mul_lt_of_lt_one_right hp hc).trans (ht.2.trans_lt ha)
    constructor
    · have h₁ := (dOdd hv (ht₁.trans ht₂) ht₃).comp t ((hasDerivAt_id' t).mul_const c)
      have h₂ := (dOdd hv ht₁ (ht₂.trans ht₃)).comp t ((hasDerivAt_id' t).mul_const d)
      exact (h₁.sub h₂).congr_deriv (by simp [G])
    · exact sub_pos.mpr ((mul_lt_mul_of_pos_left hdc
        (slopePos hv ht₁ (ht₂.trans ht₃))).trans_le
        (mul_le_mul_of_nonneg_right (slopeMono hv ht₁ ht₃ ht₂) (hd.trans hdc).le))
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope H G hba
    (fun t ht => (hh t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hh t (Set.Ioo_subset_Icc_self ht)).1)
  have hp := (hh t (Set.Ioo_subset_Icc_self ht)).2
  rw [e,lt_div_iff₀ (sub_pos.mpr hba),zero_mul] at hp
  unfold H at hp
  linarith

variable {X Y : Points 8}

private lemma lift (Q : O) (hy : ∀ i, Q (X i)=Y i) (g : E → E)
    (hg : g ∈ FullGroup X) :
    ∃ G ∈ FullGroup Y, ∀ w : E, G (Q w) = Q (g w) := by
  obtain ⟨⟨U,rfl⟩,h⟩ := hg
  let T := (Q.symm.trans U).trans Q
  have eq (w : E) : T (Q w) = Q (U w) := by simp [T]
  have e : Set.range Y = Q '' Set.range X := by
    rw [←Set.range_comp]
    exact congrArg Set.range (funext fun i => (hy i).symm)
  refine ⟨T,⟨⟨T,rfl⟩,?_⟩,eq⟩
  unfold Preserves
  rw [e,Set.image_image]
  simp_rw [eq]
  rw [←Set.image_image]
  exact congrArg (Set.image Q) h

private lemma orbit_eq (Q : O) (hy : ∀ i, Q (X i)=Y i) (w : E) :
    Q '' orbit (FullGroup X) w = orbit (FullGroup Y) (Q w) := by
  ext z
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    obtain ⟨G,hG,e⟩ := lift Q hy g hg
    exact ⟨G,hG,e w⟩
  · rintro ⟨g,hg,rfl⟩
    have hh : ∀ i, Q.symm (Y i)=X i := by intro i;rw [←hy,Q.symm_apply_apply]
    obtain ⟨G,hG,e⟩ := lift Q.symm hh g hg
    refine ⟨G w,⟨G,hG,rfl⟩,?_⟩
    have hw := e (Q w)
    rw [Q.symm_apply_apply] at hw
    rw [hw,Q.apply_symm_apply]

private def mask (a b : Bool) (w : E) := xyz (if a then -w 0 else w 0)
  (if b then -w 1 else w 1) (w 2)

private lemma member (a b : Bool) : mask a b ∈ C2v := by
  cases a <;> cases b
  · exact ⟨0,1,Or.inl rfl,by funext x;simp [mask,turn]⟩
  · exact ⟨0,-1,Or.inr rfl,by funext x;simp [mask,turn]⟩
  · exact ⟨1,-1,Or.inr rfl,by funext x;simp [mask,turn]⟩
  · exact ⟨1,1,Or.inl rfl,by funext x;simp [mask,turn]⟩

private lemma signs {g : E → E} (h : g ∈ C2v) : ∃ a b, g=mask a b := by
  obtain ⟨i,s,hs,rfl⟩ := h
  fin_cases i <;> rcases hs with rfl|rfl
  · exact ⟨false,false,by funext x;simp [mask,turn]⟩
  · exact ⟨false,true,by funext x;simp [mask,turn]⟩
  · exact ⟨true,true,by funext x;simp [mask,turn]⟩
  · exact ⟨true,false,by funext x;simp [mask,turn]⟩

private def Single (w : E) := (w 0 = 0 ∨ w 1 = 0) ∧ ¬(w 0 = 0 ∧ w 1 = 0)

private lemma single {w : E} (h : (orbit C2v w).ncard = 2) : Single w := by
  constructor
  · by_contra! hh
    let T := ({mask false false w,mask false true w,mask true false w} : Set E)
    have hs : T ⊆ orbit C2v w := by
      rintro _ (rfl|rfl|hm)
      · exact ⟨_,member false false,rfl⟩
      · exact ⟨_,member false true,rfl⟩
      · rw [Set.mem_singleton_iff] at hm
        subst hm
        exact ⟨_,member true false,rfl⟩
    have e₁ : mask false false w ≠ mask false true w := by
      intro e
      have t := congrArg (fun z : E => z 1) e
      simp [mask,xyz] at t
      exact hh.2 (by linarith)
    have e₂ : mask false false w ≠ mask true false w := by
      intro e
      have t := congrArg (fun z : E => z 0) e
      simp [mask,xyz] at t
      exact hh.1 (by linarith)
    have e₃ : mask false true w ≠ mask true false w := by
      intro e
      have t := congrArg (fun z : E => z 0) e
      simp [mask,xyz] at t
      exact hh.1 (by linarith)
    have hc : T.ncard = 3 := by
      unfold T
      rw [Set.ncard_insert_of_notMem (by simp [e₁,e₂]) (by simp),Set.ncard_pair e₃]
    have hm := Set.ncard_le_ncard hs (Set.finite_of_ncard_ne_zero (by omega))
    omega
  · rintro ⟨h₁,h₂⟩
    have he : orbit C2v w = {mask false false w} := by
      ext x
      constructor
      · rintro ⟨g,hg,rfl⟩
        obtain ⟨a,b,rfl⟩ := signs hg
        simp [mask,h₁,h₂]
      · intro hx
        exact ⟨_,member false false,(Set.mem_singleton_iff.mp hx).symm⟩
    rw [he,Set.ncard_singleton] at h
    contradiction

private lemma single_all (Q : O) (hy : ∀ i, Q (X i)=Y i) (hg : FullGroup Y = C2v)
    (hs : OrbitSizes X (FullGroup X) [2,2,2,2]) (i : Fin 8) : Single (Y i) := by
  obtain ⟨w,hw,h⟩ := hs
  obtain ⟨j,hj,_⟩ := h (X i) (Set.mem_range_self i)
  have he := orbit_eq Q hy (w j)
  rw [hg] at he
  have hc := (hw j).2
  have hd : (orbit C2v (Q (w j))).ncard = 2 := by
    rw [←he,Set.ncard_image_of_injective _ Q.injective,hc]
    fin_cases j <;> rfl
  have hh : Y i ∈ orbit C2v (Q (w j)) := by rw [←he,←hy];exact Set.mem_image_of_mem _ hj
  obtain ⟨g,hg',e⟩ := hh
  obtain ⟨a,b,rfl⟩ := signs hg'
  rw [←e]
  have ss := single hd
  cases a <;> cases b <;> simpa [Single,mask,xyz] using ss

private def pm (t : Bool) (x : ℝ) := if t then -x else x
private def pt (p : Bool) (z : ℝ) (s : Bool) :=
  if p then xyz 0 (pm s (rimRadius z)) z else xyz (pm s (rimRadius z)) 0 z
private def Pair (Y : Points 8) (p : Bool) (z : ℝ) :=
  ∀ s, pt p z s ∈ Set.range Y

private lemma ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

private lemma zz (p : Bool) (z : ℝ) (s : Bool) : pt p z s 2 = z := by cases p <;> rfl

private lemma reflected (p : Bool) (z : ℝ) (s : Bool) : mask true true (pt p z s) = pt p z (!s) := by
  cases p <;> cases s <;> simp [pt,pm,mask,xyz]

private lemma radius_sq (z : ℝ) (h : z^2 < 1) : rimRadius z^2=1-z^2 :=
  Real.sq_sqrt (sub_nonneg.mpr h.le)

private lemma radius_pos (z : ℝ) (h : z^2 < 1) : 0 < rimRadius z :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

private lemma radius_neg (z : ℝ) : rimRadius (-z) = rimRadius z := by simp [rimRadius]

private lemma distinct (p : Bool) (z : ℝ) (h : z^2 < 1) :
    pt p z false ≠ pt p z true := by
  intro e
  have h₀ := congrArg (fun u : E => u 0) e
  have h₁ := congrArg (fun u : E => u 1) e
  have hr := radius_pos z h
  cases p <;> simp [pt,pm,xyz] at h₀ h₁ <;> linarith

private lemma antipodal (p : Bool) (z : ℝ) : pt p z false = -pt p (-z) true := by
  apply PiLp.ext
  intro i
  cases p <;> fin_cases i <;> simp [pt,pm,xyz,radius_neg]

private lemma notZero (hy : Configuration Y) (ho : ¬hasOpposite Y) {p : Bool} {z : ℝ}
    (h : Pair Y p z) (h' : Pair Y p (-z)) : False := by
  obtain ⟨i,hi⟩ := h false
  obtain ⟨j,hj⟩ := h' true
  have e : Y i = -Y j := by rw [hi,hj,antipodal]
  have ne : i ≠ j := by
    intro k
    subst j
    have he : Y i = 0 := by
      apply PiLp.ext
      intro l
      have ht := congrArg (fun x : E => x l) e
      simp at ht
      change Y i l = 0
      linarith
    have hu := hy.2 i
    rw [he,norm_zero] at hu
    exact zero_ne_one hu
  exact ho ⟨i,j,ne,e⟩

private lemma place {u : E} (hu : ‖u‖=1) (hs : Single u) :
    u 2^2 < 1 ∧ ∃ p s, u = pt p (u 2) s := by
  have he := real_inner_self_eq_norm_sq u
  rw [ip,hu] at he
  have eq : u = xyz (u 0) (u 1) (u 2) := by apply PiLp.ext;intro i;fin_cases i <;> rfl
  rcases hs.1 with h|h
  · have k : u 1 ≠ 0 := fun t => hs.2 ⟨h,t⟩
    have hz : u 2^2 < 1 := by nlinarith [sq_pos_of_ne_zero k]
    have hs' : u 1 = rimRadius (u 2) ∨ u 1 = -rimRadius (u 2) := by
      apply eq_or_eq_neg_of_sq_eq_sq
      rw [radius_sq _ hz]
      nlinarith
    refine ⟨hz,true,?_⟩
    rcases hs' with e|e
    · exact ⟨false,by rw [h,e] at eq;exact eq⟩
    · exact ⟨true,by rw [h,e] at eq;exact eq⟩
  · have k : u 0 ≠ 0 := fun t => hs.2 ⟨t,h⟩
    have hz : u 2^2 < 1 := by nlinarith [sq_pos_of_ne_zero k]
    have hs' : u 0 = rimRadius (u 2) ∨ u 0 = -rimRadius (u 2) := by
      apply eq_or_eq_neg_of_sq_eq_sq
      rw [radius_sq _ hz]
      nlinarith
    refine ⟨hz,false,?_⟩
    rcases hs' with e|e
    · exact ⟨false,by rw [h,e] at eq;exact eq⟩
    · exact ⟨true,by rw [h,e] at eq;exact eq⟩

private lemma slots (hy : Configuration Y) (hg : FullGroup Y = C2v) (ho : ¬hasOpposite Y)
    (hs : ∀ i, Single (Y i)) (i : Fin 8) :
    ∃ (p t s : Bool) (a : ℝ), 0 < a ∧ a < 1 ∧ Pair Y p (pm t a) ∧ Y i=pt p (pm t a) s := by
  obtain ⟨hz,p,s,hp⟩ := place (hy.2 i) (hs i)
  have H : Pair Y p (Y i 2) := by
    have h (q : Bool) : q=s ∨ q=(!s) := by cases q <;> cases s <;> simp
    intro q
    rcases h q with rfl|rfl
    · exact ⟨i,hp⟩
    · have hm : mask true true ∈ FullGroup Y := hg.symm ▸ member true true
      rw [←reflected,←show mask true true '' Set.range Y = Set.range Y from hm.2]
      exact Set.mem_image_of_mem _ ⟨i,hp⟩
  rcases lt_trichotomy (Y i 2) 0 with h|h|h
  · exact ⟨p,true,s,-Y i 2,neg_pos.mpr h,by nlinarith,by simpa [pm] using H,
      by simpa [pm] using hp⟩
  · exact (notZero hy ho H (by rwa [h,neg_zero,←h])).elim
  · exact ⟨p,false,s,Y i 2,h,by nlinarith,H,hp⟩

private def edge (i j : Fin 8) := (min i j,max i j)
private lemma edge_ord {i j : Fin 8} (h : i ≠ j) : (edge i j).1 < (edge i j).2 := by
  rcases lt_or_gt_of_ne h with t|t <;> simp [edge,t,t.le]
private lemma edge_eq {i j k l : Fin 8} (h : edge i j=edge k l) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  rcases le_total i j with a|a <;> rcases le_total k l with b|b <;>
    simp [edge,a,b] at h <;> omega

private lemma edge_ip (Y : Points 8) (i j : Fin 8) :
    dGram Y (edge i j).1 (edge i j).2 = ⟪Y i,Y j⟫ := by
  rcases le_total i j with h|h
  · simp [edge,min_eq_left h,max_eq_right h,dGram]
  · rw [edge,min_eq_right h,max_eq_left h]
    exact real_inner_comm _ _

private lemma high (hp : profileOK Y) {i j : Fin 8} (h : i ≠ j) :
    ⟪Y i,Y j⟫ < 121/200 := by
  have hh : meanBelow Y 1 0.605 := hp.1 0
  have ht := hh {edge i j} (by simp)
    (by intro e he;rw [Finset.mem_singleton] at he;subst e;exact edge_ord h)
  rw [Finset.sum_singleton,edge_ip] at ht
  norm_num at ht
  linarith

private lemma three (hp : profileOK Y) {i j k l : Fin 8}
    (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : j ≠ l) (h₄ : j ≠ k) (h₅ : i ≠ l) :
    ⟪Y i,Y j⟫+⟪Y i,Y k⟫+⟪Y j,Y l⟫ < 1.44 := by
  have hh : meanBelow Y 3 0.480 := hp.1 2
  have e₁ : edge i j ≠ edge i k := by intro e;have := edge_eq e;omega
  have e₂ : edge i j ≠ edge j l := by intro e;have := edge_eq e;omega
  have e₃ : edge i k ≠ edge j l := by intro e;have := edge_eq e;omega
  have hn : edge i j ∉ ({edge i k,edge j l} : Finset _) := by simp [e₁,e₂]
  have he := hh {edge i j,edge i k,edge j l}
    (by rw [Finset.card_insert_of_notMem hn];simp [e₃]) (by
      intro e he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact edge_ord h₁
      · exact edge_ord h₂
      · exact edge_ord h₃)
  rw [Finset.sum_insert hn,Finset.sum_pair e₃,edge_ip,edge_ip,edge_ip] at he
  norm_num at he
  linarith

private lemma pairGram (p t : Bool) (a : ℝ) (h : a^2<1) :
    ⟪pt p (pm t a) false,pt p (pm t a) true⟫ = 2*a^2-1 := by
  rw [ip]
  have e := radius_sq a h
  cases p <;> cases t <;> simp [pt,pm,xyz,radius_neg] <;> linarith

private lemma sameGram (p t s : Bool) (a b : ℝ) :
    ⟪pt p (pm t a) s,pt p (pm t b) s⟫ = rimRadius a*rimRadius b+a*b := by
  rw [ip]
  cases p <;> cases t <;> cases s <;> simp [pt,pm,xyz,radius_neg]

private lemma rim_le {a b : ℝ} (hb : 0 < b) (h : b < a) (ha : a < 1) :
    rimRadius a ≤ rimRadius a*rimRadius b+a*b := by
  have hs := radius_sq b (by nlinarith)
  have ht := radius_sq a (by nlinarith)
  have hr := radius_pos b (by nlinarith)
  have hq := radius_pos a (by nlinarith)
  have hmm : 1-b^2 ≤ rimRadius b := by nlinarith
  have h' : rimRadius a ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hmm hq.le,
    mul_le_mul_of_nonneg_right h' (sq_nonneg b),mul_lt_mul_of_pos_right h hb]

private lemma no_same_side (hp : profileOK Y) {p t : Bool} {a b : ℝ}
    (hb : 0 < b) (h : b < a) (ha : a < 1)
    (a₁ : Pair Y p (pm t a)) (b₁ : Pair Y p (pm t b)) : False := by
  have hz : a^2 < 1 := by nlinarith
  have hz' : (pm t a)^2 < 1 := by cases t <;> simpa [pm] using hz
  obtain ⟨i,hi⟩ := a₁ false
  obtain ⟨j,hj⟩ := a₁ true
  obtain ⟨k,hk⟩ := b₁ false
  obtain ⟨l,hl⟩ := b₁ true
  have e : i ≠ j := fun e => distinct p _ hz' (hi.symm.trans ((congrArg Y e).trans hj))
  have ne {i j : Fin 8} {s z : Bool} (hi : Y i=pt p (pm t a) s) (hj : Y j=pt p (pm t b) z) :
      i ≠ j := by
    intro eq
    have hh := congrArg (fun w : E => w 2) (hi.symm.trans ((congrArg Y eq).trans hj))
    change pt _ _ _ 2=pt _ _ _ 2 at hh
    rw [zz,zz] at hh
    cases t <;> simp [pm] at hh <;> linarith
  have h₁ := high hp e
  have h₂ := high hp (ne hi hk)
  have h₃ := three hp e (ne hi hk) (ne hj hl) (ne hj hk) (ne hi hl)
  rw [hi,hj,pairGram _ _ _ hz] at h₁
  rw [hi,hk,sameGram] at h₂
  rw [hi,hj,hk,hl,pairGram _ _ _ hz,sameGram,sameGram] at h₃
  have hr := radius_pos a hz
  have hs := radius_sq a hz
  have ht := rim_le hb h ha
  have r₁ : 0.44 < rimRadius a := by nlinarith only [h₁,hs,hr]
  have r₂ : rimRadius a < 0.605 := by linarith only [ht,h₂]
  nlinarith only [hs,h₃,ht,mul_pos (sub_pos.mpr r₁) (sub_pos.mpr r₂),
    show 0 < 0.605-rimRadius a by linarith]

private def ix : Bool → Bool → Bool → Fin 8
  | false,false,false => 0
  | false,false,true => 1
  | false,true,false => 2
  | false,true,true => 3
  | true,false,false => 4
  | true,false,true => 5
  | true,true,false => 6
  | true,true,true => 7

private def mag (a b c d : ℝ) (p t : Bool) :=
  if p then (if t then d else c) else (if t then b else a)

private lemma indexed (a b c d : ℝ) (p t s : Bool) :
    signedHeights a b c d (ix p t s) = pt p (pm t (mag a b c d p t)) s := by
  cases p <;> cases t <;> cases s <;> rfl

private lemma labels (i : Fin 8) : ∃ p t s, i=ix p t s := by
  fin_cases i
  · exact ⟨false,false,false,rfl⟩
  · exact ⟨false,false,true,rfl⟩
  · exact ⟨false,true,false,rfl⟩
  · exact ⟨false,true,true,rfl⟩
  · exact ⟨true,false,false,rfl⟩
  · exact ⟨true,false,true,rfl⟩
  · exact ⟨true,true,false,rfl⟩
  · exact ⟨true,true,true,rfl⟩

private def tags (w : E) : Bool × Bool × Bool :=
  (decide (w 0=0), decide (w 2<0), decide (w 0+w 1<0))

private lemma tags_pt {a : ℝ} (ha : 0 < a) (he : a < 1) (p t s : Bool) :
    tags (pt p (pm t a) s) = (p,t,s) := by
  have hr := radius_pos a (by nlinarith)
  cases p <;> cases t <;> cases s <;>
    simp [tags,pt,pm,xyz,radius_neg,hr.ne',ha.not_gt,hr.not_gt,hr,ha]

private lemma unit_pt (p s : Bool) {z : ℝ} (hz : z^2 < 1) : ‖pt p z s‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq,ip]
  cases p <;> cases s <;> simp [pt,pm,xyz] <;> linarith [radius_sq z hz]

variable {a b c d : ℝ}

private lemma range_mag (h : heightBox a b c d) (p t : Bool) :
    0 < mag a b c d p t ∧ mag a b c d p t < 1 := by
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := h
  cases p <;> cases t <;> simp [mag, *]

private lemma config (h : heightBox a b c d) : Configuration (signedHeights a b c d) := by
  have ht (p t s : Bool) : tags (signedHeights a b c d (ix p t s)) = (p,t,s) := by
    rw [indexed]
    exact tags_pt (range_mag h p t).1 (range_mag h p t).2 _ _ _
  constructor
  · intro i j e
    obtain ⟨p,t,s,rfl⟩ := labels i
    obtain ⟨p',t',s',rfl⟩ := labels j
    have k := congrArg tags e
    rw [ht,ht] at k
    exact congrArg (fun z => ix z.1 z.2.1 z.2.2) k
  · intro i
    obtain ⟨p,t,s,rfl⟩ := labels i
    rw [indexed]
    apply unit_pt
    obtain ⟨h₁,h₂⟩ := range_mag h p t
    cases t <;> simp only [pm,Bool.false_eq_true,↓reduceIte,neg_sq] <;> nlinarith

private lemma same_shape (hx : Configuration X) (Q : O) (h : ∀ i, Q (X i) ∈ Set.range Y) :
    shape X = shape Y := by
  choose σ hσ using h
  have hi : Function.Injective σ := by
    intro i j e
    exact hx.1 (Q.injective (by rw [←hσ,←hσ,e]))
  refine (shape_eq_iff _ _).mpr ⟨Q.symm,Equiv.ofBijective σ
    (Finite.injective_iff_bijective.mp hi),?_⟩
  intro i
  change X i=Q.symm (Y (σ i))
  rw [hσ,Q.symm_apply_apply]

private lemma arrange (hy : Configuration Y) (hg : FullGroup Y=C2v)
    (ho : ¬hasOpposite Y) (hs : ∀ i, Single (Y i)) (hp : profileOK Y) :
    ∃ a b c d, heightBox a b c d ∧ shape Y=shape (signedHeights a b c d) ∧
      Pair Y false a ∧ Pair Y false (-b) ∧ Pair Y true c ∧ Pair Y true (-d) := by
  choose p t s m h₁ h₂ h₃ h₄ using slots hy hg ho hs
  have unique (i j : Fin 8) (e : p i=p j) (e' : t i=t j) : m i=m j := by
    have hi := h₃ i
    rw [e,e'] at hi
    rcases lt_trichotomy (m i) (m j) with h|h|h
    · exact (no_same_side hp (h₁ i) h (h₂ j) (h₃ j) hi).elim
    · exact h
    · exact (no_same_side hp (h₁ j) h (h₂ i) hi (h₃ j)).elim
  let label := fun i => (p i,t i,s i)
  have inj : Function.Injective label := by
    intro i j eq
    obtain ⟨e,e',e''⟩ := (show p i=p j ∧ t i=t j ∧ s i=s j by simpa [label] using eq)
    apply hy.1
    rw [h₄ i,h₄ j,e,e',e'',unique i j e e']
  let q := Fintype.equivOfCardEq (show Fintype.card (Bool × Bool × Bool) =
      Fintype.card (Fin 8) by simp)
  have onto : Function.Surjective (q ∘ label) :=
    (Finite.injective_iff_bijective.mp (q.injective.comp inj)).2
  have pick (P T : Bool) : ∃ i, p i=P ∧ t i=T := by
    obtain ⟨i,hi⟩ := onto (q (P,T,false))
    have k := q.injective hi
    simp [label] at k
    exact ⟨i,k.1,k.2.1⟩
  choose j hj using pick
  let a := m (j false false)
  let b := m (j false true)
  let c := m (j true false)
  let d := m (j true true)
  have he (P T : Bool) : Pair Y P (pm T (m (j P T))) := by
    have k := h₃ (j P T)
    simpa only [(hj P T).1,(hj P T).2] using k
  have hbox : heightBox a b c d := ⟨h₁ _,h₁ _,h₁ _,h₁ _,h₂ _,h₂ _,h₂ _,h₂ _⟩
  refine ⟨a,b,c,d,hbox,?_,he false false,he false true,he true false,he true true⟩
  symm
  apply same_shape (config hbox) (LinearIsometryEquiv.refl ℝ E)
  intro i
  obtain ⟨P,T,S,rfl⟩ := labels i
  rw [indexed]
  have em : mag a b c d P T=m (j P T) := by cases P <;> cases T <;> rfl
  rw [em]
  exact he P T S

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

private def kernel (V : ℝ → ℝ) (t : ℝ) := V (2-2*t)

private lemma chord_eq (V : ℝ → ℝ) (hu : UnitPoints X) :
    Energy (chord V) X = Energy (dot (kernel V)) X := by
  unfold Energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [chord,dot,kernel,norm_sub_sq_real,hu,hu]
  congr 1
  ring

private lemma transport (hx : Realizable X) (h : shape X=shape Y) : Realizable Y := by
  obtain ⟨V,hv,⟨hi,hu⟩,hm⟩ := hx
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff Y X).mp h.symm
  have h₁ : Function.Injective Y := by
    intro i j e
    rw [hσ,hσ] at e
    exact σ.injective (hi (Q.injective e))
  have h₂ : UnitPoints Y := by
    intro i
    rw [hσ,Q.norm_map,hu]
  refine ⟨V,hv,⟨h₁,h₂⟩,fun Z hz => le_trans (le_of_eq ?_) (hm Z hz)⟩
  rw [chord_eq V h₂,chord_eq V hu]
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [ordered,ordered]
  simp_rw [hσ,Q.inner_map_map]
  have he (i : Fin 8) : ∑ j, kernel V ⟪X (σ i),X (σ j)⟫ =
      ∑ j, kernel V ⟪X (σ i),X j⟫ :=
    Equiv.sum_comp σ (fun j => kernel V ⟪X (σ i),X j⟫)
  simp_rw [he]
  exact Equiv.sum_comp σ (fun i => (∑ j, kernel V ⟪X i,X j⟫)-kernel V ⟪X i,X i⟫)

private def swapAxes : E →ₗ[ℝ] E where
  toFun w := xyz (w 1) (w 0) (w 2)
  map_add' x y := by apply PiLp.ext;intro i;fin_cases i <;> rfl
  map_smul' r x := by apply PiLp.ext;intro i;fin_cases i <;> rfl
private def swapO : O :=
  let T : E →ₗᵢ[ℝ] E := ⟨swapAxes,fun w => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,ip,ip]
    simp [swapAxes,xyz,add_comm]⟩
  T.toLinearIsometryEquiv rfl

private lemma interchange (h : heightBox a b c d) :
    shape (signedHeights a b c d) = shape (signedHeights c d a b) := by
  apply same_shape (config h) swapO
  intro i
  obtain ⟨p,t,s,rfl⟩ := labels i
  refine ⟨ix (!p) t s,?_⟩
  rw [indexed,indexed]
  change _ = swapAxes _
  cases p <;> cases t <;> rfl

private lemma reverse (h : heightBox a b c d) :
    shape (signedHeights a b c d) = shape (signedHeights b a d c) := by
  let negO : O := LinearIsometryEquiv.neg ℝ
  apply same_shape (config h) negO
  intro i
  obtain ⟨p,t,s,rfl⟩ := labels i
  refine ⟨ix p (!t) (!s),?_⟩
  rw [indexed,indexed]
  change _ = -pt _ _ _
  apply PiLp.ext
  intro i
  cases p <;> cases t <;> cases s <;> fin_cases i <;>
    simp [pt,pm,mag,xyz,radius_neg]

/- Negating the four points in the second plane leaves both internal
   blocks of the Gram matrix unchanged. Only the cross block contributes. -/
private def flip (X : Points 8) : Points 8 := fun i => if i.val<4 then X i else -X i

private lemma cut (V : ℝ → ℝ) (X : Points 8) :
    Energy (dot (kernel V)) X-Energy (dot (kernel V)) (flip X) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        oddPart V ⟪X (Fin.castAdd 4 i),X (Fin.natAdd 4 j)⟫ := by
  have piece (i j : Fin 8) :
      (if i < j then dot (kernel V) (X i) (X j) else 0) -
      (if i < j then dot (kernel V) (flip X i) (flip X j) else 0) =
      if i.val<4 then (if 4≤j.val then oddPart V ⟪X i,X j⟫ else 0) else 0 := by
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp [flip,hi,hj,not_le.mpr hj]
    · have he : i < j := by omega
      simp [flip,hi,hj,le_of_not_gt hj,he,dot,kernel,oddPart,inner_neg_right]
    · have he : ¬i < j := by omega
      simp [he,hi]
    · simp [flip,hi,hj,dot,inner_neg_left,inner_neg_right]
  simp only [Energy,Finset.sum_filter,←Finset.sum_sub_distrib,piece]
  rw [Fin.sum_univ_add (a:=4) (b:=4)]
  have hu (i : Fin 4) : i.val < 4 := i.isLt
  have hl (i : Fin 4) : ¬4 ≤ i.val := not_le.mpr i.isLt
  have hh (i : Fin 4) : ¬4+i.val < 4 := by omega
  simp only [Fin.val_castAdd,Fin.val_natAdd,hu,↓reduceIte,hh,
    Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_add (a:=4) (b:=4)]
  simp [hl]

private lemma cross (a b c d : ℝ) (i j : Fin 4) :
    ⟪signedHeights a b c d (Fin.castAdd 4 i), signedHeights a b c d (Fin.natAdd 4 j)⟫ =
      (if i.val<2 then a else -b)*(if j.val<2 then c else -d) := by
  let X := signedHeights a b c d
  have hx (k : Fin 4) : X (Fin.castAdd 4 k) 1=0 ∧
      X (Fin.castAdd 4 k) 2 = if k.val<2 then a else -b := by
    fin_cases k <;> exact ⟨rfl,rfl⟩
  have hy (k : Fin 4) : X (Fin.natAdd 4 k) 0=0 ∧
      X (Fin.natAdd 4 k) 2 = if k.val<2 then c else -d := by
    fin_cases k <;> exact ⟨rfl,rfl⟩
  rw [ip,(hx i).1,(hy j).1,(hx i).2,(hy j).2]
  ring

private lemma difference (V : ℝ → ℝ) (a b c d : ℝ) :
    Energy (dot (kernel V)) (signedHeights a b c d) -
        Energy (dot (kernel V)) (flip (signedHeights a b c d)) =
    4*(oddPart V (a*c)-oddPart V (a*d)-oddPart V (b*c)+oddPart V (b*d)) := by
  have hn (t : ℝ) : oddPart V (-t) = -oddPart V t := by
    simp [oddPart,sub_eq_add_neg]
  rw [cut]
  simp_rw [cross]
  norm_num [Fin.sum_univ_four,hn]
  ring

private def τ : Fin 8 → Fin 8 := ![0,1,2,3,7,6,5,4]
private lemma perm (a b c d : ℝ) : flip (signedHeights a b c d)=signedHeights a b d c ∘ τ := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  all_goals
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [flip,τ,signedHeights,fourHeights,xyz,radius_neg]

private lemma oppose (h : heightBox a b c d) (hs : Realizable (signedHeights a b c d))
    (hba : b < a) (hne : c ≠ d) : c < d := by
  by_contra! hle
  obtain ⟨V,hv,⟨_,hu⟩,hm⟩ := hs
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := h
  have hswap : heightBox a b d c := ⟨ha,hb,hd,hc,ha',hb',hd',hc'⟩
  have hτ : Function.Injective τ := by
    have ht (i : Fin 8) : τ (τ i)=i := by fin_cases i <;> rfl
    intro i j e
    have he := congrArg τ e
    rwa [ht,ht] at he
  have hf : Configuration (flip (signedHeights a b c d)) := by
    rw [perm]
    exact ⟨(config hswap).1.comp hτ,fun i => (config hswap).2 _⟩
  have he := hm _ hf
  rw [chord_eq V hu,chord_eq V hf.2] at he
  have hp := flip_better hv hb hba ha' hd (lt_of_le_of_ne hle hne.symm) hc'
  have h₀ := sub_nonpos.mpr he
  rw [difference] at h₀
  linarith

private def Normal (X : Points 8) : Prop :=
  ∃ a b c d : ℝ, heightBox a b c d ∧ b < a ∧ c < d ∧ d ≤ a ∧ a ≤ 0.896 ∧
    shape X = shape (signedHeights a b c d) ∧ MaxLt X (121/200)

private lemma finish (hp : M410) (hx : Realizable X) (h : heightBox a b c d)
    (he : shape X=shape (signedHeights a b c d)) (hba : b < a) (hcd : c < d)
    (hda : d ≤ a) : Normal X := by
  have h₁ := high ((hp 8 (Or.inr rfl) _).1 (transport hx he)) (show (0:Fin 8)≠1 by decide)
  change ⟪pt false (pm false a) false,pt false (pm false a) true⟫ < _ at h₁
  have ha := range_mag h false false
  change 0 < a ∧ a < 1 at ha
  rw [pairGram _ _ _ (by nlinarith [ha.1,ha.2])] at h₁
  exact ⟨a,b,c,d,h,hba,hcd,hda,by nlinarith,he,
    fun _ _ h => high ((hp 8 (Or.inr rfl) X).1 hx) h.ne⟩

private lemma normalize (hp : M410) (hx : Realizable X) (h : heightBox a b c d)
    (he : shape X=shape (signedHeights a b c d)) (hba : b < a) (hne : c ≠ d) :
    Normal X := by
  have hcd := oppose h (transport hx he) hba hne
  rcases le_total d a with hh|hh
  · exact finish hp hx h he hba hcd hh
  have h₁ := interchange h
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := h
  have h₂ : heightBox c d a b := ⟨hc,hd,ha,hb,hc',hd',ha',hb'⟩
  have h₃ : heightBox d c b a := ⟨hd,hc,hb,ha,hd',hc',hb',ha'⟩
  exact finish hp hx h₃ ((he.trans h₁).trans (reverse h₂)) hcd hba hh

end
end M702Work
open M702Work

theorem verifiedM702 (hM410 : M410) (hM437 : M437) (hM466 : M466) : M702 := by
  intro X hx ht
  obtain ⟨⟨Q,hg⟩,hs⟩ := ht
  let Y : Points 8 := fun i => Q (X i)
  have he : shape X=shape Y :=
    ((shape_eq_iff Y X).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩).symm
  have hr := transport hx he
  have hy : Configuration Y := hr.choose_spec.2.1
  have hp := (hM410 8 (Or.inr rfl) Y).1 hr
  have ho := hM437.2 Y hr
  obtain ⟨a,b,c,d,h,eq,pa,pb,pc,pd⟩ :=
    arrange hy hg ho (single_all Q (fun _ => rfl) hg hs) hp
  have hab : a ≠ b := by intro e;subst b;exact notZero hy ho pa pb
  have hcd : c ≠ d := by intro e;subst d;exact notZero hy ho pc pd
  rcases lt_or_gt_of_ne hab with hlt|hlt
  · have he' := (he.trans eq).trans (reverse h)
    obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := h
    exact normalize hM410 hx ⟨hb,ha,hd,hc,hb',ha',hd',hc'⟩ he' hlt hcd.symm
  · exact normalize hM410 hx h (he.trans eq) hlt hcd

end Sphere.Proofs
