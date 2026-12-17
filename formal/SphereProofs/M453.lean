import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Classical
namespace M453Work
noncomputable section

private def R (u : E) := xyz (-u 1) (u 0) (-u 2)
private def D (u : E) := xyz (-u 0) (-u 1) (u 2)
private def W (u : E) := xyz (u 1) (-u 0) (-u 2)
private def row (u : E) (g : E → ℝ) := g u+g (R u)+g (D u)+g (W u)
private def P (u v : E) := u 0*v 0+u 1*v 1
private def S (u v : E) := u 0*v 1-u 1*v 0
private def unit (u : E) := u 0^2+u 1^2+u 2^2 = 1
private def test (f : ℝ → ℝ) (u w v : E) := deriv f ⟪u,v⟫ * ⟪w,v⟫

private lemma ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

/-- The star at a vertex, obtained by moving that vertex alone. -/
private lemma star {n : ℕ} {X : Points n} {f : ℝ → ℝ} (h : Stationary f X)
    (i : Fin n) (w : E) (hw : ⟪X i,w⟫ = 0) : ∑ j, test f (X i) w (X j) = 0 := by
  let U : Points n := fun a => if a = i then w else 0
  have t : Tangent X U := by
    intro a
    by_cases k : a=i
    · subst a;simp [U,hw]
    · simp [U,k]
  let b := fun j => test f (X i) w (X j)
  have h₀ : b i = 0 := by unfold b test;rw [real_inner_comm (X i) w,hw,mul_zero]
  have split (j k : Fin n) : (if j < k then deriv f ⟪X j,X k⟫ * edgeD X U j k else 0) =
      (if j=i then (if j<k then b k else 0) else 0)+
      (if k=i then (if j<k then b j else 0) else 0) := by
    by_cases hj : j=i <;> by_cases hk : k=i
    · subst j k;simp
    · subst j;simp [edgeD,U,b,test,hk]
    · subst k;simp [edgeD,U,b,test,hj,real_inner_comm (X i) (X j),real_inner_comm w (X j)]
    · simp [edgeD,U,hj,hk]
  have eq := h U t
  unfold firstVar at eq
  simp only [Finset.sum_filter,split,Finset.sum_add_distrib] at eq
  rw [Finset.sum_comm (f:=fun j k => if j=i then (if j<k then b k else 0) else 0)] at eq
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at eq
  rw [←Finset.sum_add_distrib] at eq
  refine Eq.trans (Finset.sum_congr rfl ?_) eq
  intro k _
  change b k = _
  rcases lt_trichotomy i k with h|h|h
  · simp [h,h.not_gt]
  · subst k;simp [h₀]
  · simp [h,h.not_gt]

private def balance (f : ℝ → ℝ) (u v : E) :=
  ∀ w : E, ⟪u,w⟫ = 0 → row u (test f u w)+row v (test f u w) = 0
private def rise (u : E) := xyz (-u 2*u 0) (-u 2*u 1) (1-u 2^2)
private def spin (u : E) := xyz (-u 1) (u 0) 0


private lemma ip₀ (u v : E) : ⟪u,v⟫ = u 2*v 2+P u v := by
  rw [ip];unfold P;ring
private lemma ip₁ (u v : E) : ⟪u,R v⟫ = -(u 2*v 2)-S u v := by
  rw [ip];simp [R,S,xyz];ring
private lemma ip₂ (u v : E) : ⟪u,D v⟫ = u 2*v 2-P u v := by
  rw [ip];simp [D,P,xyz];ring
private lemma ip₃ (u v : E) : ⟪u,W v⟫ = -(u 2*v 2)+S u v := by
  rw [ip];simp [W,S,xyz];ring

variable {u v : E} {f : ℝ → ℝ}

private lemma selfP (hu : unit u) : P u u = 1-u 2^2 := by
  unfold unit at hu
  unfold P
  linarith

private lemma selfS (u : E) : S u u = 0 := by unfold S;ring

private lemma squares (hu : unit u) (hv : unit v) :
    P u v ^ 2+S u v ^ 2 = (1-u 2^2)*(1-v 2^2) := by
  rw [←selfP hu,←selfP hv]; unfold P S;ring

private lemma rise_orth (hu : unit u) : ⟪u,rise u⟫ = 0 := by
  rw [ip]
  simp [rise,xyz]
  unfold unit at hu
  linear_combination -u 2*hu

private lemma riseP (u v : E) : P (rise u) v = -u 2*P u v := by
  simp [P,rise,xyz];ring
private lemma riseS (u v : E) : S (rise u) v = -u 2*S u v := by
  simp [S,rise,xyz];ring
private lemma riseZ (u : E) : rise u 2 = 1-u 2^2 := rfl

private lemma inside (f : ℝ → ℝ) (hu : unit u) :
    row u (test f u (rise u)) =
    2*u 2*(1-u 2^2)*(deriv f (2*u 2^2-1)-deriv f (-(u 2^2))) := by
  have hh : ⟪rise u,u⟫ = 0 := (real_inner_comm _ _).trans (rise_orth hu)
  unfold row test
  rw [hh,ip₁,ip₁,ip₂,ip₂,ip₃,ip₃,riseP,riseS,riseZ,selfP hu,selfS]
  rw [show u 2*u 2-(1-u 2^2)=2*u 2^2-1 by ring]
  simp only [sub_zero,add_zero,←sq]
  ring

private def middle (g : ℝ → ℝ) (p a b : ℝ) :=
  (g (p+a)+g (p-a)-g (-p+b)-g (-p-b))/2

private lemma abs_sum (g : ℝ → ℝ) (p a : ℝ) :
    g (p+|a|)+g (p-|a|) = g (p+a)+g (p-a) := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,sub_neg_eq_add,←sub_eq_add_neg,add_comm]

private lemma abs_diff (f : ℝ → ℝ) (p a : ℝ) :
    deriv f (p+a)-deriv f (p-a) = 2*a*s4Average f p |a| := by
  rcases lt_trichotomy a 0 with h|rfl|h
  · rw [abs_of_neg h,s4Average]
    simp [h.ne]
    field_simp [h.ne]; ring
  · simp
  · rw [abs_of_pos h,s4Average]
    simp [h.ne',mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h.ne')]

private lemma outside (f : ℝ → ℝ) (u v : E) :
    row v (test f u (rise u)) =
      2*v 2*(1-u 2^2)*middle (deriv f) (u 2*v 2) |P u v| |S u v| -
      2*u 2*((P u v)^2*s4Average f (u 2*v 2) |P u v|+
        (S u v)^2*s4Average f (-(u 2*v 2)) |S u v|) := by
  unfold row test middle
  rw [ip₀ u v,ip₀ (rise u) v,ip₁,ip₁,ip₂,ip₂,ip₃,ip₃,riseP,riseS,riseZ]
  rw [abs_sum,sub_sub,abs_sum]
  linear_combination -u 2*P u v*abs_diff f (u 2*v 2) (P u v)
    - u 2*S u v*abs_diff f (-(u 2*v 2)) (S u v)


private def compatible (f : ℝ → ℝ) (u v : E) :=
  P u v = 0 ∨ s4Average f (u 2*v 2) |P u v| = s4Average f (-(u 2*v 2)) |S u v|

private lemma height (hu : unit u) (hv : unit v) (h : balance f u v)
    (hz : 0 < u 2) (ha : u 2^2 < 1) (hc : compatible f u v) :
    deriv f (2*u 2^2-1)-deriv f (-(u 2^2)) +
      (u 2*v 2)/(u 2^2)*middle (deriv f) (u 2*v 2) |P u v| |S u v| -
      (1-v 2^2)*s4Average f (-(u 2*v 2)) |S u v| = 0 := by
  have eq := h (rise u) (rise_orth hu)
  rw [inside f hu,outside] at eq
  have ht : (P u v)^2*s4Average f (u 2*v 2) |P u v|+
        (S u v)^2*s4Average f (-(u 2*v 2)) |S u v| =
      (1-u 2^2)*(1-v 2^2)*s4Average f (-(u 2*v 2)) |S u v| := by
    rw [←squares hu hv,add_mul]
    rcases hc with h|h
    · simp [h]
    · rw [h]
  rw [ht] at eq
  have hr : (u 2*v 2)/(u 2^2) = v 2/u 2 := by field_simp
  rw [hr]
  apply mul_left_cancel₀ (show 2*u 2*(1-u 2^2) ≠ 0 from
    (mul_pos (mul_pos (by norm_num) hz) (sub_pos.mpr ha)).ne')
  have e : u 2*(v 2/u 2)=v 2 := mul_div_cancel₀ _ hz.ne'
  linear_combination eq + 2*(1-u 2^2)*middle (deriv f) (u 2*v 2) |P u v| |S u v| * e

private lemma revP (u v : E) : P v u = P u v := by unfold P;ring
private lemma revS (u v : E) : |S v u| = |S u v| := by
  rw [show S v u = -S u v by unfold S;ring,abs_neg]

private lemma equations (hu : unit u) (hv : unit v) (h : balance f u v) (h' : balance f v u)
    (hz : 0 < u 2) (hw : 0 < v 2) (ha : u 2^2 < 1) (hb : v 2^2 < 1)
    (hc : compatible f u v) :
    s4Equations f (u 2^2) (v 2^2) |P u v| |S u v| := by
  have hd : compatible f v u := by
    unfold compatible
    rw [revP u v,revS u v,mul_comm (v 2) (u 2)]
    exact hc
  have hw' := height hv hu h' hw hb hd
  rw [revP u v,revS u v,mul_comm (v 2) (u 2)] at hw'
  unfold s4Equations
  rw [←mul_pow,Real.sqrt_sq (mul_pos hz hw).le]
  exact ⟨height hu hv h hz ha hc,hw'⟩


private lemma RR (u : E) : R (R u) = D u := by simp [R,D,xyz]
private lemma RD (u : E) : R (D u) = W u := by simp [R,D,W,xyz]
private lemma RW (u : E) : R (W u) = u := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [R,W,xyz]


private def cycle4 (u : E) : Finset E := {u,R u,D u,W u}
private def Closed (T : Finset E) := ∀ w ∈ T, R w ∈ T

private lemma mem {u x : E} :
    x ∈ cycle4 u ↔ x=u ∨ x=R u ∨ x=D u ∨ x=W u := by
  simp [cycle4]

private lemma closed (u : E) : Closed (cycle4 u) := by
  intro x h
  rcases mem.mp h with rfl|rfl|rfl|rfl <;> simp [mem,RR,RD,RW]

private lemma below {T : Finset E} (h : Closed T) (hu : u ∈ T) :
    cycle4 u ⊆ T := by
  intro x hx
  have h₁ := h u hu
  have h₂ := h _ h₁
  rw [RR] at h₂
  have h₃ := h _ h₂
  rw [RD] at h₃
  rcases mem.mp hx with rfl|rfl|rfl|rfl <;> assumption

private lemma prev {T : Finset E} (h : Closed T) {x : E} (hx : R x ∈ T) : x ∈ T := by
  have h' := h _ (h _ (h _ hx))
  rwa [RR x,RD x,RW x] at h'

private lemma separate (h : v ∉ cycle4 u) : Disjoint (cycle4 u) (cycle4 v) := by
  have hc := closed u
  rw [Finset.disjoint_left]
  intro x hx hy
  apply h
  rcases mem.mp hy with rfl|rfl|rfl|rfl
  · exact hx
  · exact prev hc hx
  · rw [←RR] at hx
    exact prev hc (prev hc hx)
  · rw [←RD,←RR] at hx
    exact prev hc (prev hc (prev hc hx))

private lemma distinct (hu : unit u) (ha : u 2^2 < 1) :
    u ∉ ({R u,D u,W u} : Finset E) ∧ R u ∉ ({D u,W u} : Finset E) ∧ D u ≠ W u := by
  have hr : u ≠ R u := by
    intro e
    have x := congrArg (fun v : E => v 0) e
    have y := congrArg (fun v : E => v 1) e
    simp [R,xyz] at x y
    unfold unit at hu
    nlinarith
  have hd : u ≠ D u := by
    intro e
    have x := congrArg (fun v : E => v 0) e
    have y := congrArg (fun v : E => v 1) e
    simp [D,xyz] at x y
    unfold unit at hu
    nlinarith
  have hw : u ≠ W u := fun e => hr (by simpa [RW] using (congrArg R e).symm)
  have h₁ : D u ≠ W u := fun e => hw (by simpa [RD,RW] using (congrArg R e).symm)
  have h₂ : R u ≠ W u := fun e => hd (by simpa [RR,RW] using (congrArg R e).symm)
  have h₃ : R u ≠ D u := fun e => h₁ (by simpa [RR,RD] using (congrArg R e))
  simp [hr,hd,hw,h₁,h₂,h₃]

private lemma cardinal (hu : unit u) (ha : u 2^2 < 1) : (cycle4 u).card = 4 := by
  obtain ⟨h,k,l⟩ := distinct hu ha
  rw [cycle4,Finset.card_insert_of_notMem h,Finset.card_insert_of_notMem k]
  simp [l]

private lemma sum_cycle (hu : unit u) (ha : u 2^2 < 1) (g : E → ℝ) :
    ∑ x ∈ cycle4 u, g x = row u g := by
  obtain ⟨h,k,l⟩ := distinct hu ha
  rw [cycle4,Finset.sum_insert h,Finset.sum_insert k,Finset.sum_pair l]
  simp [row,add_assoc]

private def poles : Finset E := {xyz 0 0 1,xyz 0 0 (-1)}
private lemma away (hu : unit u) (hn : u ∉ poles) : u 2^2 < 1 := by
  unfold unit at hu
  by_contra! h
  have hx : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
  have hy : u 1 = 0 := by nlinarith
  have hz : u 2 = 1 ∨ u 2 = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    nlinarith
  apply hn
  rw [poles,Finset.mem_insert,Finset.mem_singleton]
  rcases hz with hz|hz
  · left;apply PiLp.ext;intro i;fin_cases i <;> simp [xyz,hx,hy,hz]
  · right;apply PiLp.ext;intro i;fin_cases i <;> simp [xyz,hx,hy,hz]


private lemma nonpole {T U : Finset E} (hT : T.card=8) (hU : U.card ≤ 4)
    (h : Closed T) (k : Closed U) (hs : ∀ w ∈ T, unit w) :
    ∃ u ∈ T, u ∉ U ∧ 0 ≤ u 2 ∧ u 2^2 < 1 := by
  have hp : poles.card ≤ 2 := by
    unfold poles
    exact (Finset.card_insert_le _ _).trans (by simp)
  have he : (poles ∪ U).card < T.card := by
    have hm := Finset.card_union_le poles U
    omega
  obtain ⟨w,hw,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card he
  have hw' := away (hs w hw) (fun e => hn (Finset.mem_union_left _ e))
  have out : w ∉ U := fun e => hn (Finset.mem_union_right _ e)
  rcases le_total 0 (w 2) with a|a
  · exact ⟨w,hw,out,a,hw'⟩
  · refine ⟨R w,h w hw,fun e => out (prev k e),?_,?_⟩
    · change 0 ≤ -w 2
      exact neg_nonneg.mpr a
    · change (-w 2)^2 < 1
      rwa [neg_sq]

private def PointsSet (Y : Points 8) := Finset.univ.image Y
private lemma points {Y : Points 8} {w : E} :
    w ∈ PointsSet Y ↔ w ∈ Set.range Y := by
  simp [PointsSet,Set.mem_range]

private lemma closed_group {Y : Points 8} (hy : FullGroup Y = improper4) : Closed (PointsSet Y) := by
  have h : R ∈ FullGroup Y := by
    rw [hy]
    refine ⟨(1 : Fin 4),?_⟩
    funext x
    simp [R,turn]
  intro w hw
  rw [points,←show R '' Set.range Y = Set.range Y from h.2]
  exact Set.mem_image_of_mem _ (points.mp hw)

private lemma unit_of_mem {Y : Points 8} (hy : Configuration Y) (w : E)
    (hw : w ∈ PointsSet Y) : unit w := by
  obtain ⟨i,rfl⟩ := points.mp hw
  have hh := real_inner_self_eq_norm_sq (Y i)
  rw [ip,hy.2] at hh
  unfold unit
  linarith

private lemma decompose {Y : Points 8} (hy : Configuration Y) (hg : FullGroup Y = improper4) :
    ∃ u v : E, 0 ≤ v 2 ∧ v 2 ≤ u 2 ∧ u 2^2 < 1 ∧ v 2^2 < 1 ∧
      Disjoint (cycle4 u) (cycle4 v) ∧ cycle4 u ∪ cycle4 v = PointsSet Y := by
  have hc : (PointsSet Y).card=8 := by
    rw [PointsSet,Finset.card_image_of_injective _ hy.1,Finset.card_univ,Fintype.card_fin]
  have h := closed_group hg
  have hu := unit_of_mem hy
  obtain ⟨u,hu₁,_,hu₂,hu₃⟩ := nonpole hc (U:=∅) (by simp) h
    (by intro w hw;simp at hw) hu
  have h₁ := cardinal (hu u hu₁) hu₃
  obtain ⟨v,hv₁,hv',hv₂,hv₃⟩ := nonpole hc h₁.le h (closed u) hu
  have h₂ := cardinal (hu v hv₁) hv₃
  have hd := separate hv'
  have he : cycle4 u ∪ cycle4 v = PointsSet Y := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset (below h hu₁) (below h hv₁))
    rw [Finset.card_union_of_disjoint hd,h₁,h₂,hc]
  rcases le_total (v 2) (u 2) with h|h
  · exact ⟨u,v,hv₂,h,hu₃,hv₃,hd,he⟩
  · exact ⟨v,u,hu₂,h,hv₃,hu₃,hd.symm,by rw [Finset.union_comm,he]⟩

private lemma balanced {Y : Points 8} (hy : Configuration Y) (hs : Stationary f Y)
    (hu : unit u) (hv : unit v) (ha : u 2^2 < 1) (hb : v 2^2 < 1)
    (hd : Disjoint (cycle4 u) (cycle4 v)) (he : cycle4 u ∪ cycle4 v = PointsSet Y) :
    balance f u v := by
  have h₁ : u ∈ PointsSet Y := by rw [←he];exact Finset.mem_union_left _ (mem.mpr (Or.inl rfl))
  obtain ⟨i,hi⟩ := points.mp h₁
  intro w hw
  have hh := star hs i w (by rw [hi]; exact hw)
  rw [hi] at hh
  rw [←sum_cycle hu ha,←sum_cycle hv hb,←Finset.sum_union hd,he,PointsSet,
    Finset.sum_image hy.1.injOn]
  exact hh

private lemma transport {X : Points 8} (Q : O) (hs : Stationary f X) :
    Stationary f (fun i => Q (X i)) := by
  intro w hw
  let v : Points 8 := fun i => Q.symm (w i)
  have hv : Tangent X v := by
    intro i
    rw [←Q.inner_map_map]
    simp only [v,LinearIsometryEquiv.apply_symm_apply]
    exact hw i
  refine Eq.trans ?_ (hs v hv)
  unfold firstVar
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Q.inner_map_map,edgeD,edgeD]
  have e (x y : E) : ⟪Q x,y⟫ = ⟪x,Q.symm y⟫ := by
    rw [←Q.inner_map_map x (Q.symm y),Q.apply_symm_apply]
  rw [e (X i),real_inner_comm (Q (X j)) (w i),e (X j),real_inner_comm (Q.symm (w i)) (X j)]


private def ref (c s : ℝ) : E →ₗ[ℝ] E where
  toFun x := xyz (c*x 0+s*x 1) (s*x 0-c*x 1) (x 2)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [xyz] <;> ring

private lemma isom {c s : ℝ} (h : c^2+s^2=1) : ∃ Q : O, (Q : E → E) = ref c s := by
  have hs : ∀ x : E, ‖ref c s x‖ = ‖x‖ := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,ip,ip]
    simp [ref,xyz]
    linear_combination (x 0^2+x 1^2)*h
  let T : E →ₗᵢ[ℝ] E := ⟨ref c s,hs⟩
  exact ⟨T.toLinearIsometryEquiv rfl,rfl⟩

private lemma flipR (c s : ℝ) (x : E) : ref c s (R x) = W (ref c s x) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [ref,R,W,xyz] <;> ring

private lemma illegal {c s : ℝ} (h : c^2+s^2=1) : (ref c s : E → E) ∉ improper4 := by
  rintro ⟨j,hj⟩
  have commute (x : E) : ref c s (R x) = R (ref c s x) := by
    rw [hj]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [R,turn,xyz] <;> ring
  have eq := commute (xyz 1 0 0)
  rw [flipR] at eq
  have e₁ := congrArg (fun x : E => x 0) eq
  have e₂ := congrArg (fun x : E => x 1) eq
  simp [W,R,ref,xyz] at e₁ e₂
  nlinarith

private lemma ref_cycle {Y : Points 8} (hg : FullGroup Y = improper4)
    {c s : ℝ} (x : E) (hx : ref c s x ∈ PointsSet Y) :
    ∀ z ∈ cycle4 x, ref c s z ∈ PointsSet Y := by
  have hc := closed_group hg
  have hW (x : E) (hx : x ∈ PointsSet Y) : W x ∈ PointsSet Y :=
    below hc hx (mem.mpr (Or.inr (Or.inr (Or.inr rfl))))
  have step (x : E) (hx : ref c s x ∈ PointsSet Y) :
      ref c s (R x) ∈ PointsSet Y := by rw [flipR];exact hW _ hx
  intro z hz
  have h₁ := step _ hx
  have h₂ := step _ h₁
  rw [RR] at h₂
  have h₃ := step _ h₂
  rw [RD] at h₃
  rcases mem.mp hz with rfl|rfl|rfl|rfl
  · exact hx
  · exact h₁
  · exact h₂
  · exact h₃

private lemma no_reflection {Y : Points 8} (hg : FullGroup Y = improper4)
    (he : cycle4 u ∪ cycle4 v = PointsSet Y)
    {c s : ℝ} (h : c^2+s^2=1) (hu : ref c s u ∈ PointsSet Y) (hv : ref c s v ∈ PointsSet Y) :
    False := by
  obtain ⟨Q,hQ⟩ := isom h
  have sub : ref c s '' Set.range Y ⊆ Set.range Y := by
    rintro _ ⟨x,hx,rfl⟩
    apply (points (Y:=Y) (w:=ref c s x)).mp
    have hh := points.mpr hx
    rw [←he] at hh
    exact (Finset.mem_union.mp hh).elim (ref_cycle hg u hu x) (ref_cycle hg v hv x)
  have hp : Preserves Y (ref c s) := by
    apply Set.eq_of_subset_of_ncard_le sub _ (Set.finite_range Y)
    rw [←hQ,Set.ncard_image_of_injective _ Q.injective]
  apply illegal h
  rw [←hg]
  exact ⟨⟨Q,hQ⟩,hp⟩


private lemma reflection_pair (hu : unit u) (hv : unit v) (ha : u 2^2 < 1)
    (hz : u 2 = v 2) :
    ∃ c s : ℝ, c^2+s^2=1 ∧ ref c s u = v ∧ ref c s v = u := by
  have hU : 0 < P u u := by rw [selfP hu];exact sub_pos.mpr ha
  have e : P u u = P v v := by rw [selfP hu,selfP hv,hz]
  let C := u 0*v 0-u 1*v 1
  let S₀ := u 0*v 1+u 1*v 0
  have es : C^2+S₀^2 = P u u*P v v := by unfold C S₀ P;ring
  refine ⟨C/P u u,S₀/P u u,?_,?_,?_⟩
  · rw [div_pow,div_pow,←add_div,es,←e,←sq,div_self (by positivity)]
  · apply PiLp.ext
    intro i
    fin_cases i
    · change C/P u u*u 0+S₀/P u u*u 1=v 0
      field_simp
      unfold C S₀ P
      ring
    · change S₀/P u u*u 0-C/P u u*u 1=v 1
      field_simp
      unfold C S₀ P
      ring
    · exact hz
  · rw [e]
    have hV : 0 < P v v := by rwa [←e]
    apply PiLp.ext
    intro i
    fin_cases i
    · change C/P v v*v 0+S₀/P v v*v 1=u 0
      field_simp
      unfold C S₀ P
      ring
    · change S₀/P v v*v 0-C/P v v*v 1=u 1
      field_simp
      unfold C S₀ P
      ring
    · exact hz.symm

private lemma horizontal (hu : unit u) (ha : u 2^2 < 1) {w x : E}
    (hp : P u w=P u x) (hs : S u w=S u x) (hz : w 2=x 2) : w=x := by
  have pu : 0 < P u u := by rw [selfP hu];linarith
  apply PiLp.ext
  intro i
  fin_cases i
  · change w 0=x 0
    apply mul_left_cancel₀ pu.ne'
    simp only [P,S] at hp hs ⊢
    linear_combination u 0*hp-u 1*hs
  · change w 1=x 1
    apply mul_left_cancel₀ pu.ne'
    simp only [P,S] at hp hs ⊢
    linear_combination u 1*hp+u 0*hs
  · exact hz

private lemma phase {Y : Points 8} (hg : FullGroup Y = improper4)
    (he : cycle4 u ∪ cycle4 v = PointsSet Y)
    (hu : unit u) (ha : u 2^2 < 1) :
    P u v ≠ 0 ∧ S u v ≠ 0 ∧ (v 2 = 0 → |P u v| ≠ |S u v|) := by
  obtain ⟨c,s,h,fix,_⟩ := reflection_pair hu hu ha rfl
  have deny (w : E) (hw : w ∈ cycle4 v) (hp : P u w=P u v)
      (hs : S u w= -S u v) (hz : w 2=v 2) : False := by
    have ep : P u (ref c s v)=P (ref c s u) v := by simp [P,ref,xyz];ring
    have es : S u (ref c s v)= -S (ref c s u) v := by simp [S,ref,xyz];ring
    rw [fix] at ep es
    have hw' : ref c s v = w := horizontal hu ha (ep.trans hp.symm) (es.trans hs.symm) hz.symm
    apply no_reflection hg he h
    · rw [fix,←he]
      exact Finset.mem_union_left _ (mem.mpr (Or.inl rfl))
    · rw [hw',←he]
      exact Finset.mem_union_right _ hw
  refine ⟨fun e => ?_,fun e => ?_,fun e eq => ?_⟩
  · apply deny (D v) (by simp [mem]) _ _ rfl
    · have hh : P u (D v)= -P u v := by simp [P,D,xyz];ring
      rw [hh,e,neg_zero]
    · simp [S,D,xyz];ring
  · exact deny v (by simp [mem]) rfl (by rw [e,neg_zero]) rfl
  rcases abs_eq_abs.mp eq with h₁|h₁
  · apply deny (W v) (by simp [mem]) _ _ (by simp [W,xyz,e])
    · rw [h₁];simp [P,S,W,xyz];ring
    · have hh : S u (W v)= -P u v := by simp [P,S,W,xyz];ring
      rw [hh,h₁]
  · apply deny (R v) (by simp [mem]) _ _ (by simp [R,xyz,e])
    · rw [h₁];simp [P,S,R,xyz];ring
    · have hh : S u (R v)= P u v := by simp [P,S,R,xyz]
      rw [hh,h₁]


private abbrev J : Set ℝ := Set.Ico (-1) 1
private abbrev F (f : ℝ → ℝ) := iteratedDeriv 2 f
private abbrev G (f : ℝ → ℝ) := iteratedDeriv 3 f

variable {a b : ℝ}

private lemma dg (hf : validS4 f) {u : ℝ} (hu : u ∈ J) : HasDerivAt (deriv f) (F f u) u := by
  have h := (hf.2 u hu).1
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at h
  unfold F
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  exact (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt

private lemma dF (hf : validS4 f) {u : ℝ} (hu : u ∈ J) : HasDerivAt (F f) (G f u) u := by
  have h := (hf.2 u hu).2.1
  rw [show (3:ℕ) = 2+1 by rfl,iteratedDeriv_succ] at h
  unfold G
  rw [show (3:ℕ) = 2+1 by rfl,iteratedDeriv_succ]
  exact (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt

private lemma mvt {u v : ℝ} {g h : ℝ → ℝ} (hd : ∀ {t}, t ∈ J → HasDerivAt g (h t) t)
    (hu : -1 ≤ u) (hv : v < 1) (huv : u < v) :
    ∃ t ∈ Set.Ioo u v, g v - g u = (v-u)*h t := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g h huv
    (fun x hx => (hd ⟨hu.trans hx.1,hx.2.trans_lt hv⟩).continuousAt.continuousWithinAt)
    (fun x hx => hd ⟨hu.trans hx.1.le,hx.2.trans hv⟩)
  exact ⟨t,ht,by rw [mul_comm,←div_eq_iff (sub_pos.mpr huv).ne',he]⟩

private lemma inc {g h : ℝ → ℝ} (hd : ∀ {t}, t ∈ J → HasDerivAt g (h t) t)
    (hp : ∀ t ∈ J, 0 < h t) : StrictMonoOn g J := by
  intro x hx y hy hxy
  obtain ⟨t,ht,he⟩ := mvt hd hx.1 hy.2 hxy
  exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr hxy)
    (hp t ⟨hx.1.trans ht.1.le,ht.2.trans hy.2⟩))

private lemma strictPair (hf : validS4 f) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    deriv f a+deriv f (-a) < deriv f b+deriv f (-b) := by
  have hi : StrictMonoOn (F f) J := inc (dF hf) (fun x hx => (hf.2 x hx).2.1)
  obtain ⟨s,hs,es⟩ := mvt (dg hf) (show -1 ≤ a by linarith) hb hab
  obtain ⟨t,ht,et⟩ := mvt (dg hf) (show -1 ≤ -b by linarith) (show -a < 1 by linarith)
    (by linarith)
  have he := hi ⟨by linarith [ht.1],by linarith [ht.2]⟩
    ⟨by linarith [hs.1],by linarith [hs.2]⟩ (show t < s by linarith [ht.2,hs.1])
  linarith only [es,et,mul_lt_mul_of_pos_left he (sub_pos.mpr hab)]

private lemma equator (hf : validS4 f) (hu : unit u) (hv : unit v)
    (hz : 0 < u 2) (hw : v 2 = 0) (h : balance f v u) :
    |P u v| = |S u v| := by
  have ht := h (rise v) (rise_orth hv)
  rw [inside f hv,outside,hw,revP u v,revS u v] at ht
  have ht' : middle (deriv f) 0 |P u v| |S u v| = 0 := by
    simp only [zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one,zero_add] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by positivity)
  unfold middle at ht'
  simp only [zero_add,zero_sub,neg_zero] at ht'
  have hs := squares hu hv
  rw [hw] at hs
  have hp : |P u v| < 1 := by
    nlinarith only [hs,sq_abs (P u v),sq_nonneg (S u v),sq_pos_of_pos hz,
      sq_nonneg (|P u v|-1)]
  have hk : |S u v| < 1 := by
    nlinarith only [hs,sq_abs (S u v),sq_nonneg (P u v),sq_pos_of_pos hz,
      sq_nonneg (|S u v|-1)]
  rcases lt_trichotomy |P u v| |S u v| with e|e|e
  · linarith only [ht',strictPair hf (abs_nonneg _) e hk]
  · exact e
  · linarith only [ht',strictPair hf (abs_nonneg _) e hp]


private lemma spin_row (f : ℝ → ℝ) (u v : E) :
    row v (test f u (spin u)) = 2*P u v*S u v*
      (s4Average f (u 2*v 2) |P u v|-s4Average f (-(u 2*v 2)) |S u v|) := by
  have hp : P (spin u) v = S u v := by simp [P,S,spin,xyz];ring
  have hs : S (spin u) v = -P u v := by simp [P,S,spin,xyz];ring
  have hz : spin u 2 = 0 := rfl
  unfold row test
  rw [ip₀ u v,ip₀ (spin u) v,ip₁,ip₁,ip₂,ip₂,ip₃,ip₃,hp,hs,hz]
  linear_combination S u v*abs_diff f (u 2*v 2) (P u v)
    - P u v*abs_diff f (-(u 2*v 2)) (S u v)

private lemma angular (h : balance f u v) (hp : P u v ≠ 0) (hs : S u v ≠ 0) :
    s4Average f (u 2*v 2) |P u v| = s4Average f (-(u 2*v 2)) |S u v| := by
  have h₀ : ⟪u,spin u⟫ = 0 := by rw [ip];simp [spin,xyz];ring
  have he := h _ h₀
  rw [spin_row,spin_row,selfS,mul_zero,zero_mul,zero_add] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero hp) hs))


end
end M453Work

open M453Work

theorem verifiedM453 (hM125 : M125) : M453 := by
  rintro f X hf hx hs ⟨Q,hg⟩
  let Y : Points 8 := fun i => Q (X i)
  have hy : Configuration Y := ⟨Q.injective.comp hx.1,fun i => (Q.norm_map _).trans (hx.2 i)⟩
  obtain ⟨u,v,hv0,hvu,ha,hb,hd,he⟩ := decompose hy hg
  have hu' : u ∈ PointsSet Y := by
    rw [←he]
    exact Finset.mem_union_left _ (mem.mpr (Or.inl rfl))
  have hv' : v ∈ PointsSet Y := by
    rw [←he]
    exact Finset.mem_union_right _ (mem.mpr (Or.inl rfl))
  have hu := unit_of_mem hy u hu'
  have hv := unit_of_mem hy v hv'
  have hz : v 2 < u 2 := by
    refine hvu.lt_of_ne fun eq => ?_
    obtain ⟨c,s,h,h₁,h₂⟩ := reflection_pair hu hv ha eq.symm
    exact no_reflection hg he h (h₁.symm ▸ hv') (h₂.symm ▸ hu')
  have hu0 := hv0.trans_lt hz
  obtain ⟨hp,hq,heq⟩ := phase hg he hu ha
  have ht : Stationary f Y := transport Q hs
  have left := balanced hy ht hu hv ha hb hd he
  have right := balanced hy ht hv hu hb ha hd.symm (by rw [Finset.union_comm,he])
  have hvp : 0 < v 2 := hv0.lt_of_ne fun e => heq e.symm (equator hf hu hv hu0 e.symm right)
  have ang := angular left hp hq
  refine ⟨u 2^2,v 2^2,|P u v|,|S u v|,⟨sq_pos_of_pos hvp,?_,ha,abs_nonneg _,
    abs_pos.mpr hq,?_⟩,abs_pos.mpr hp,equations hu hv left right hu0 hvp ha hb (Or.inr ang),?_⟩
  · nlinarith
  · rw [sq_abs,sq_abs,squares hu hv]
  · rw [←mul_pow,Real.sqrt_sq (mul_pos hu0 hvp).le]
    exact ang

end Sphere.Proofs
