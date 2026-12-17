import SphereTasks.Part3
import SphereTasks.Part5

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/- Group and orbit classification and the coordinate change: GPT-6.2 Astra Ultra.
Differential witness approach: GPT-6.3 Astra Persistent, with fixes by GPT-6.2 Astra Ultra. -/
namespace Sphere.Proofs
open Sphere.Tasks
open Set Filter Topology
open scoped RealInnerProductSpace BigOperators
namespace M583Proof

private noncomputable def grad (u x : E) := u-⟪u,x⟫ • x

private def Star (X : Points 8) (i j : Fin 8) (u : E) : Prop :=
  i ≠ j ∧ ∀ r, ⟪X i,X r⟫ = ⟪X i,X j⟫ → 0 < ⟪grad u (X i),X r⟫

private def Different (X : Points 8) (i j k : Fin 8) : Prop :=
  ∀ r, ⟪X k,X r⟫ ≠ ⟪X i,X j⟫

private def Witness (X : Points 8) : Prop :=
  ∃ i j k l u v, Star X i j u ∧ Star X k l v ∧ Different X i j k ∧ Different X k l i

private lemma star_open (i j : Fin 8) (u : E) : IsOpen {X | Star X i j u} := by
  have e : {X | Star X i j u} = {X : Points 8 | i ≠ j} ∩
      ⋂ r, ({X | ⟪X i,X r⟫ ≠ ⟪X i,X j⟫} ∪ {X | 0 < ⟪grad u (X i),X r⟫}) := by
    ext X
    simp only [Star,mem_inter_iff,mem_iInter,mem_ofPred_eq,mem_union]
    exact and_congr_right fun _ => forall_congr' fun _ => imp_iff_not_or
  rw [e]
  apply IsOpen.inter
  · by_cases h : i = j <;> simp [h]
  exact isOpen_iInter_of_finite fun _ => (isOpen_ne_fun (by fun_prop) (by fun_prop)).union
    (isOpen_lt continuous_const (by unfold grad;fun_prop))

private lemma diff_open (i j k : Fin 8) : IsOpen {X | Different X i j k} := by
  simp only [Different,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_ne_fun (by fun_prop) (by fun_prop)

private lemma witness_open : IsOpen {X | Witness X} := by
  simp only [Witness,Set.ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun k =>
    isOpen_iUnion fun l => isOpen_iUnion fun u => isOpen_iUnion fun v =>
      (star_open i j u).inter ((star_open k l v).inter
        ((diff_open i j k).inter (diff_open k l i)))

private lemma witness_back {X : Points 8} (Q : O) (p : Equiv.Perm (Fin 8))
    (h : Witness (fun i => Q (X (p i)))) : Witness X := by
  let Y := fun i => Q (X (p i))
  have ip (i j) : ⟪Y i,Y j⟫ = ⟪X (p i),X (p j)⟫ := Q.inner_map_map _ _
  have back {i j u} (a : Star Y i j u) : Star X (p i) (p j) (Q.symm u) := by
    refine ⟨p.injective.ne a.1,?_⟩
    intro r hr
    obtain ⟨z,rfl⟩ := p.surjective r
    have t := a.2 z (by rw [ip,ip,hr])
    rw [← Q.inner_map_map (grad (Q.symm u) (X (p i))) (X (p z)),grad,map_sub,map_smul,
      ← Q.inner_map_map (Q.symm u) (X (p i)),Q.apply_symm_apply]
    exact t
  have backD {i j k} (a : Different Y i j k) : Different X (p i) (p j) (p k) := by
    intro r hr
    obtain ⟨z,rfl⟩ := p.surjective r
    exact a z (by rw [ip,ip,hr])
  obtain ⟨i,j,k,l,u,v,a,b,c,d⟩ := h
  exact ⟨p i,p j,p k,p l,Q.symm u,Q.symm v,back a,back b,backD c,backD d⟩

private noncomputable def move (X : Points 8) (i : Fin 8) (u : E) : Points 8 :=
  fun j => if i = j then grad u (X i) else 0

private lemma tangent {X : Points 8} (h : Configuration X) (i : Fin 8) (u : E) :
    Tangent X (move X i u) := by
  intro j
  by_cases eq : i = j
  · subst j
    simp only [move,ite_true,grad,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,h.2,one_pow,mul_one,real_inner_comm u (X i),sub_self]
  · simp [move,eq]

private lemma edge_pos {X : Points 8} {i j : Fin 8} {u : E} (h : Star X i j u) :
    0 < groupedD X (move X i u) ⟪X i,X j⟫ := by
  have nn (a b) (lt : a < b) (e : ⟪X a,X b⟫ = ⟪X i,X j⟫) :
      0 ≤ edgeD X (move X i u) a b := by
    by_cases ha : i = a
    · subst a
      simpa [edgeD,move,lt.ne] using (h.2 b e).le
    by_cases hb : i = b
    · subst b
      rw [real_inner_comm] at e
      simpa [edgeD,move,ha,real_inner_comm (X a)] using (h.2 a e).le
    simp [edgeD,move,ha,hb]
  unfold groupedD
  refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b hb =>
    nn a b (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2) ?_
  rcases lt_or_gt_of_ne h.1 with lt|lt
  · refine ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun b hb =>
      nn i b (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2)
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,rfl⟩,?_⟩⟩
    simpa [edgeD,move,lt.ne] using h.2 j rfl
  · refine ⟨j,Finset.mem_univ _,Finset.sum_pos' (fun b hb =>
      nn j b (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2)
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,real_inner_comm _ _⟩,?_⟩⟩
    simpa [edgeD,move,h.1,real_inner_comm (X j)] using h.2 j rfl

private lemma edge_zero {X : Points 8} {i j k : Fin 8} (d : Different X i j k) (u : E) :
    groupedD X (move X k u) ⟪X i,X j⟫ = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
  have e := (Finset.mem_filter.mp hb).2.2
  have na : k ≠ a := by rintro rfl;exact d _ e
  have nb : k ≠ b := by rintro rfl;rw [real_inner_comm] at e;exact d _ e
  simp [edgeD,move,na,nb]

private lemma rank {X : Points 8} (h : Configuration X) (w : Witness X) : EdgeRank X 2 := by
  obtain ⟨i,j,k,l,u,v,a,b,c,d⟩ := w
  let V : Fin 2 → Points 8 := ![move X i u,move X k v]
  refine ⟨V,?_,Fintype.linearIndependent_iff.mpr ?_⟩
  · intro r
    fin_cases r
    · exact tangent h i u
    · exact tangent h k v
  · intro w hw r
    rw [Fin.sum_univ_two] at hw
    fin_cases r
    · have t := congrFun hw ⟪X i,X j⟫
      change w 0*groupedD X (move X i u) ⟪X i,X j⟫ +
        w 1*groupedD X (move X k v) ⟪X i,X j⟫ = 0 at t
      rw [edge_zero c,mul_zero,add_zero] at t
      exact (mul_eq_zero.mp t).resolve_right (edge_pos a).ne'
    · have t := congrFun hw ⟪X k,X l⟫
      change w 0*groupedD X (move X i u) ⟪X k,X l⟫ +
        w 1*groupedD X (move X k v) ⟪X k,X l⟫ = 0 at t
      rw [edge_zero d,mul_zero,zero_add] at t
      exact (mul_eq_zero.mp t).resolve_right (edge_pos b).ne'

private lemma nearby {X : Points 8} (w : Witness X) :
    ∃ r : ℝ,0 < r ∧ ∀ Y : Points 8,Configuration Y → HasType Y D2d [4,4] →
      dist (shape Y) (shape X) < r → EdgeRank Y 2 := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp witness_open X w
  refine ⟨r,hr,?_⟩
  intro Y hy _ lt
  rw [dist_comm] at lt
  obtain ⟨Q,p,hp⟩ := (shape_dist_le_iff X Y dist_nonneg).mp le_rfl
  let Z : Points 8 := fun i => Q (Y (p i))
  have e : dist X Z ≤ dist (shape X) (shape Y) :=
    (dist_pi_le_iff dist_nonneg).mpr fun i => by rw [dist_eq_norm];exact hp i
  exact rank hy (witness_back Q p (sub (show Z ∈ Metric.ball X r by
    rw [Metric.mem_ball,dist_comm];exact e.trans_lt lt)))


private structure Geometry (q a b r s : ℝ) : Prop where
  qmin : 0.32 < q
  qmax : q < 1/3
  ap : 0 < a
  bp : 0 < b
  rp : 0 < r
  sp : 0 < s
  mul : a*b = q
  cross : r*s = 2*q
  ra : r^2 = 1-a^2
  sb : s^2 = 1-b^2
  A : 1/3 < a^2
  B : b^2 < 1/3
  top : a^2 < 0.6
  small : 2*b^2-1 < -(a^2)
  large : -(b^2) < 2*a^2-1

private lemma geometry {q a b : ℝ} (lo : 0.32 < q) (hi : q < 1/3) (ba : b ≤ a)
    (bp : 0 < b) (ab : a*b = q) (sum : a^2+b^2 = 1-3*q^2) :
    Geometry q a b (Real.sqrt (1-a^2)) (Real.sqrt (1-b^2)) := by
  have ap := bp.trans_le ba
  have A : 1/3 < a^2 := by nlinarith
  have prod : a^2*b^2 = q^2 := by rw [← mul_pow,ab]
  have b3 : b^2 < 3*q^2 := by
    linarith [mul_lt_mul_of_pos_right A (sq_pos_of_pos bp)]
  have B : b^2 < 1/3 := by nlinarith
  have top : a^2 < 0.6 := by
    have bot : 0.1 < b^2 := by
      have h : a^2 < 1 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right h (sq_pos_of_pos bp)]
    nlinarith
  have rp : 0 < Real.sqrt (1-a^2) := Real.sqrt_pos.2 (by linarith)
  have sp : 0 < Real.sqrt (1-b^2) := Real.sqrt_pos.2 (by linarith)
  have ra : Real.sqrt (1-a^2)^2 = 1-a^2 := Real.sq_sqrt (by linarith)
  have sb : Real.sqrt (1-b^2)^2 = 1-b^2 := Real.sq_sqrt (by linarith)
  refine ⟨lo,hi,ap,bp,rp,sp,ab,?_,ra,sb,A,B,top,by linarith,by nlinarith⟩
  have eq : (Real.sqrt (1-a^2)*Real.sqrt (1-b^2))^2 = (2*q)^2 := by
    rw [mul_pow,ra,sb]
    linarith
  nlinarith [mul_pos rp sp]

private def camp (r a : ℝ) : Set E :=
  {xyz r 0 a, xyz (-r) 0 a,xyz 0 r (-a),xyz 0 (-r) (-a)}

private def union8 (a b r s : ℝ) := camp r a ∪ camp s (-b)

private lemma ip (x y z X Y Z : ℝ) :
    ⟪xyz x y z,xyz X Y Z⟫ = X*x+Y*y+Z*z := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  rfl

private lemma campDot {r a : ℝ} {x y : E} (h : r^2 = 1-a^2)
    (hx : x ∈ camp r a) (hy : y ∈ camp r a) :
    ⟪x,y⟫ = 1 ∨ ⟪x,y⟫ = 2*a^2-1 ∨ ⟪x,y⟫ = -(a^2) := by
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    rw [ip] <;> first | (left;linarith) | (right;left;linarith) | (right;right;linarith)

variable {q a b r s : ℝ}

private lemma crossDot (h : Geometry q a b r s) {x y : E}
    (hx : x ∈ camp r a) (hy : y ∈ camp s (-b)) : ⟪x,y⟫ = q ∨ ⟪x,y⟫ = -3*q := by
  have e := h.mul
  have t := h.cross
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    rw [ip] <;> first | (left;linarith) | (right;linarith)


private lemma onlyA (h : Geometry q a b r s) {x y : E}
    (hx : x ∈ union8 a b r s) (hy : y ∈ union8 a b r s) (e : ⟪x,y⟫ = -(a^2)) :
    x ∈ camp r a := by
  rcases hx with hx|hx
  · exact hx
  rcases hy with hy|hy
  · rw [real_inner_comm] at e
    rcases crossDot h hy hx with t|t <;> linarith [h.qmin,h.A,h.top]
  · have sb : s^2 = 1-(-b)^2 := by rw [neg_sq];exact h.sb
    rcases campDot sb hx hy with t|t|t <;> linarith [h.A,h.B,h.small]

private lemma onlyB (h : Geometry q a b r s) {x y : E}
    (hx : x ∈ union8 a b r s) (hy : y ∈ union8 a b r s) (e : ⟪x,y⟫ = -(b^2)) :
    x ∈ camp s (-b) := by
  rcases hx with hx|hx
  · rcases hy with hy|hy
    · rcases campDot h.ra hx hy with t|t|t <;> linarith [h.A,h.B,h.large,sq_nonneg b]
    · rcases crossDot h hx hy with t|t <;> linarith [h.qmin,h.B,sq_nonneg b]
  · exact hx

private lemma separate (h : Geometry q a b r s) : Disjoint (camp r a) (camp s (-b)) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rcases crossDot h hx hy with t|t
  · rcases campDot h.ra hx hx with e|e|e
    · linarith [h.qmax]
    · linarith [h.qmin,h.top]
    · linarith [h.qmin,h.A]
  · rw [real_inner_self_eq_norm_sq] at t
    linarith [h.qmin,sq_nonneg ‖x‖]

private lemma witness {X : Points 8} (h : Geometry q a b r s)
    (eq : range X = union8 a b r s) : Witness X := by
  have mem (i) : X i ∈ union8 a b r s := eq ▸ (show X i ∈ range X from ⟨i,rfl⟩)
  obtain ⟨i,hi⟩ := (show xyz r 0 a ∈ range X from eq.symm ▸ Or.inl (Or.inl rfl))
  obtain ⟨j,hj⟩ := (show xyz 0 r (-a) ∈ range X from eq.symm ▸ Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨k,hk⟩ := (show xyz s 0 (-b) ∈ range X from eq.symm ▸ Or.inr (Or.inl rfl))
  obtain ⟨l,hl⟩ := (show xyz 0 s (-(-b)) ∈ range X from eq.symm ▸ Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have ij : ⟪X i,X j⟫ = -(a^2) := by rw [hi,hj,ip];ring
  have kl : ⟪X k,X l⟫ = -(b^2) := by rw [hk,hl,ip];ring
  have hi' : X i ∈ camp r a := by rw [hi];exact Or.inl rfl
  have hk' : X k ∈ camp s (-b) := by rw [hk];exact Or.inl rfl
  refine ⟨i,j,k,l,xyz 0 0 (-1),xyz 0 0 1,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · rintro rfl;rw [real_inner_self_eq_norm_sq] at ij;linarith [h.A,sq_nonneg ‖X i‖]
  · intro n e
    rw [ij] at e
    have hy := onlyA h (mem n) (mem i) ((real_inner_comm _ _).trans e)
    rw [grad,inner_sub_left,real_inner_smul_left,e,hi]
    rw [hi] at e
    have p := mul_pos h.ap (show 0 < 1-a^2 by linarith [h.top])
    rcases hy with hy|hy|hy|hy <;> rw [hy,ip] at e <;> rw [hy] <;> simp only [ip] <;>
      linarith [h.ra,h.A]
  · rintro rfl;rw [real_inner_self_eq_norm_sq] at kl
    linarith [sq_pos_of_pos h.bp,sq_nonneg ‖X k‖]
  · intro n e
    rw [kl] at e
    have hy := onlyB h (mem n) (mem k) ((real_inner_comm _ _).trans e)
    rw [grad,inner_sub_left,real_inner_smul_left,e,hk]
    rw [hk] at e
    have p := mul_pos h.bp (show 0 < 1-b^2 by linarith [h.B])
    rcases hy with hy|hy|hy|hy <;> rw [hy,ip] at e <;> rw [hy] <;> simp only [ip] <;>
      linarith [h.sb,h.B,sq_nonneg b]
  · intro n e
    exact Set.disjoint_left.mp (separate h) (onlyA h (mem k) (mem n) (e.trans ij)) hk'
  · intro n e
    exact Set.disjoint_left.mp (separate h) hi' (onlyB h (mem i) (mem n) (e.trans kl))


private lemma norm_ip (x : E) : x 0^2+x 1^2+x 2^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,sq]

private noncomputable def orth (g : E → E) (add : ∀ x y, g (x+y) = g x+g y)
    (sm : ∀ (t : ℝ) x, g (t • x) = t • g x) (norm : ∀ x, ‖g x‖^2 = ‖x‖^2) : O :=
  let L : E →ₗ[ℝ] E := { toFun := g, map_add' := add, map_smul' := sm }
  let M : E →ₗᵢ[ℝ] E := ⟨L,fun x => by
    change ‖g x‖ = ‖x‖
    nlinarith [norm x,norm_nonneg (g x),norm_nonneg x]⟩
  M.toLinearIsometryEquiv rfl

private noncomputable def straight (u v : ℝ) (x : E) := xyz (u*x 0) (v*x 1) (x 2)
private noncomputable def swapped (u v : ℝ) (x : E) := xyz (u*x 1) (v*x 0) (-x 2)

private lemma sq_sign {u : ℝ} (h : Sign u) : u^2 = 1 := by
  rcases h with rfl|rfl <;> norm_num

private lemma straight_orth {u v : ℝ} (hu : Sign u) (hv : Sign v) :
    ∃ Q : O,(Q : E → E) = straight u v := by
  refine ⟨orth (straight u v) ?_ ?_ ?_,rfl⟩
  · intro x y
    ext i; fin_cases i <;> simp [straight,xyz] <;> ring
  · intro t x
    ext i; fin_cases i <;> simp [straight,xyz] <;> ring
  · intro x
    rw [← norm_ip,← norm_ip]
    change (u*x 0)^2+(v*x 1)^2+x 2^2 = _
    rw [mul_pow,mul_pow,sq_sign hu,sq_sign hv,one_mul,one_mul]

private lemma swapped_orth {u v : ℝ} (hu : Sign u) (hv : Sign v) :
    ∃ Q : O,(Q : E → E) = swapped u v := by
  refine ⟨orth (swapped u v) ?_ ?_ ?_,rfl⟩
  · intro x y
    ext i; fin_cases i <;> simp [swapped,xyz] <;> ring
  · intro t x
    ext i; fin_cases i <;> simp [swapped,xyz] <;> ring
  · intro x
    rw [← norm_ip,← norm_ip]
    change (u*x 1)^2+(v*x 0)^2+(-x 2)^2 = _
    rw [mul_pow,mul_pow,sq_sign hu,sq_sign hv,one_mul,one_mul,neg_sq,add_comm (x 1^2)]

private lemma turns (t : ℝ) :
    turn ((0:Fin 4).val * (Real.pi/2)) t ((-1)^(0:Fin 4).val) = straight 1 t ∧
    turn ((1:Fin 4).val * (Real.pi/2)) t ((-1)^(1:Fin 4).val) = swapped (-t) 1 ∧
    turn ((2:Fin 4).val * (Real.pi/2)) t ((-1)^(2:Fin 4).val) = straight (-1) (-t) ∧
    turn ((3:Fin 4).val * (Real.pi/2)) t ((-1)^(3:Fin 4).val) = swapped t (-1) := by
  have c : Real.cos (3*(Real.pi/2)) = 0 := by
    rw [show 3*(Real.pi/2) = Real.pi/2 + Real.pi by ring,
      Real.cos_add_pi,Real.cos_pi_div_two,neg_zero]
  have s : Real.sin (3*(Real.pi/2)) = -1 := by
    rw [show 3*(Real.pi/2) = Real.pi/2 + Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two]
  refine ⟨?_,?_,?_,?_⟩ <;> funext x <;>
    norm_num [turn,straight,swapped,c,s,show 2*(Real.pi/2) = Real.pi by ring]

private lemma axes {g : E → E} : g ∈ D2d ↔
    ∃ u v, Sign u ∧ Sign v ∧ (g = straight u v ∨ g = swapped u v) := by
  have N (t) (h : Sign t) : Sign (-t) := by rcases h with rfl|rfl <;> norm_num [Sign]
  constructor
  · rintro ⟨j,t,ht,rfl⟩
    obtain ⟨a,b,c,d⟩ := turns t
    fin_cases j
    · exact ⟨1,t,Or.inl rfl,ht,Or.inl a⟩
    · exact ⟨-t,1,N _ ht,Or.inl rfl,Or.inr b⟩
    · exact ⟨-1,-t,Or.inr rfl,N _ ht,Or.inl c⟩
    · exact ⟨t,-1,ht,Or.inr rfl,Or.inr d⟩
  · rintro ⟨u,v,hu,hv,rfl|rfl⟩
    · rcases hu with rfl|rfl
      · exact ⟨0,v,hv,(turns v).1.symm⟩
      · exact ⟨2,-v,N _ hv,by simpa using (turns (-v)).2.2.1.symm⟩
    · rcases hv with rfl|rfl
      · exact ⟨1,-u,N _ hu,by simpa using (turns (-u)).2.1.symm⟩
      · exact ⟨3,u,hu,(turns u).2.2.2.symm⟩

private lemma axes_camp {g : E → E} (d : g ∈ D2d) (r a : ℝ) :
    g '' camp r a = camp r a := by
  obtain ⟨u,v,hu,hv,e⟩ := axes.mp d
  rcases e with rfl|rfl <;> rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    ext x <;> simp [camp,straight,swapped,xyz,or_comm,or_left_comm,or_assoc]

private lemma group_sub {X : Points 8} (eq : range X = union8 a b r s) :
    D2d ⊆ FullGroup X := by
  intro g hg
  refine ⟨?_,?_⟩
  · obtain ⟨u,v,hu,hv,rfl|rfl⟩ := axes.mp hg
    · exact straight_orth hu hv
    · exact swapped_orth hu hv
  · rw [Preserves,eq,union8,image_union,axes_camp hg,axes_camp hg]

-- Group upper bound drafted by GPT-6.2 Astra Ultra.
private lemma frame_ext (U V : O) {a r : ℝ} (ha : a ≠ 0) (hr : r ≠ 0)
    (e0 : U (xyz r 0 a) = V (xyz r 0 a))
    (e1 : U (xyz (-r) 0 a) = V (xyz (-r) 0 a))
    (e2 : U (xyz 0 r (-a)) = V (xyz 0 r (-a))) : (U : E → E) = V := by
  funext x
  let c := x 1/r
  let i := (x 2/a+c+x 0/r)/2
  let j := (x 2/a+c-x 0/r)/2
  have rep : x = (i • xyz r 0 a + j • xyz (-r) 0 a) + c • xyz 0 r (-a) := by
    ext k
    fin_cases k <;> simp [i,j,c,xyz] <;> field_simp [ha,hr] <;> ring
  rw [rep]
  simp only [map_add,map_smul,e0,e1,e2]

private lemma group_eq {X : Points 8} (h : Geometry q a b r s)
    (eq : range X = union8 a b r s) : FullGroup X = D2d := by
  refine Set.Subset.antisymm ?_ (group_sub eq)
  rintro g ⟨⟨U,rfl⟩,pres⟩
  change U '' range X = range X at pres
  rw [eq] at pres
  have image_mem {x : E} (hx : x ∈ union8 a b r s) : U x ∈ union8 a b r s := by
    rw [←pres]
    exact mem_image_of_mem U hx
  let P := xyz r 0 a
  let N := xyz (-r) 0 a
  let T := xyz 0 r (-a)
  have hmP : P ∈ union8 a b r s := Or.inl (Or.inl rfl)
  have hmN : N ∈ union8 a b r s := Or.inl (Or.inr (Or.inl rfl))
  have hmT : T ∈ union8 a b r s := Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  have dPT : ⟪U P,U T⟫ = -(a^2) := by rw [U.inner_map_map];dsimp [P,T];rw [ip];ring
  have dNT : ⟪U N,U T⟫ = -(a^2) := by rw [U.inner_map_map];dsimp [N,T];rw [ip];ring
  have dPN : ⟪U P,U N⟫ = 2*a^2-1 := by rw [U.inner_map_map];dsimp [P,N];rw [ip];linarith [h.ra]
  have m0 := onlyA h (image_mem hmP) (image_mem hmT) dPT
  have m1 := onlyA h (image_mem hmN) (image_mem hmT) dNT
  have m2 := onlyA h (image_mem hmT) (image_mem hmP) ((real_inner_comm _ _).trans dPT)
  have pass (F : E → E) (hf : F ∈ D2d) (uf : ∃ V : O, (V : E → E) = F)
      (c0 : U P = F P) (c1 : U N = F N) (c2 : U T = F T) : (U:E → E) ∈ D2d := by
    obtain ⟨V,rfl⟩ := uf
    rw [frame_ext U V h.ap.ne' h.rp.ne' c0 c1 c2]
    exact hf
  have L (u v : ℝ) (hu : Sign u) (hv : Sign v) :=
    pass (straight u v) (axes.mpr ⟨u,v,hu,hv,Or.inl rfl⟩) (straight_orth hu hv)
  have S (u v : ℝ) (hu : Sign u) (hv : Sign v) :=
    pass (swapped u v) (axes.mpr ⟨u,v,hu,hv,Or.inr rfl⟩) (swapped_orth hu hv)
  rcases m0 with h0|h0|h0|h0 <;> rcases m1 with h1|h1|h1|h1 <;> rcases m2 with h2|h2|h2|h2
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h2,ip] at dPT; linarith [h.ra,h.A]
  · exfalso; rw [h0,h2,ip] at dPT; linarith [h.ra,h.A]
  · apply L (1) (1) (by norm_num [Sign]) (by norm_num [Sign]) <;>
      first | simpa [P,N,T,straight,swapped,xyz] using h0 | simpa [P,N,T,straight,swapped,xyz] using h1 | simpa [P,N,T,straight,swapped,xyz] using h2
  · apply L (1) (-1) (by norm_num [Sign]) (by norm_num [Sign]) <;>
      first | simpa [P,N,T,straight,swapped,xyz] using h0 | simpa [P,N,T,straight,swapped,xyz] using h1 | simpa [P,N,T,straight,swapped,xyz] using h2
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h2,ip] at dPT; linarith [h.ra,h.A]
  · exfalso; rw [h0,h2,ip] at dPT; linarith [h.ra,h.A]
  · apply L (-1) (1) (by norm_num [Sign]) (by norm_num [Sign]) <;>
      first | simpa [P,N,T,straight,swapped,xyz] using h0 | simpa [P,N,T,straight,swapped,xyz] using h1 | simpa [P,N,T,straight,swapped,xyz] using h2
  · apply L (-1) (-1) (by norm_num [Sign]) (by norm_num [Sign]) <;>
      first | simpa [P,N,T,straight,swapped,xyz] using h0 | simpa [P,N,T,straight,swapped,xyz] using h1 | simpa [P,N,T,straight,swapped,xyz] using h2
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · apply S (1) (1) (by norm_num [Sign]) (by norm_num [Sign]) <;>
      first | simpa [P,N,T,straight,swapped,xyz] using h0 | simpa [P,N,T,straight,swapped,xyz] using h1 | simpa [P,N,T,straight,swapped,xyz] using h2
  · apply S (-1) (1) (by norm_num [Sign]) (by norm_num [Sign]) <;>
      first | simpa [P,N,T,straight,swapped,xyz] using h0 | simpa [P,N,T,straight,swapped,xyz] using h1 | simpa [P,N,T,straight,swapped,xyz] using h2
  · exfalso; rw [h0,h2,ip] at dPT; linarith [h.ra,h.A]
  · exfalso; rw [h0,h2,ip] at dPT; linarith [h.ra,h.A]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · apply S (1) (-1) (by norm_num [Sign]) (by norm_num [Sign]) <;>
      first | simpa [P,N,T,straight,swapped,xyz] using h0 | simpa [P,N,T,straight,swapped,xyz] using h1 | simpa [P,N,T,straight,swapped,xyz] using h2
  · apply S (-1) (-1) (by norm_num [Sign]) (by norm_num [Sign]) <;>
      first | simpa [P,N,T,straight,swapped,xyz] using h0 | simpa [P,N,T,straight,swapped,xyz] using h1 | simpa [P,N,T,straight,swapped,xyz] using h2
  · exfalso; rw [h0,h2,ip] at dPT; linarith [h.ra,h.A]
  · exfalso; rw [h0,h2,ip] at dPT; linarith [h.ra,h.A]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
  · exfalso; rw [h0,h1,ip] at dPN; linarith [h.ra,h.A,h.top]
private lemma rotateRange {n : ℕ} (X : Points n) (Q : O) :
    range (fun i => Q (X i)) = Q '' range X := by
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨X i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

private lemma preserveConj {n : ℕ} (X : Points n) (Q U : O) (h : Preserves X U) :
    Preserves (fun i => Q (X i)) (Q.symm.trans (U.trans Q)) := by
  unfold Preserves at h ⊢
  rw [rotateRange,Set.image_image]
  have e : (Q.symm.trans (U.trans Q) : E → E) ∘ Q = Q ∘ U := by
    funext x
    change Q (U (Q.symm (Q x))) = Q (U x)
    rw [Q.symm_apply_apply]
  change ((Q.symm.trans (U.trans Q) : E → E) ∘ Q) '' range X = _
  rw [e,Set.image_comp _ _ _,h]

private lemma orbitConj {n : ℕ} (X : Points n) (Q : O) (p : E) :
    orbit (FullGroup (fun i => Q (X i))) (Q p) = Q '' orbit (FullGroup X) p := by
  ext y
  constructor
  · rintro ⟨g,⟨⟨U,rfl⟩,pres⟩,rfl⟩
    let V : O := Q.trans (U.trans Q.symm)
    have hV : Preserves X V := by
      have h := preserveConj (fun i => Q (X i)) Q.symm U pres
      simpa [V] using h
    exact ⟨V p,⟨V,⟨⟨V,rfl⟩,hV⟩,rfl⟩,Q.apply_symm_apply _⟩
  · rintro ⟨_,⟨g,⟨⟨U,rfl⟩,pres⟩,rfl⟩,rfl⟩
    let V : O := Q.symm.trans (U.trans Q)
    refine ⟨V,⟨⟨V,rfl⟩,preserveConj X Q U pres⟩,?_⟩
    change Q (U (Q.symm (Q p))) = Q (U p)
    rw [Q.symm_apply_apply]

private lemma rotateOrbits {n : ℕ} (X : Points n) (Q : O) (L : List ℕ)
    (h : OrbitSizes (fun i => Q (X i)) (FullGroup (fun i => Q (X i))) L) :
    OrbitSizes X (FullGroup X) L := by
  obtain ⟨p,card,cov⟩ := h
  let p' := fun i => Q.symm (p i)
  have e (i) : Q (p' i) = p i := Q.apply_symm_apply _
  refine ⟨p',fun i => ⟨?_,?_⟩,?_⟩
  · obtain ⟨j,hj⟩ := (card i).1
    exact ⟨j,Q.injective (hj.trans (e i).symm)⟩
  · have h := (card i).2
    rwa [← e i,orbitConj,Set.ncard_image_of_injective _ Q.injective] at h
  · rintro _ ⟨j,rfl⟩
    apply (existsUnique_congr _).mp (cov (Q (X j)) ⟨j,rfl⟩)
    intro i
    rw [← e i,orbitConj]
    exact ⟨fun ⟨_,hz,eq⟩ => Q.injective eq ▸ hz,fun hz => ⟨_,hz,rfl⟩⟩

private lemma xyz_inj {x y z X Y Z : ℝ} :
    xyz x y z = xyz X Y Z ↔ x = X ∧ y = Y ∧ z = Z := by
  constructor
  · intro e
    exact ⟨congrArg (fun p : E => p 0) e,congrArg (fun p : E => p 1) e,
      congrArg (fun p : E => p 2) e⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private def campPts (r a : ℝ) : Points 4 :=
  ![xyz r 0 a,xyz (-r) 0 a,xyz 0 r (-a),xyz 0 (-r) (-a)]

private lemma campRange (r a : ℝ) : range (campPts r a) = camp r a := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [campPts,camp]
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

private lemma campCard {r a : ℝ} (hr : 0 < r) : (camp r a).ncard = 4 := by
  have hinj : Function.Injective (campPts r a) := by
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      change xyz r 0 a = xyz (-r) 0 a at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · exfalso
      change xyz r 0 a = xyz 0 r (-a) at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · exfalso
      change xyz r 0 a = xyz 0 (-r) (-a) at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · exfalso
      change xyz (-r) 0 a = xyz r 0 a at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · rfl
    · exfalso
      change xyz (-r) 0 a = xyz 0 r (-a) at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · exfalso
      change xyz (-r) 0 a = xyz 0 (-r) (-a) at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · exfalso
      change xyz 0 r (-a) = xyz r 0 a at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · exfalso
      change xyz 0 r (-a) = xyz (-r) 0 a at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · rfl
    · exfalso
      change xyz 0 r (-a) = xyz 0 (-r) (-a) at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · exfalso
      change xyz 0 (-r) (-a) = xyz r 0 a at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · exfalso
      change xyz 0 (-r) (-a) = xyz (-r) 0 a at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · exfalso
      change xyz 0 (-r) (-a) = xyz 0 r (-a) at e
      obtain ⟨ex,ey,ez⟩ := xyz_inj.mp e
      linarith
    · rfl
  rw [← campRange,Set.ncard_range_of_injective hinj]
  simp

private lemma campOrbit (r a : ℝ) : orbit D2d (xyz r 0 a) = camp r a := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    rw [← axes_camp hg r a]
    exact ⟨_,Or.inl rfl,rfl⟩
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨straight 1 1, axes.mpr ⟨1,1,Or.inl rfl,Or.inl rfl,Or.inl rfl⟩,
        by simp [straight,xyz]⟩
    · exact ⟨straight (-1) 1, axes.mpr ⟨-1,1,Or.inr rfl,Or.inl rfl,Or.inl rfl⟩,
        by simp [straight,xyz]⟩
    · exact ⟨swapped 1 1, axes.mpr ⟨1,1,Or.inl rfl,Or.inl rfl,Or.inr rfl⟩,
        by simp [swapped,xyz]⟩
    · exact ⟨swapped 1 (-1), axes.mpr ⟨1,-1,Or.inl rfl,Or.inr rfl,Or.inr rfl⟩,
        by simp [swapped,xyz]⟩

private lemma orbits {Z : Points 8} (h : Geometry q a b r s)
    (eq : range Z = union8 a b r s) : OrbitSizes Z (FullGroup Z) [4,4] := by
  rw [group_eq h eq]
  let p : Fin 2 → E := ![xyz r 0 a,xyz s 0 (-b)]
  refine ⟨p,?_,?_⟩
  · intro i
    fin_cases i
    · refine ⟨eq.symm ▸ Or.inl (Or.inl rfl),?_⟩
      change (orbit D2d (xyz r 0 a)).ncard = 4
      rw [campOrbit,campCard h.rp]
    · refine ⟨eq.symm ▸ Or.inr (Or.inl rfl),?_⟩
      change (orbit D2d (xyz s 0 (-b))).ncard = 4
      rw [campOrbit,campCard h.sp]
  · intro x hx
    rw [eq] at hx
    have e0 : x ∈ orbit D2d (p 0) ↔ x ∈ camp r a := by
      change x ∈ orbit D2d (xyz r 0 a) ↔ _
      rw [campOrbit]
    have e1 : x ∈ orbit D2d (p 1) ↔ x ∈ camp s (-b) := by
      change x ∈ orbit D2d (xyz s 0 (-b)) ↔ _
      rw [campOrbit]
    rcases hx with hx|hx
    · refine ⟨0,e0.mpr hx,?_⟩
      intro i hi
      fin_cases i
      · rfl
      exact False.elim (Set.disjoint_left.mp (separate h) hx (e1.mp hi))
    · refine ⟨1,e1.mpr hx,?_⟩
      intro i hi
      fin_cases i
      · exact False.elim (Set.disjoint_left.mp (separate h) (e0.mp hi) hx)
      rfl

private def quad (d a t : ℝ) : Points 4 :=
  ![xyz d d (t*a),xyz (-d) (-d) (t*a),xyz d (-d) (-(t*a)),xyz (-d) d (-(t*a))]

private lemma quadRange {a t : ℝ} (ha : 0 ≤ a) (ht : Sign t) :
    range (quad (Real.sqrt ((1-a^2)/2)) a t) =
      signedGroup ![(1-a^2)/2,(1-a^2)/2,a^2] t := by
  let d := Real.sqrt ((1-a^2)/2)
  have hneg : Sign (-t) := by
    rcases ht with h|h <;> simp [Sign,h]
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · refine ⟨![1,1,t],?_,?_,?_⟩
      · intro j
        fin_cases j <;> first | exact ht | norm_num [Sign]
      · norm_num [Fin.prod_univ_three]
      · intro j
        fin_cases j <;> simp [quad,xyz,Real.sqrt_sq ha]
    · refine ⟨![-1,-1,t],?_,?_,?_⟩
      · intro j
        fin_cases j <;> first | exact ht | norm_num [Sign]
      · norm_num [Fin.prod_univ_three]
      · intro j
        fin_cases j <;> simp [quad,xyz,Real.sqrt_sq ha]
    · refine ⟨![1,-1,-t],?_,?_,?_⟩
      · intro j
        fin_cases j <;> first | exact hneg | norm_num [Sign]
      · norm_num [Fin.prod_univ_three]
      · intro j
        fin_cases j <;> simp [quad,xyz,Real.sqrt_sq ha]
    · refine ⟨![-1,1,-t],?_,?_,?_⟩
      · intro j
        fin_cases j <;> first | exact hneg | norm_num [Sign]
      · norm_num [Fin.prod_univ_three]
      · intro j
        fin_cases j <;> simp [quad,xyz,Real.sqrt_sq ha]
  · rintro ⟨e,he,hprod,hp⟩
    rw [Fin.prod_univ_three] at hprod
    have h0 : p 0 = e 0*d := hp 0
    have h1 : p 1 = e 1*d := hp 1
    have h2 : p 2 = e 2*Real.sqrt (a^2) := hp 2
    rw [Real.sqrt_sq ha] at h2
    rcases he 0 with e0|e0 <;> rcases he 1 with e1|e1
    · refine ⟨0,?_⟩
      have e2 : e 2 = t := by simpa [e0,e1] using hprod
      ext j; fin_cases j <;> simp [quad,xyz,h0,h1,h2,e0,e1,e2,d]
    · refine ⟨2,?_⟩
      have e2 : e 2 = -t := by simp [e0,e1] at hprod; linarith
      ext j; fin_cases j <;> simp [quad,xyz,h0,h1,h2,e0,e1,e2,d]
    · refine ⟨3,?_⟩
      have e2 : e 2 = -t := by simp [e0,e1] at hprod; linarith
      ext j; fin_cases j <;> simp [quad,xyz,h0,h1,h2,e0,e1,e2,d]
    · refine ⟨1,?_⟩
      have e2 : e 2 = t := by norm_num [e0,e1] at hprod;exact hprod
      ext j; fin_cases j <;> simp [quad,xyz,h0,h1,h2,e0,e1,e2,d]

private noncomputable def diagAction (x : E) : E :=
  xyz ((Real.sqrt 2/2)*(x 0+x 1)) ((Real.sqrt 2/2)*(x 0-x 1)) (x 2)

private noncomputable def diagIso : O :=
  orth diagAction
    (by intro x y; ext j; fin_cases j <;> simp [diagAction,xyz] <;> ring)
    (by intro k x; ext j; fin_cases j <;> simp [diagAction,xyz] <;> ring)
    (by
      intro x
      rw [← norm_ip,← norm_ip]
      change ((Real.sqrt 2/2)*(x 0+x 1))^2 +
        ((Real.sqrt 2/2)*(x 0-x 1))^2+(x 2)^2 = _
      rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring)

private lemma diagImage {a t : ℝ} (ha : 0 ≤ a) (_h : a^2 ≤ 1) (ht : Sign t) :
    diagIso '' signedGroup ![(1-a^2)/2,(1-a^2)/2,a^2] t =
      camp (Real.sqrt (1-a^2)) (t*a) := by
  let d := Real.sqrt ((1-a^2)/2)
  let r := Real.sqrt (1-a^2)
  have dr : Real.sqrt 2 * d = r := by
    dsimp [d,r]
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),show 2*((1-a^2)/2)=1-a^2 by ring]
  have point (i) : diagIso (quad d a t i) = campPts r (t*a) i := by
    fin_cases i
    · change xyz ((Real.sqrt 2/2)*(d+d)) ((Real.sqrt 2/2)*(d-d)) (t*a) = xyz r 0 (t*a)
      congr 1 <;> (try rw [← dr]) <;> ring
    · change xyz ((Real.sqrt 2/2)*(-d + -d)) ((Real.sqrt 2/2)*(-d - -d)) (t*a) = xyz (-r) 0 (t*a)
      congr 1 <;> (try rw [← dr]) <;> ring
    · change xyz ((Real.sqrt 2/2)*(d + -d)) ((Real.sqrt 2/2)*(d - -d)) (-(t*a)) = xyz 0 r (-(t*a))
      congr 1 <;> (try rw [← dr]) <;> ring
    · change xyz ((Real.sqrt 2/2)*(-d + d)) ((Real.sqrt 2/2)*(-d-d)) (-(t*a)) = xyz 0 (-r) (-(t*a))
      congr 1 <;> (try rw [← dr]) <;> ring
  rw [← quadRange ha ht,← campRange]
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(point i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,point i⟩

private lemma finish {Z : Points 8} {q : ℝ} (lo : 0.32 < q) (hi : q < 1/3)
    (hz : AsZ Z q) : HasType Z D2d [4,4] ∧
      ∃ r : ℝ, 0 < r ∧ ∀ X : Points 8, Configuration X → HasType X D2d [4,4] →
        dist (shape X) (shape Z) < r → EdgeRank X 2 := by
  obtain ⟨Q,a,b,ba,bp,ab,sum,eq⟩ := hz
  have h := geometry lo hi ba bp ab sum
  let R := Q.trans diagIso
  have eq' : range (fun i => R (Z i)) =
      union8 a b (Real.sqrt (1-a^2)) (Real.sqrt (1-b^2)) := by
    change range (fun i => diagIso (Q (Z i))) = _
    rw [rotateRange,eq,Set.image_union]
    rw [diagImage h.ap.le (by linarith [h.top]) (Or.inl rfl),
      diagImage h.bp.le (by linarith [h.B]) (Or.inr rfl)]
    simp [union8]
  have w : Witness Z := witness_back R (Equiv.refl _) (witness h eq')
  exact ⟨⟨⟨R,group_eq h eq'⟩,rotateOrbits Z R [4,4] (orbits h eq')⟩,nearby w⟩

end M583Proof

theorem verifiedM583 (hM351 : M351) (hM501 : M501) : M583 := by
  have ha : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1/100 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/100))
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [ha,hp] with ε a b
  intro Z hz
  exact M583Proof.finish (by linarith) (by linarith) hz

end Sphere.Proofs
