import SphereTasks.Part1B
import SphereTasks.Part3
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NthRewrite

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M349Proof

open Real

variable {X : Points 8} {u : E} {q : ℝ}

private lemma ip (x y : E) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma cap (bound : MaxLe X q) {x y : E}
    (hx : x ∈ Set.range X) (hy : y ∈ Set.range X) (ne : x ≠ y) : ⟪x,y⟫ ≤ q := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  rcases lt_or_gt_of_ne (show i ≠ j by rintro rfl;exact ne rfl) with h | h
  · exact bound _ _ h
  · rw [real_inner_comm]
    exact bound _ _ h

private lemma unit (h : Configuration X) {x : E} (hx : x ∈ Set.range X) : ⟪x,x⟫ = 1 := by
  obtain ⟨i,rfl⟩ := hx
  rw [real_inner_self_eq_norm_sq,h.2, one_pow]

private lemma flip (m : Mirror X u) (x : E) : ⟪reflection u x,u⟫ = -⟪x,u⟫ := by
  rw [reflection,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,m.1]
  ring

private lemma invol (m : Mirror X u) : Function.Involutive (reflection u) := by
  intro x
  rw [reflection,flip m,reflection]
  module

private lemma stay (m : Mirror X u) {x : E} (hx : x ∈ Set.range X) :
    reflection u x ∈ Set.range X := by
  rw [← m.2]
  exact ⟨x,hx,rfl⟩

/-- Count the two open half-spaces and sum squared projections in the
    same reflection orbits. We work with points, not their labels. -/
private lemma orbits (h : Configuration X) (m : Mirror X u) :
    ∃ P : Finset E, (∀ x, x ∈ P ↔ x ∈ Set.range X ∧ 0 < ⟪x,u⟫) ∧
      2*P.card + (fixed X u).ncard = 8 ∧
      (∑ i, ⟪X i,u⟫^2) = 2*∑ x ∈ P, ⟪x,u⟫^2 := by
  classical
  let S := Finset.univ.image X
  let P := S.filter fun x => 0 < ⟪x,u⟫
  let N := S.filter fun x => ⟪x,u⟫ < 0
  let Z := S.filter fun x => ⟪x,u⟫ = 0
  have mem (x) : x ∈ S ↔ x ∈ Set.range X := by simp [S,Set.mem_range]
  have pos (x) : x ∈ P ↔ x ∈ Set.range X ∧ 0 < ⟪x,u⟫ := by simp only [P,Finset.mem_filter,mem]
  have neg (x) : x ∈ N ↔ x ∈ Set.range X ∧ ⟪x,u⟫ < 0 := by simp only [N,Finset.mem_filter,mem]
  have zero : fixed X u = ↑Z := by
    ext x
    simp only [fixed,Set.mem_ofPred_eq,Finset.mem_coe,Z,Finset.mem_filter,mem]
    refine and_congr_right fun _ => ⟨fun he => ?_,fun he => ?_⟩
    · have e := flip m x
      rw [he] at e
      linarith
    · rw [reflection,he,mul_zero,zero_smul,sub_zero]
  have double (f : E → ℝ) (hf : ∀ x, f (reflection u x) = f x) :
      ∑ x ∈ S, f x = 2*(∑ x ∈ P, f x) + ∑ x ∈ Z, f x := by
    have same : ∑ x ∈ N, f x = ∑ x ∈ P, f x := by
      apply Finset.sum_bij (fun x _ => reflection u x)
      · intro x hx
        obtain ⟨a,b⟩ := (neg x).mp hx
        exact (pos _).mpr ⟨stay m a,by rw [flip m];exact neg_pos.mpr b⟩
      · exact fun _ _ _ _ e => (invol m).injective e
      · intro x hx
        obtain ⟨a,b⟩ := (pos x).mp hx
        exact ⟨reflection u x,(neg _).mpr ⟨stay m a,by rw [flip m];exact neg_neg_of_pos b⟩,
          invol m x⟩
      · exact fun x _ => (hf x).symm
    rw [two_mul]
    nth_rw 1 [← same]
    unfold P N Z
    rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases lt_trichotomy ⟪x,u⟫ 0 with b|b|b
    · simp [b,b.not_gt,b.ne]
    · simp [b]
    · simp [b,b.not_gt,b.ne']
  refine ⟨P,pos,?_,?_⟩
  · rw [zero,Set.ncard_coe_finset]
    have num := double (fun _ => 1) (fun _ => rfl)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,
      show S.card = 8 from by rw [Finset.card_image_of_injective _ h.1,
        Finset.card_univ,Fintype.card_fin]] at num
    exact_mod_cast num.symm
  · have z : ∑ x ∈ Z, ⟪x,u⟫^2 = 0 := Finset.sum_eq_zero fun x hx => by
      rw [(Finset.mem_filter.mp hx).2];norm_num
    rw [← Finset.sum_image h.1.injOn (f := fun x => ⟪x,u⟫^2)]
    exact (double (fun x => ⟪x,u⟫^2) (fun x => by rw [flip m,neg_sq])).trans
      (by rw [z,add_zero])


private lemma trace_bound (hM122 : M122) (h : Configuration X) (m : Mirror X u) :
    20/3 + 3/4*((∑ i, ⟪X i,u⟫^2) - 8/3)^2 ≤ moment X 2 := by
  let e := xyz 0 0 1
  have eq : ‖u‖ = ‖e‖ := by
    rw [m.1]
    have g : ‖e‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,ip]
      change (0:ℝ)*0+0*0+1*1 = 1
      norm_num
    nlinarith [norm_nonneg e]
  let Q : O := (Submodule.span ℝ ({u-e} : Set E))ᗮ.reflection
  have qe : Q u = e := Submodule.reflection_sub eq
  let Y : Points 8 := Q ∘ X
  have un : UnitPoints Y := fun i => (Q.norm_map _).trans (h.2 _)
  have z (i) : ⟪X i,u⟫ = Y i 2 := by
    rw [← Q.inner_map_map,qe,ip]
    change Y i 0*0+Y i 1*0+Y i 2*1 = _
    ring
  have same : moment X 2 = moment Y 2 := by
    unfold moment Energy dot
    simp only [Y,Function.comp_apply,Q.inner_map_map]
  let D (a : Fin 3) := (∑ i, Y i a * Y i a) - 8/3
  have trace : D 0 + D 1 + D 2 = 0 := by
    have eqn (i) : Y i 0*Y i 0+Y i 1*Y i 1+Y i 2*Y i 2 = 1 := by
      rw [← ip,real_inner_self_eq_norm_sq,un i,one_pow]
    have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eqn i)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one] at total
    unfold D
    norm_num at total
    linarith
  have diag : D 0^2 + D 1^2 + D 2^2 ≤ frameError Y := by
    rw [← Fin.sum_univ_three (fun a => D a^2)]
    refine Finset.sum_le_sum fun a _ => ?_
    have le := Finset.single_le_sum (s := Finset.univ)
      (f := fun b : Fin 3 =>
        ((∑ i, Y i a*Y i b)-(if a = b then ((8:ℕ):ℝ)/3 else 0))^2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
    simpa only [D,ite_true,Nat.cast_ofNat] using le
  rw [same,(hM122 8 Y un).2]
  simp only [z, sq (Y _ _),Nat.cast_ofNat]
  change 20/3 + 3/4*D 2^2 ≤ _
  rw [show D 2 = -D 0-D 1 from by linarith] at *
  nlinarith [sq_nonneg (D 0-D 1)]

private lemma two_projection (h : Configuration X) (bound : MaxLe X q) (m : Mirror X u)
    (hq : 0 ≤ q) {x y : E}
    (hx : x ∈ Set.range X ∧ 0 < ⟪x,u⟫) (hy : y ∈ Set.range X ∧ 0 < ⟪y,u⟫)
    (ne : x ≠ y) : ⟪x,u⟫^2 + ⟪y,u⟫^2 ≤ 1+q := by
  let a := ⟪x,u⟫
  let b := ⟪y,u⟫
  let v := a • x + b • y
  have xu : 0 < a := hx.2
  have yu : 0 < b := hy.2
  have proj : ⟪v,u⟫ = a^2+b^2 := by
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    change a*a+b*b = _
    ring
  have upper : ⟪v,u⟫ ≤ ‖v‖ := by
    simpa only [m.1,mul_one] using real_inner_le_norm v u
  have sq : ‖v‖^2 = a^2 + b^2 + 2*a*b*⟪x,y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    unfold v
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      unit h hx.1,unit h hy.1,real_inner_comm y x]
    ring
  have hi : (a^2+b^2)^2 ≤ (a^2+b^2)*(1+q) := calc
    _ ≤ ‖v‖^2 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (proj.symm.trans_le upper)
    _ ≤ _ := by
      rw [sq]
      nlinarith [mul_le_mul_of_nonneg_left (cap bound hx.1 hy.1 ne)
        (show 0 ≤ 2*a*b by positivity),mul_nonneg (sq_nonneg (a-b)) hq]
  rw [pow_two (a^2+b^2)] at hi
  exact le_of_mul_le_mul_left hi (by positivity)

private lemma quantitative (hM122 : M122) (h : Configuration X) (m : Mirror X u)
    (fixed4 : (fixed X u).ncard = 4) (h0 : 0 ≤ q) (h1 : q < 1/3)
    (bound : MaxLe X q) : 20/3 + 3*(1/3-q)^2 ≤ moment X 2 := by
  classical
  obtain ⟨P,mem,num,proj⟩ := orbits h m
  obtain ⟨x,y,ne,pair⟩ := Finset.card_eq_two.mp (show P.card = 2 by omega)
  have hx := (mem x).mp (by simp [pair])
  have hy := (mem y).mp (by simp [pair])
  rw [pair,Finset.sum_pair ne] at proj
  have e := trace_bound hM122 h m
  have deficit : 2*(1/3-q) ≤ 8/3 - ∑ i, ⟪X i,u⟫^2 := by
    linarith [two_projection h bound m h0 hx hy ne]
  nlinarith [pow_le_pow_left₀ (by linarith) deficit 2]


private lemma odd {P : Finset E} (num : P.card = 3) {F : E → E}
    (self : ∀ x ∈ P, F x ∈ P) (inv : Function.Involutive F) : ∃ x ∈ P, F x = x := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp num
  by_contra! bad
  have ha : a ∈ P := by simp [eq]
  have hb : b ∈ P := by simp [eq]
  have hc : c ∈ P := by simp [eq]
  have fa := self a ha
  have fb := self b hb
  have fc := self c hc
  simp only [eq,Finset.mem_insert,Finset.mem_singleton,bad a ha,bad b hb,bad c hc,
    false_or,or_false] at fa fb fc
  rcases fa with fa|fa
  · rcases fc with fc|fc
    · exact bc (fa.symm.trans ((congrArg F fc).symm.trans (inv c)))
    · exact ac (inv.injective (fa.trans fc.symm))
  · rcases fb with fb|fb
    · exact bc (((inv b).symm.trans (congrArg F fb)).trans fa)
    · exact ab (inv.injective (fa.trans fb.symm))

private lemma cube (hM122 : M122) (h : capped8 X) (m : Mirror X u)
    (anti : ∀ x ∈ Set.range X, -x ∈ Set.range X) : (fixed X u).ncard ≠ 2 := by
  classical
  intro fixed2
  obtain ⟨P,mem,num,proj⟩ := orbits h.1.1 m
  have n : P.card = 3 := by omega
  let F := fun x => -reflection u x
  have inv : Function.Involutive F := by
    intro x
    have neg (v : E) : reflection u (-v) = -reflection u v := by
      rw [reflection,reflection,inner_neg_left]
      module
    unfold F
    rw [neg,invol m x,neg_neg]
  have self (x) (hx : x ∈ P) : F x ∈ P := by
    obtain ⟨a,b⟩ := (mem _).mp hx
    apply (mem _).mpr
    exact ⟨anti _ (stay m a),by unfold F;rw [inner_neg_left,flip m,neg_neg];exact b⟩
  obtain ⟨x,hx,fx⟩ := odd n self inv
  have eq (v : E) (hv : v ∈ P) : ⟪v,reflection u v⟫ = 1-2*⟪v,u⟫^2 := by
    rw [reflection,inner_sub_right,real_inner_smul_right,unit h.1.1 ((mem _).mp hv).1]
    ring
  have big : ⟪x,u⟫^2 = 1 := by
    have t := eq x hx
    rw [show reflection u x = -x from neg_eq_iff_eq_neg.mp fx,
      inner_neg_right,unit h.1.1 ((mem _).mp hx).1] at t
    linarith
  have min (v : E) (hv : v ∈ P) : 1/3 ≤ ⟪v,u⟫^2 := by
    obtain ⟨a,b⟩ := (mem _).mp hv
    have ne : v ≠ reflection u v := by
      intro e
      have k := flip m v
      rw [← e] at k
      linarith
    linarith [cap h.2 a (stay m a) ne,eq v hv]
  have count : (P.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx,n]
  have lower : (∑ _ ∈ P.erase x, (1:ℝ)/3) ≤ ∑ y ∈ P.erase x, ⟪y,u⟫^2 :=
    Finset.sum_le_sum fun y hy => min y (Finset.mem_of_mem_erase hy)
  rw [Finset.sum_const,count] at lower
  norm_num at lower
  rw [← Finset.add_sum_erase _ (fun y => ⟪y,u⟫^2) hx,big] at proj
  have fr : frameError X = 0 := by
    unfold frameError
    simp [h.1.2.2]
  have mom := (hM122 8 X h.1.1.2).2
  rw [fr] at mom
  norm_num at mom
  have t := trace_bound hM122 h.1.1 m
  nlinarith [sq_nonneg ((∑ i, ⟪X i,u⟫^2)-1-8/3)]


private lemma cross {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π/4) : crossBelow (1/3) θ := by
  intro i j hi hj
  let a := (i.val:ℝ)*(π/2)
  let b := ((j.val:ℝ)-4)*(π/2)+θ
  have hp := pi_pos
  have ii : (i.val:ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
  have jj : (j.val:ℝ) ≤ 7 := by exact_mod_cast (show j.val ≤ 7 by omega)
  have jl : 4 ≤ (j.val:ℝ) := by exact_mod_cast hj
  have ha : a < 2*π := by unfold a; nlinarith
  have hb : b < 2*π := by unfold b; nlinarith
  have na : 0 ≤ a := by unfold a; positivity
  have nb : 0 ≤ b := by unfold b; nlinarith
  have lt : cos (a-b) < 1 := by
    refine lt_of_le_of_ne (cos_le_one _) ?_
    intro he
    obtain ⟨k,ek⟩ := (cos_eq_one_iff _).mp he
    have lo : (-1:ℝ) < k := by
      apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*π)
      linarith
    have up : (k:ℝ) < 1 := by
      apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*π)
      linarith
    have zk : k = 0 := by
      have : (-1:ℤ) < k := by exact_mod_cast lo
      have : k < 1 := by exact_mod_cast up
      omega
    rw [zk,Int.cast_zero,zero_mul] at ek
    unfold a b at ek
    rcases le_or_gt (i.val+4) j.val with h | h
    · have : (i.val:ℝ)+4 ≤ j.val := by exact_mod_cast h
      nlinarith
    · have : (j.val:ℝ)+1 ≤ i.val+4 := by exact_mod_cast (show j.val+1 ≤ i.val+4 by omega)
      nlinarith
  let z := √(1/3)
  have hz : z^2 = 1/3 := sq_sqrt (by norm_num)
  let r := √(1-z^2)
  have hr : r^2 = 2/3 := by
    unfold r
    rw [hz,sq_sqrt (by norm_num)]
    norm_num
  rw [dGram,squarePair,ite_eq_left hi,squarePair,ite_eq_right (by omega : ¬ j.val < 4),ip]
  have neg : √(1-(-z)^2) = r := by rw [neg_sq]
  change r*cos a*(√(1-(-z)^2)*cos b)+r*sin a*(√(1-(-z)^2)*sin b)+z*(-z) < 1/3
  rw [neg,show r*cos a*(r*cos b)+r*sin a*(r*sin b)+z*(-z) =
    r^2*cos (a-b)-z^2 by rw [cos_sub];ring,hr,hz]
  linarith

private lemma square_shape (c : Configuration X) (Q : O) (θ : ℝ)
    (covers : ∀ i, ∃ j : Fin 4, ∃ t : ℝ, Sign t ∧
      let a := j.val*(π/2) + (if t = 1 then 0 else θ)
      Q (X i) = xyz (√(2/3)*cos a) (√(2/3)*sin a) (t/√3)) :
    shape X = shape (squarePair (1/3) θ) := by
  have recip : 1/√3 = √(1/3) := by rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),sqrt_one]
  have inside : 1 - √(1/3)^2 = 2/3 := by rw [sq_sqrt (by norm_num)];norm_num
  have lift (i) : ∃ j, Q (X i) = squarePair (1/3) θ j := by
    obtain ⟨j,t,st,hj⟩ := covers i
    rcases st with rfl|rfl
    · refine ⟨Fin.castAdd 4 j,?_⟩
      rw [squarePair,ite_eq_left (show (Fin.castAdd 4 j).val < 4 from j.isLt)]
      change _ = polar _ ((j.val:ℝ)*(π/2))
      simpa only [ite_true,add_zero,recip,polar,inside] using hj
    · refine ⟨Fin.natAdd 4 j,?_⟩
      rw [squarePair,ite_eq_right (show ¬ (Fin.natAdd 4 j).val < 4 by
        change ¬ 4 + j.val < 4;omega)]
      rw [show (((Fin.natAdd 4 j).val:ℝ)-4) = j.val by
        change ((4+j.val:ℕ):ℝ)-4 = _;push_cast;ring]
      simpa only [ite_eq_right (by norm_num : (-1:ℝ) ≠ 1),neg_div,recip,polar,neg_sq,inside] using hj
  choose σ hσ using lift
  have inj : Function.Injective σ := by
    intro i j e
    apply c.1
    apply Q.injective
    rw [hσ,hσ,e]
  let ρ := Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨inj,rfl⟩)
  refine (shape_eq_iff _ _).mpr ⟨Q.symm,ρ,fun i => ?_⟩
  exact (Q.symm_apply_eq.mpr (hσ i).symm).symm

private lemma antipodes (eq : shape X = shape (squarePair (1/3) 0)) :
    ∀ x ∈ Set.range X, -x ∈ Set.range X := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff _ _).mp eq
  let W := squarePair (1/3) 0
  have opp (z t : ℝ) : polar (-z) (t+π) = -polar z t := by
    ext i
    fin_cases i <;> simp [polar,xyz]
  have turn (z : ℝ) (j : Fin 4) :
      polar (-z) ((j+2).val*(π/2)) = -polar z (j.val*(π/2)) := by
    by_cases hj : j.val < 2
    · rw [show ((j+2).val:ℝ) = j.val+2 from by
        exact_mod_cast (show (j+2).val = j.val+2 by revert hj;fin_cases j <;> decide)]
      rw [show ((j.val:ℝ)+2)*(π/2) = j.val*(π/2)+π by ring,opp]
    · have hj' : ((j+2).val:ℝ)+2 = j.val := by
        exact_mod_cast (show (j+2).val+2 = j.val by revert hj;fin_cases j <;> decide)
      rw [← hj',show (((j+2).val:ℝ)+2)*(π/2) = (j+2).val*(π/2)+π by ring,
        show polar z ((j+2).val*(π/2)+π) = -polar (-z) ((j+2).val*(π/2)) by
          simpa using opp (-z) ((j+2).val*(π/2)),neg_neg]
  have top (j : Fin 4) : W (Fin.castAdd 4 j) = polar (√(1/3)) (j.val*(π/2)) :=
    ite_eq_left j.isLt
  have bot (j : Fin 4) : W (Fin.natAdd 4 j) = polar (-√(1/3)) (j.val*(π/2)) := by
    unfold W squarePair
    rw [ite_eq_right (show ¬(Fin.natAdd 4 j).val < 4 by change ¬4+j.val < 4;omega),add_zero,
      show ((Fin.natAdd 4 j).val:ℝ)-4 = j.val by
        change ((4+j.val:ℕ):ℝ)-4 = _;push_cast;ring]
  have pair (i : Fin 8) : ∃ k, W k = -W i := by
    refine Fin.addCases (m := 4) (n := 4) (motive := fun i => ∃ k, W k = -W i) ?_ ?_ i
    · intro j
      exact ⟨Fin.natAdd 4 (j+2),by rw [bot,top,turn]⟩
    · intro j
      exact ⟨Fin.castAdd 4 (j+2),by rw [top,bot];simpa using turn (-√(1/3)) j⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨k,hk⟩ := pair (σ i)
  obtain ⟨j,rfl⟩ := σ.surjective k
  refine ⟨j,?_⟩
  rw [hσ,hσ]
  change Q (W (σ j)) = -Q (W (σ i))
  rw [hk,map_neg]

end M349Proof

open M349Proof

theorem verifiedM349 (hM347 : M347) (hM348 : M348) (hM122 : M122) : M349 := by
  refine ⟨?_,fun _ _ _ h m f lo hi bound => quantitative hM122 h m f lo hi bound⟩
  intro X u h m
  obtain ⟨⟨i,j,lt,lo⟩,test⟩ := hM347 X h.1.1 h.1.2
  obtain ⟨Q,θ,h0,h1,hr⟩ := test.mp ⟨h.2,i,j,lt,(h.2 i j lt).antisymm lo⟩
  have eq : shape X = shape (squarePair (1/3) θ) :=
    square_shape h.1.1 Q θ (fun i => by
      have p : Q (X i) ∈ Set.range (fun i => Q (X i)) := ⟨i,rfl⟩
      rw [hr] at p
      exact p)
  rcases h0.eq_or_lt with hθ|hθ
  · subst θ
    exact ⟨fun f => (cube hM122 h m (antipodes eq) f).elim,fun _ => eq⟩
  have rigid (pos : 0 < (fixed X u).ncard) :
      θ = Real.pi/4 ∧ (fixed X u).ncard = 2 := by
    have ne : (fixed X u).Nonempty := by
      by_contra! he
      rw [he,Set.ncard_empty] at pos
      omega
    have v := hM348 X (1/3) θ u h.1.1 (by norm_num) (by norm_num) hθ h1
      (cross hθ h1) eq m ne
    exact ⟨v.1,v.2.1⟩
  constructor
  · intro f
    rw [(rigid (by omega)).1] at eq
    suffices squarePair (1/3) (Real.pi/4) = antiprism (1/3) by rwa [this] at eq
    funext i
    unfold squarePair antiprism
    split
    · rfl
    · rw [Nat.cast_sub (show 4 ≤ i.val by omega)]
      norm_num
  · intro f
    have e := (rigid (by omega)).2
    omega

end Sphere.Proofs
