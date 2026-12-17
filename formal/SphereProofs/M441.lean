import SphereTasks.Part4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M441Work
open Real Classical
noncomputable section

private def angle {m : ℕ} (j : Fin m) : ℝ := j.val * (2*π / m)

private theorem angle_range {m : ℕ} (j : Fin m) : angle j ∈ Set.Ico 0 (2*π) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  unfold angle
  constructor
  · positivity
  · rw [← mul_div_assoc, div_lt_iff₀ hm, mul_comm (j.val : ℝ)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast j.isLt) (by positivity)

private theorem rot_inj {m : ℕ} (x : E) (h : Fin m → ℝ)
    (hne : ¬ (x 0 = 0 ∧ x 1 = 0)) :
    Function.Injective (fun j : Fin m => turn (angle j) 1 (h j) x) := by
  intro i j heq
  have e₁ := congrArg (fun y : E => y 0) heq
  have e₂ := congrArg (fun y : E => y 1) heq
  simp [turn,xyz] at e₁ e₂
  have positive : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases not_and_or.mp hne with a|b
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero a) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero b)
  have ec : cos (angle i) = cos (angle j) := by
    apply mul_right_cancel₀ positive.ne'
    linear_combination x 0 * e₁ + x 1 * e₂
  have es : sin (angle i) = sin (angle j) := by
    apply mul_right_cancel₀ positive.ne'
    linear_combination x 0 * e₂ - x 1 * e₁
  have ai := angle_range i
  have aj := angle_range j
  have ea : angle i - angle j = 0 := by
    apply (cos_eq_one_iff_of_lt_of_lt (by linarith [ai.1,aj.2])
      (by linarith [ai.2,aj.1])).mp
    rw [cos_sub,ec,es]
    nlinarith only [cos_sq_add_sin_sq (angle j)]
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have ij : (i.val : ℝ) = j.val :=
    mul_right_cancel₀ (by positivity : 2*π / m ≠ 0) (sub_eq_zero.mp ea)
  exact Fin.ext (by exact_mod_cast ij)

private theorem coords (x : E) : x = xyz (x 0) (x 1) (x 2) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private theorem unit_sq {x : E} (h : ‖x‖ = 1) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have h' := EuclideanSpace.norm_sq_eq x
  rw [h] at h'
  simp [Fin.sum_univ_succ] at h'
  linarith


private def axis (x : E) := x 0 = 0 ∧ x 1 = 0
private def delta (k : ℕ) := 2*π/k
private def rot (k : ℕ) := turn (delta k) 1 1
private def pos (k : ℕ) (x : E) (j : ℕ) := turn (j*delta k) 1 1 x
private def block (k : ℕ) (x : E) :=
  Finset.univ.image (fun j : Fin k => pos k x j.val)
private def closed (k : ℕ) (S : Finset E) := ∀ x ∈ S, rot k x ∈ S

private lemma add (a b : ℝ) (x : E) :
    turn a 1 1 (turn b 1 1 x) = turn (b+a) 1 1 x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turn,xyz,cos_add,sin_add] <;> ring

private lemma zero (x : E) : turn 0 1 1 x = x := by
  simpa [turn] using (coords x).symm

private lemma rot_injective (k : ℕ) : Function.Injective (rot k) := by
  intro x y h
  have g := congrArg (turn (-delta k) 1 1) h
  unfold rot at g
  rwa [add,add,add_neg_cancel,zero,zero] at g

private lemma step (k : ℕ) (x : E) (j : ℕ) :
    rot k (pos k x j) = pos k x (j+1) := by
  unfold rot pos
  rw [add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

private lemma base (k : ℕ) (x : E) : pos k x 0 = x := by
  rw [pos,Nat.cast_zero,zero_mul,zero]

private lemma period {k : ℕ} (hk : 0 < k) (x : E) : pos k x k = x := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [pos,delta,mul_div_cancel₀ _ hp.ne']
  simpa [turn] using (coords x).symm

private lemma in_block {k : ℕ} {x : E} {i : ℕ} (hi : i < k) :
    pos k x i ∈ block k x :=
  Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩

private lemma cardinal {k : ℕ} {x : E} (hx : ¬axis x) : (block k x).card = k := by
  have hi : Function.Injective (fun j : Fin k => pos k x j.val) := rot_inj x (fun _ : Fin k => 1) hx
  unfold block
  rw [Finset.card_image_of_injective _ hi,
    Finset.card_univ,Fintype.card_fin]

private lemma stable {k : ℕ} (hk : 0 < k) (x : E) : closed k (block k x) := by
  intro y hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  rw [step]
  rcases (Nat.succ_le_of_lt j.isLt).eq_or_lt with e | e
  · change j.val+1 = k at e
    rw [e,period hk]
    simpa only [base] using (in_block (x := x) hk)
  · exact in_block e

private lemma peel {k : ℕ} (hk : 0 < k) {S : Finset E} (hs : closed k S)
    {x : E} (hx : x ∈ S) : block k x ⊆ S ∧ closed k (S \ block k x) := by
  have all (j : ℕ) : pos k x j ∈ S := by
    induction j with
    | zero => rwa [base]
    | succ j ih => rw [←step]; exact hs _ ih
  have he : (block k x).image (rot k) = block k x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact stable hk x _ hz
    · rw [Finset.card_image_of_injective _ (rot_injective k)]
  constructor
  · intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact all _
  · intro y hy
    obtain ⟨hy,hout⟩ := Finset.mem_sdiff.mp hy
    refine Finset.mem_sdiff.mpr ⟨hs _ hy,fun h => hout ?_⟩
    rw [←he] at h
    obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp h
    exact (rot_injective k ez) ▸ hz

private lemma divides {k : ℕ} (hk : 0 < k) (S : Finset E)
    (hs : closed k S) (hx : ∀ x ∈ S, ¬axis x) : k ∣ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x,h⟩
    · simp
    obtain ⟨sub,rest⟩ := peel hk hs h
    have eq := cardinal (k := k) (hx x h)
    have hn := Finset.card_pos.mp (eq.symm ▸ hk : 0 < (block k x).card)
    have hd := ih _ (Finset.sdiff_ssubset sub hn) rest (fun y hy => hx y (Finset.mem_sdiff.mp hy).1)
    have hu := Finset.card_le_card sub
    rw [Finset.card_sdiff_of_subset sub,eq] at hd
    rw [eq] at hu
    simpa [Nat.sub_add_cancel hu] using Nat.dvd_add hd (dvd_refl k)

private lemma pole {x : E} (hx : ‖x‖ = 1) (ha : axis x) :
    x = xyz 0 0 1 ∨ x = xyz 0 0 (-1) := by
  have e := unit_sq hx
  rw [ha.1,ha.2] at e
  have h : (x 2-1)*(x 2+1) = 0 := by nlinarith
  have c := coords x
  rw [ha.1,ha.2] at c
  rcases mul_eq_zero.mp h with h|h
  · left; rwa [sub_eq_zero.mp h] at c
  · right; rwa [show x 2 = -1 by linarith] at c

private lemma split_axis {k n : ℕ} {Y : Points n} (hy : Configuration Y)
    (h : Preserves Y (rot k)) :
    let S := Finset.univ.image Y
    let A := S.filter axis
    let B := S.filter (fun x => ¬axis x)
    A.card ≤ 2 ∧ A.card + B.card = n ∧ closed k B := by
  intro S A B
  have mem (x : E) : x ∈ S ↔ x ∈ Set.range Y := by simp [S]
  have hm : A ⊆ ({xyz 0 0 1,xyz 0 0 (-1)} : Finset E) := by
    intro x hx
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,rfl⟩ := (mem x).mp hx
    simpa only [Finset.mem_insert,Finset.mem_singleton] using pole (hy.2 i) ha
  refine ⟨(Finset.card_le_card hm).trans ((Finset.card_insert_le _ _).trans (by simp)),?_,?_⟩
  · rw [show A.card+B.card = S.card from Finset.card_filter_add_card_filter_not axis]
    rw [show S = Finset.univ.image Y from rfl,Finset.card_image_of_injective _ hy.1,
      Finset.card_univ,Fintype.card_fin]
  · intro x hx
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨(mem _).mpr ?_,?_⟩
    · rw [←show (rot k) '' Set.range Y = Set.range Y from h]
      exact ⟨x,(mem _).mp hx,rfl⟩
    · intro he
      have rev : turn (-delta k) 1 1 (rot k x) = x := by rw [rot,add,add_neg_cancel,zero]
      apply ha
      rw [←rev]
      simp [axis,turn,xyz,he.1,he.2]

private lemma adjacent {k : ℕ} (hk : 6 ≤ k) (x : E) (hx : ‖x‖ = 1) :
    1/2 ≤ ⟪x,rot k x⟫ := by
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : 1/2 ≤ Real.cos (delta k) := by
    rw [←cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by unfold delta; positivity) (by linarith [pi_pos])
    exact (div_le_div_of_nonneg_left (by positivity) (show (0:ℝ) < 6 by norm_num) hk').trans
      (le_of_eq (by ring))
  have eq : ⟪x,rot k x⟫ = (x 0^2+x 1^2)*Real.cos (delta k)+x 2^2 := by
    simp [rot,turn,PiLp.inner_apply,RCLike.inner_apply,xyz,Fin.sum_univ_three]
    ring
  rw [eq]
  linarith only [unit_sq hx,sq_nonneg (x 2),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ x 0^2+x 1^2 by positivity)]

/-- Four consecutive edges already violate either profile. None of them
    needs the wrap-around convention, even for order six. -/
private lemma four {n k : ℕ} (hn : n = 7 ∨ n = 8) (hk : 6 ≤ k) {X : Points n}
    (hp : profileOK X) (V : Fin k → Fin n) (hv : Function.Injective V)
    (high : ∀ i j : Fin k, i.val + 1 = j.val → 1/2 ≤ ⟪X (V i),X (V j)⟫) : False := by
  let a := fun i : Fin 4 => (⟨i.val,by omega⟩ : Fin k)
  let b := fun i : Fin 4 => (⟨i.val+1,by omega⟩ : Fin k)
  let edge := fun i => (min (V (a i)) (V (b i)),max (V (a i)) (V (b i)))
  have ord (i : Fin 4) : edge i = (V (a i),V (b i)) ∨ edge i = (V (b i),V (a i)) := by
    rcases le_total (V (a i)) (V (b i)) with h | h
    · left; exact Prod.ext (min_eq_left h) (max_eq_right h)
    · right; exact Prod.ext (min_eq_right h) (max_eq_left h)
  have inj : Function.Injective edge := by
    intro i j e
    have same {p q : Fin k} (he : V p = V q) := congrArg Fin.val (hv he)
    rcases ord i with hi|hi <;> rcases ord j with hj|hj <;>
      obtain ⟨h1,h2⟩ := Prod.mk.inj (hi.symm.trans (e.trans hj)) <;>
      have eq1 := same h1 <;> have eq2 := same h2 <;>
      simp only [a,b] at eq1 eq2 <;> omega
  let T := Finset.univ.image edge
  have hT : T.card = 4 := by
    unfold T
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have valid (p : Fin n × Fin n) (h : p ∈ T) : p.1 < p.2 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    have ne : V (a i) ≠ V (b i) := hv.ne (by simp [a,b])
    rcases ne.lt_or_gt with e | e
    · simpa [edge,min_eq_left e.le,max_eq_right e.le] using e
    · simpa [edge,min_eq_right e.le,max_eq_left e.le] using e
  have low : 4*(1/2:ℝ) ≤ ∑ p ∈ T, dGram X p.1 p.2 := by
    calc
      _ = ∑ _p ∈ T, (1/2:ℝ) := by rw [Finset.sum_const,hT,nsmul_eq_mul]; norm_num
      _ ≤ _ := by
        refine Finset.sum_le_sum fun p h => ?_
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        have ht := high (a i) (b i) rfl
        rcases ord i with h|h
        · rw [h]; exact ht
        · rw [h]; exact ht.trans_eq (real_inner_comm _ _)
  have h := hp.1 (3 : Fin 12) T hT valid
  rcases hn with rfl|rfl <;> norm_num at h <;> linarith only [h,low]

end
end M441Work

open M441Work

theorem verifiedM441 (hM410 : M410) : M441 := by
  classical
  intro n hn X k hx hk
  have cfg : Configuration X := by obtain ⟨_,_,hm⟩ := hx; exact hm.1
  obtain ⟨hk,Q,hq⟩ := hk
  let Y : Points n := fun i => Q (X i)
  have hy : Configuration Y :=
    ⟨Q.injective.comp cfg.1,fun i => (Q.norm_map _).trans (cfg.2 _)⟩
  let S := Finset.univ.image Y
  let A := S.filter axis
  let B := S.filter fun x => ¬axis x
  obtain ⟨hA,he,hB⟩ := split_axis (k := k) hy hq
  change A.card ≤ 2 at hA
  change A.card+B.card = n at he
  change closed k B at hB
  have hp : 0 < k := by omega
  have hb : 0 < B.card := by omega
  have nonpole : ∀ x ∈ B, ¬axis x := fun x h => (Finset.mem_filter.mp h).2
  obtain ⟨m,hm⟩ := divides hp B hB nonpole
  refine ⟨?_,m,A.card,?_,hA,?_⟩
  · by_contra! high
    obtain ⟨x,hx'⟩ := Finset.card_pos.mp hb
    obtain ⟨sub,_⟩ := peel hp hB hx'
    have image (j : Fin k) : ∃ i, Y i = pos k x j.val := by
      have h := (Finset.mem_filter.mp (sub (in_block j.isLt))).1
      simpa only [S,Finset.mem_image,Finset.mem_univ,true_and] using h
    choose V hV using image
    have hi : Function.Injective V := by
      intro i j h
      exact rot_inj x (fun _ : Fin k => 1) (nonpole x hx')
        (((hV i).symm.trans (congrArg Y h)).trans (hV j))
    refine four hn high ((hM410 n hn X).1 hx) V hi (fun i j hij => ?_)
    have h : rot k (Y (V i)) = Y (V j) := by rw [hV,hV,step,hij]
    have hd := adjacent (k := k) high _ (hy.2 (V i))
    rw [h] at hd
    exact hd.trans_eq (Q.inner_map_map _ _)
  · by_contra! h
    rw [show m = 0 by omega,mul_zero] at hm
    omega
  · rw [mul_comm m k,←hm,add_comm]
    exact he.symm

end Sphere.Proofs
