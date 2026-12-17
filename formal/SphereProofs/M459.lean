import SphereTasks.Part2
import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M459Work
open Real Classical
noncomputable section

/- A comparison lemma that does not require simple roots. Weighting the
   two exponential sums by (t-z) is exactly applying D-z. If the weighted
   difference is positive and the initial difference is nonnegative, the
   integrating factor recovers strict positivity. The moment conditions
   supply the initial values for each factor. -/
private def jet {n : ℕ} (x y : Fin n → ℝ) (w : ℝ → ℝ) (k : ℕ) :=
  (∑ i, w (x i)*(x i)^k) - ∑ i, w (y i)*(y i)^k
private def Flat {n : ℕ} (m : ℕ) (x y : Fin n → ℝ) (w : ℝ → ℝ) :=
  (∀ k, k < m → jet x y w k = 0) ∧ 0 ≤ jet x y w m
private def step (z : ℝ) (w : ℝ → ℝ) (t : ℝ) := w t*(t-z)
private def diff {n : ℕ} (x y : Fin n → ℝ) (w : ℝ → ℝ) (s : ℝ) :=
  (∑ i, w (x i)*Real.exp (s*x i)) - ∑ i, w (y i)*Real.exp (s*y i)
private def base (_ : ℝ) : ℝ := 1

variable {m n : ℕ} {x y : Fin n → ℝ} {w : ℝ → ℝ}

private lemma reduce (h : Flat (m+1) x y w) (z : ℝ) : Flat m x y (step z w) := by
  have eq (k : ℕ) : jet x y (step z w) k = jet x y w (k+1)-z*jet x y w k := by
    have he (t : ℝ) : step z w t*t^k = w t*t^(k+1)-z*(w t*t^k) := by
      unfold step
      ring
    simp only [jet,he,Finset.sum_sub_distrib,←Finset.mul_sum]
    ring
  constructor
  · intro k hk
    rw [eq,h.1 _ (by omega),h.1 _ (by omega),mul_zero,sub_zero]
  · rw [eq,h.1 m (by omega),mul_zero,sub_zero]
    exact h.2

private lemma dsum (a : Fin n → ℝ) (w : ℝ → ℝ) (s z : ℝ) :
    HasDerivAt (fun r => Real.exp (r*(-z)) * ∑ i, w (a i)*Real.exp (r*a i))
      (Real.exp (s*(-z)) * ∑ i, step z w (a i)*Real.exp (s*a i)) s := by
  have hd (t : ℝ) : HasDerivAt (fun r => Real.exp (r*t)) (Real.exp (s*t)*t) s :=
    (Real.hasDerivAt_exp _).comp s (((hasDerivAt_id' s).mul_const t).congr_deriv (one_mul _))
  have H : HasDerivAt (fun r => ∑ i, w (a i)*Real.exp (r*a i))
      (∑ i, w (a i)*(Real.exp (s*a i)*a i)) s :=
    HasDerivAt.fun_sum fun i _ => (hd (a i)).const_mul (w (a i))
  refine ((hd (-z)).mul H).congr_deriv ?_
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold step
  ring

private lemma ascend (h : Flat m x y w) (z : ℝ)
    (hnext : ∀ s, 0 < s → 0 < diff x y (step z w) s) :
    ∀ s, 0 < s → 0 < diff x y w s := by
  intro s hs
  let f := fun r => Real.exp (r*(-z)) * diff x y w r
  let f' := fun r => Real.exp (r*(-z)) * diff x y (step z w) r
  have hd (r : ℝ) : HasDerivAt f (f' r) r := by
    simpa only [f,f',diff,mul_sub] using (dsum x w r z).fun_sub (dsum y w r z)
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f f' hs
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hp : 0 < f' r := mul_pos (Real.exp_pos _) (hnext r hr.1)
  rw [he,lt_div_iff₀ (sub_pos.mpr hs),zero_mul,sub_pos] at hp
  have h₀ : 0 ≤ jet x y w 0 := by
    cases m with
    | zero => exact h.2
    | succ m => exact (h.1 0 (by omega)).ge
  have hz : 0 ≤ f 0 := by simpa [f,diff,jet] using h₀
  exact pos_of_mul_pos_right (hz.trans_lt hp) (Real.exp_pos _).le

private def poly (x : Fin n → ℝ) (t : ℝ) := ∏ i, (t-x i)

private lemma positive6 (x y : Fin 6 → ℝ) (hf : Flat 5 x y base)
    (hp : ∀ i, poly x (y i) < 0) :
    ∀ s, 0 < s → 0 < diff x y base s := by
  have h₁ := reduce hf (x 0)
  have h₂ := reduce h₁ (x 1)
  have h₃ := reduce h₂ (x 2)
  have h₄ := reduce h₃ (x 3)
  have h₅ := reduce h₄ (x 4)
  apply ascend hf (x 0)
  apply ascend h₁ (x 1)
  apply ascend h₂ (x 2)
  apply ascend h₃ (x 3)
  apply ascend h₄ (x 4)
  apply ascend h₅ (x 5)
  have e : step (x 5) (step (x 4) (step (x 3) (step (x 2) (step (x 1) (step (x 0) base))))) =
      poly x := by
    funext t
    simp [step,base,poly,Fin.prod_univ_succ,mul_assoc]
  have hx (i : Fin 6) : poly x (x i)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  intro s hs
  rw [e,diff]
  simp only [hx,zero_mul,Finset.sum_const_zero,zero_sub,neg_pos]
  exact Finset.sum_neg (fun i _ => mul_neg_of_neg_of_pos (hp i) (Real.exp_pos _))
    Finset.univ_nonempty

private lemma positive4 (x y : Fin 4 → ℝ) (hf : Flat 3 x y base)
    (hz : ∑ i, y i = 0) (hn : ∃ i, y i ≠ 0)
    (c : ℝ) (hc : 0 < c) (hp : ∀ i, poly x (y i) = -c*y i) :
    ∀ s, 0 < s → 0 < diff x y base s := by
  have h₁ := reduce hf (x 0)
  have h₂ := reduce h₁ (x 1)
  have h₃ := reduce h₂ (x 2)
  apply ascend hf (x 0)
  apply ascend h₁ (x 1)
  apply ascend h₂ (x 2)
  apply ascend h₃ (x 3)
  have e : step (x 3) (step (x 2) (step (x 1) (step (x 0) base))) = poly x := by
    funext t
    simp [step,base,poly,Fin.prod_univ_succ,mul_assoc]
  have hx (i : Fin 4) : poly x (x i)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  intro s hs
  have ht (t : ℝ) (hn : t ≠ 0) : t < t*Real.exp (s*t) := by
    rcases lt_or_gt_of_ne hn with h|h
    · simpa using mul_lt_mul_of_neg_left (Real.exp_lt_one_iff.mpr
        (mul_neg_of_pos_of_neg hs h)) h
    · exact lt_mul_of_one_lt_right h (Real.one_lt_exp_iff.mpr (mul_pos hs h))
  have hw : 0 < ∑ i, y i * Real.exp (s*y i) := by
    rw [←hz]
    refine Finset.sum_lt_sum (fun i _ => ?_) ?_
    · by_cases h : y i=0
      · simp [h]
      · exact (ht _ h).le
    · obtain ⟨i,hi⟩ := hn
      exact ⟨i,Finset.mem_univ _,ht _ hi⟩
  rw [e,diff]
  simp only [hx,zero_mul,Finset.sum_const_zero,zero_sub,neg_pos,hp,mul_assoc,
    ←Finset.mul_sum]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hw

private def mass (t : Fin 3 → ℝ) := ∑ i, t i ^ 2
private def prod3 (t : Fin 3 → ℝ) := ∏ i, t i
private def Valid (t : Fin 3 → ℝ) := (∑ i, t i)=0 ∧ ∀ i, |t i| < 1/3
private def plus (t : Fin 3 → ℝ) (i : Fin 3) := Real.sqrt (1/3+t i)
private def minus (t : Fin 3 → ℝ) (i : Fin 3) := Real.sqrt (1/3-t i)
private def rad (t : Fin 3 → ℝ) (i : Fin 3) := plus t i * minus t i
private def six (t : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![t 0,-t 0,t 1,-t 1,t 2,-t 2]
private def four (r : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![-r 0-r 1-r 2,-r 0+r 1+r 2,r 0-r 1+r 2,r 0+r 1-r 2]

variable {t u : Fin 3 → ℝ}

private lemma left (ht : Valid t) (i : Fin 3) : 0 < 1/3+t i := by
  linarith [(abs_lt.mp (ht.2 i)).1]
private lemma right (ht : Valid t) (i : Fin 3) : 0 < 1/3-t i := by
  linarith [(abs_lt.mp (ht.2 i)).2]
private lemma lpos (ht : Valid t) (i : Fin 3) : 0 < plus t i := Real.sqrt_pos.mpr (left ht i)
private lemma rpos (ht : Valid t) (i : Fin 3) : 0 < minus t i := Real.sqrt_pos.mpr (right ht i)
private lemma lsq (ht : Valid t) (i : Fin 3) : plus t i ^ 2 = 1/3+t i :=
  Real.sq_sqrt (left ht i).le
private lemma rsq (ht : Valid t) (i : Fin 3) : minus t i ^ 2 = 1/3-t i :=
  Real.sq_sqrt (right ht i).le
private lemma rad_sq (ht : Valid t) (i : Fin 3) : rad t i ^ 2 = 1/9-t i^2 := by
  rw [rad,mul_pow,lsq ht,rsq ht]
  ring

private lemma mass_lt (ht : Valid t) : mass t/2 < 1/9 := by
  have h := ht.1
  rw [Fin.sum_univ_three] at h
  have aux (i j k : Fin 3) (e : t i+t j+t k=0)
      (hh : mass t=t i^2+t j^2+t k^2) (hij : 0 ≤ t i*t j) : mass t/2 < 1/9 := by
    have ha : t k^2 < 1/9 := by
      have he := pow_lt_pow_left₀ (ht.2 k) (abs_nonneg _) (show 2 ≠ 0 by decide)
      rw [sq_abs] at he
      linarith
    have hb : t k^2 = (t i+t j)^2 := by rw [show t k = -(t i+t j) by linarith];ring
    nlinarith
  have e : mass t = t 0^2+t 1^2+t 2^2 := Fin.sum_univ_three _
  rcases le_total 0 (t 0) with a|a <;> rcases le_total 0 (t 1) with b|b <;>
    rcases le_total 0 (t 2) with c|c
  · exact aux 0 1 2 h e (mul_nonneg a b)
  · exact aux 0 1 2 h e (mul_nonneg a b)
  · exact aux 0 2 1 (by linarith) (by linarith) (mul_nonneg a c)
  · exact aux 1 2 0 (by linarith) (by linarith) (mul_nonneg_of_nonpos_of_nonpos b c)
  · exact aux 1 2 0 (by linarith) (by linarith) (mul_nonneg b c)
  · exact aux 0 2 1 (by linarith) (by linarith) (mul_nonneg_of_nonpos_of_nonpos a c)
  · exact aux 0 1 2 h e (mul_nonneg_of_nonpos_of_nonpos a b)
  · exact aux 0 1 2 h e (mul_nonneg_of_nonpos_of_nonpos a b)

private lemma endpoint (ht : Valid t) :
    ∃ u, Valid u ∧ mass u = mass t ∧ prod3 u = 0 := by
  let r := Real.sqrt (mass t/2)
  have hn : 0 ≤ mass t/2 := by unfold mass;positivity
  have he : r^2 = mass t/2 := Real.sq_sqrt hn
  have hp : 0 ≤ r := Real.sqrt_nonneg _
  have hu : r < 1/3 := by nlinarith [mass_lt ht]
  refine ⟨![r,-r,0],⟨by simp [Fin.sum_univ_three],?_⟩,?_,by simp [prod3,Fin.prod_univ_succ]⟩
  · intro i
    fin_cases i <;> simp [abs_of_nonneg hp] <;> norm_num <;> assumption
  · simp [mass,Fin.sum_univ_three] at he ⊢
    linarith

private lemma last (ht : Valid t) : t 2 = -t 0-t 1 := by
  have he := ht.1
  rw [Fin.sum_univ_three] at he
  linarith

private lemma quartic (ht : Valid t) : t 0^4+t 1^4+t 2^4 = (mass t)^2/2 := by
  rw [mass,Fin.sum_univ_three,last ht]
  ring

private lemma prod_sq (ht : Valid t) :
    prod3 (rad t)^2 = 1/729-mass t/81+mass t^2/36-prod3 t^2 := by
  simp only [prod3,mass,Fin.prod_univ_succ,Fin.sum_univ_three,mul_pow,rad_sq ht]
  norm_num
  rw [last ht]
  ring

private lemma rad_m (ht : Valid t) : mass (rad t) = 1/3-mass t := by
  simp only [mass,Fin.sum_univ_three,rad_sq ht]
  ring

private lemma rad_q (ht : Valid t) :
    rad t 0^4 + rad t 1^4 + rad t 2^4 = 1/27-2*mass t/9+mass t^2/2 := by
  have he (i : Fin 3) : rad t i^4 = (1/9-t i^2)^2 := by rw [←rad_sq ht];ring
  rw [he,he,he,←quartic ht,mass,Fin.sum_univ_three]
  ring

private lemma roots6 (ht : Valid t) (z : ℝ) :
    poly (six t) z = z^6-mass t*z^4+mass t^2/4*z^2-prod3 t^2 := by
  simp [poly,six,mass,prod3,Fin.prod_univ_succ,Fin.sum_univ_three,last ht]
  ring

private lemma roots4 (r : Fin 3 → ℝ) (z : ℝ) :
    poly (four r) z = z^4-2*mass r*z^2+8*prod3 r*z +
      2*(r 0^4+r 1^4+r 2^4)-mass r^2 := by
  simp [poly,four,mass,prod3,Fin.prod_univ_succ,Fin.sum_univ_three]
  ring

private lemma roots4' (ht : Valid t) (z : ℝ) :
    poly (four (rad t)) z = z^4-2*(1/3-mass t)*z^2+8*prod3 (rad t)*z +
      2*(1/27-2*mass t/9+mass t^2/2)-(1/3-mass t)^2 := by
  rw [roots4,rad_q ht,rad_m ht]

private lemma jets6 (ht : Valid t) (hu : Valid u) (hm : mass u=mass t) :
    Flat 5 (six t) (six u) base := by
  have h₂ : u 0^2+u 1^2+u 2^2=t 0^2+t 1^2+t 2^2 := by
    simpa only [mass,Fin.sum_univ_three] using hm
  have h₄ := (quartic hu).trans (by rw [hm,←quartic ht])
  have eq (k : ℕ) (hk : k ≤ 5) : jet (six t) (six u) base k=0 := by
    interval_cases k <;> simp [jet,six,base,Fin.sum_univ_succ] <;> linarith only [h₂,h₄]
  exact ⟨fun k h => eq k (by omega),(eq 5 le_rfl).ge⟩

private lemma jets4 (ht : Valid t) (hu : Valid u) (hm : mass u=mass t)
    (hp : prod3 (rad t)<prod3 (rad u)) :
    Flat 3 (four (rad t)) (four (rad u)) base := by
  have h₂ : mass (rad t) = mass (rad u) := by rw [rad_m ht,rad_m hu,hm]
  have eq (a b : Fin 3 → ℝ) : jet (four a) (four b) base 2 = 4*(mass a-mass b) := by
    simp [jet,four,base,Fin.sum_univ_four,mass,Fin.sum_univ_three]
    ring
  have e' (a b : Fin 3 → ℝ) : jet (four a) (four b) base 3 = 24*(prod3 b-prod3 a) := by
    simp [jet,four,base,Fin.sum_univ_four,prod3,Fin.prod_univ_succ]
    ring
  constructor
  · intro k hk
    interval_cases k
    · simp [jet,base]
    · simp [jet,base,four,Fin.sum_univ_four]
      ring
    · rw [eq,h₂,sub_self,mul_zero]
  · rw [e']
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hp.le)

private lemma rprod (ht : Valid t) (hu : Valid u) (hm : mass u=mass t)
    (hne : prod3 t ≠ 0) (hz : prod3 u = 0) : prod3 (rad t)<prod3 (rad u) := by
  have he : prod3 (rad t)^2 < prod3 (rad u)^2 := by
    rw [prod_sq ht,prod_sq hu,hm,hz]
    nlinarith only [sq_pos_of_ne_zero hne]
  have hp : 0 < prod3 (rad u) := Finset.prod_pos fun i _ => mul_pos (lpos hu i) (rpos hu i)
  nlinarith

private lemma diff6 (ht : Valid t) (hu : Valid u) (hm : mass u=mass t)
    (hne : prod3 t ≠ 0) (hz : prod3 u = 0) :
    ∀ s, 0 < s → 0 < diff (six t) (six u) base s := by
  apply positive6 _ _ (jets6 ht hu hm)
  intro i
  have he : poly (six u) (six u i)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [roots6 hu,hm,hz] at he
  rw [roots6 ht]
  linarith only [sq_pos_of_ne_zero hne,he]

private lemma diff4 (ht : Valid t) (hu : Valid u) (hm : mass u=mass t)
    (hne : prod3 t ≠ 0) (hz : prod3 u = 0) :
    ∀ s, 0 < s → 0 < diff (four (rad t)) (four (rad u)) base s := by
  have hp := rprod ht hu hm hne hz
  refine positive4 _ _ (jets4 ht hu hm hp) ?_ ?_ (8*(prod3 (rad u)-prod3 (rad t)))
    (by linarith only [hp]) ?_
  · simp [Fin.sum_univ_four,four]
    ring
  · refine ⟨0,?_⟩
    have h (i : Fin 3) : 0 < rad u i := mul_pos (lpos hu i) (rpos hu i)
    change -rad u 0-rad u 1-rad u 2 ≠ 0
    linarith [h 0,h 1,h 2]
  · intro i
    have he : poly (four (rad u)) (four (rad u) i)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [roots4' hu,hm] at he
    rw [roots4' ht]
    linarith only [he]

/- The two parity orbits, with the second one obtained by negating
   an even-parity orbit. This indexing keeps track of all multiplicities. -/
private def phase (a : Fin 3 → ℝ) : Fin 4 → E :=
  ![xyz (a 0) (a 1) (a 2),xyz (a 0) (-a 1) (-a 2),
    xyz (-a 0) (a 1) (-a 2),xyz (-a 0) (-a 1) (a 2)]

private def sample (t : Fin 3 → ℝ) : Points 8 :=
  ![phase (plus t) 0,phase (plus t) 1,phase (plus t) 2,phase (plus t) 3,
    -phase (minus t) 0,-phase (minus t) 1,-phase (minus t) 2,-phase (minus t) 3]

private lemma low (t : Fin 3 → ℝ) (i : Fin 4) :
    sample t (Fin.castAdd 4 i) = phase (plus t) i := by fin_cases i <;> rfl
private lemma high (t : Fin 3 → ℝ) (i : Fin 4) :
    sample t (Fin.natAdd 4 i) = -phase (minus t) i := by fin_cases i <;> rfl

private lemma even_phase (a : Fin 3 → ℝ) :
    Set.range (phase (fun i => Real.sqrt (a i))) = signedGroup a 1 := by
  ext w
  constructor
  · rintro ⟨i,rfl⟩
    let σ : Fin 4 → Fin 3 → ℝ :=
      ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]
    refine ⟨σ i,?_,?_,?_⟩
    · intro j;fin_cases i <;> fin_cases j <;> norm_num [σ,Sign]
    · fin_cases i <;> norm_num [σ,Fin.prod_univ_succ]
    · intro j;fin_cases i <;> fin_cases j <;> norm_num [phase,xyz,σ]
  · rintro ⟨ε,hε,hp,h⟩
    simp [Fin.prod_univ_succ] at hp
    have he : w=xyz (ε 0*Real.sqrt (a 0)) (ε 1*Real.sqrt (a 1)) (ε 2*Real.sqrt (a 2)) := by
      apply PiLp.ext;intro j;fin_cases j <;> exact h _
    rcases hε 0 with e|e <;> rcases hε 1 with f|f <;> rcases hε 2 with g|g <;>
      norm_num [e,f,g] at hp <;> norm_num [e,f,g] at he
    · exact ⟨0,he.symm⟩
    · exact ⟨1,he.symm⟩
    · exact ⟨2,he.symm⟩
    · exact ⟨3,he.symm⟩

private lemma parity_flip {a : Fin 3 → ℝ} {w : E} {s : ℝ} (h : w ∈ signedGroup a s) :
    -w ∈ signedGroup a (-s) := by
  obtain ⟨ε,hε,rfl,he⟩ := h
  refine ⟨fun i => -ε i,?_,?_,?_⟩
  · intro i
    rcases hε i with h|h <;> simp [Sign,h]
  · simp [Fin.prod_univ_succ]
  · intro i
    simp [he]

private lemma image (t : Fin 3 → ℝ) :
    Set.range (sample t) =
      signedGroup (fun i => 1/3+t i) 1 ∪ signedGroup (fun i => 1/3-t i) (-1) := by
  ext w
  have h₁ : Set.range (phase (plus t)) = signedGroup (fun i => 1/3+t i) 1 :=
    even_phase _
  have h₂ : Set.range (phase (minus t)) = signedGroup (fun i => 1/3-t i) 1 :=
    even_phase _
  constructor
  · rintro ⟨i,rfl⟩
    have hi : (∃ j : Fin 4, i=Fin.castAdd 4 j) ∨ ∃ j : Fin 4, i=Fin.natAdd 4 j := by
      by_cases h : i.val < 4
      · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
      · exact Or.inr ⟨⟨i.val-4,by omega⟩,Fin.ext (by simp;omega)⟩
    rcases hi with ⟨j,rfl⟩|⟨j,rfl⟩
    · left
      rw [low,←h₁]
      exact Set.mem_range_self j
    · right
      rw [high]
      apply parity_flip
      rw [←h₂]
      exact Set.mem_range_self j
  · rintro (h|h)
    · rw [←h₁] at h
      obtain ⟨j,hj⟩ := h
      exact ⟨Fin.castAdd 4 j,(low _ _).trans hj⟩
    · have hh := parity_flip h
      rw [neg_neg,←h₂] at hh
      obtain ⟨j,hj⟩ := hh
      exact ⟨Fin.natAdd 4 j,by rw [high,hj,neg_neg]⟩

private lemma ip (u v : E) : ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

private lemma pnorm (a : Fin 3 → ℝ) (h : mass a=1) (i : Fin 4) : ‖phase a i‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq,ip]
  rw [mass,Fin.sum_univ_three] at h
  fin_cases i <;> simp [phase,xyz] <;> linarith

private lemma plus_mass (ht : Valid t) : mass (plus t)=1 := by
  have he := ht.1
  rw [Fin.sum_univ_three] at he
  simp only [mass,Fin.sum_univ_three,lsq ht]
  linarith
private lemma minus_mass (ht : Valid t) : mass (minus t)=1 := by
  have he := ht.1
  rw [Fin.sum_univ_three] at he
  simp only [mass,Fin.sum_univ_three,rsq ht]
  linarith

private def code (w : E) : ℕ :=
  if 0 < w 0 then
    if 0 < w 1 then (if 0 < w 2 then 0 else 7) else (if 0 < w 2 then 6 else 1)
  else
    if 0 < w 1 then (if 0 < w 2 then 5 else 2) else (if 0 < w 2 then 3 else 4)

private lemma config (ht : Valid t) : Configuration (sample t) := by
  have hcode (i : Fin 8) : code (sample t i)=i.val := by
    have hl (i : Fin 3) := (lpos ht i).not_gt
    have hr (i : Fin 3) := (rpos ht i).not_gt
    fin_cases i <;> simp [sample,phase,code,xyz,lpos ht,rpos ht,hl,hr]
  constructor
  · intro i j e
    apply Fin.ext
    rw [←hcode,←hcode,e]
  · intro i
    fin_cases i
    · exact pnorm _ (plus_mass ht) 0
    · exact pnorm _ (plus_mass ht) 1
    · exact pnorm _ (plus_mass ht) 2
    · exact pnorm _ (plus_mass ht) 3
    · exact (norm_neg _).trans (pnorm _ (minus_mass ht) 0)
    · exact (norm_neg _).trans (pnorm _ (minus_mass ht) 1)
    · exact (norm_neg _).trans (pnorm _ (minus_mass ht) 2)
    · exact (norm_neg _).trans (pnorm _ (minus_mass ht) 3)

private lemma deviations (ht : Valid t) : deviationsD2 (sample t) t := by
  refine ⟨ht.1,ht.2,fun i => ⟨left ht i,right ht i⟩,?_,?_,
    LinearIsometryEquiv.refl ℝ E,image t⟩
  all_goals
    have he := ht.1
    rw [Fin.sum_univ_three] at he ⊢
    linarith

private lemma row0 (a b : Fin 3 → ℝ) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a 0,phase b j⟫ =
      ∑ j, f (-four (fun k => a k*b k) j) := by
  simp [Fin.sum_univ_four,phase,four,ip,xyz,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

private lemma row1 (a b : Fin 3 → ℝ) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a 1,phase b j⟫ =
      ∑ j, f (-four (fun k => a k*b k) j) := by
  simp [Fin.sum_univ_four,phase,four,ip,xyz,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

private lemma row2 (a b : Fin 3 → ℝ) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a 2,phase b j⟫ =
      ∑ j, f (-four (fun k => a k*b k) j) := by
  simp [Fin.sum_univ_four,phase,four,ip,xyz,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

private lemma row3 (a b : Fin 3 → ℝ) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a 3,phase b j⟫ =
      ∑ j, f (-four (fun k => a k*b k) j) := by
  simp [Fin.sum_univ_four,phase,four,ip,xyz,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

private lemma row (a b : Fin 3 → ℝ) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a i,phase b j⟫ =
      ∑ j, f (-four (fun k => a k*b k) j) := by
  fin_cases i
  · exact row0 a b f
  · exact row1 a b f
  · exact row2 a b f
  · exact row3 a b f

private lemma self_row (a : Fin 3 → ℝ) (h : mass a=1) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f ⟪phase a i,phase a j⟫ =
      f 1 + ∑ k, f (2*(a k)^2-1) := by
  rw [row,Fin.sum_univ_four,Fin.sum_univ_three]
  have he : a 0^2+a 1^2+a 2^2=1 := by simpa only [mass,Fin.sum_univ_three] using h
  have h₀ : -four (fun k => a k*a k) 0 = 1 := by simp [four];linarith
  have h₁ : -four (fun k => a k*a k) 1 = 2*a 0^2-1 := by simp [four];linarith
  have h₂ : -four (fun k => a k*a k) 2 = 2*a 1^2-1 := by simp [four];linarith
  have h₃ : -four (fun k => a k*a k) 3 = 2*a 2^2-1 := by simp [four];linarith
  rw [h₀,h₁,h₂,h₃]
  ring

private lemma cross_row (a b : Fin 3 → ℝ) (i : Fin 4) (f : ℝ → ℝ) :
    ∑ j, f (-⟪phase a i,phase b j⟫) =
      ∑ j, f (four (fun k => a k*b k) j) := by
  simpa using row a b i (fun t => f (-t))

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

private lemma transport {X : Points 8} (hx : Configuration X) (h : deviationsD2 X t)
    (f : ℝ → ℝ) : Energy (dot f) X = Energy (dot f) (sample t) := by
  obtain ⟨_,_,_,_,_,Q,he⟩ := h
  have hor (i : Fin 8) : Q (X i) ∈ Set.range (sample t) := by
    rw [image,←he]
    exact Set.mem_range_self i
  choose τ hτ using hor
  have hi : Function.Injective τ := by
    intro i j e
    exact hx.1 (Q.injective (by rw [←hτ,←hτ,e]))
  let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hi)
  have eq (i j : Fin 8) : ⟪X i,X j⟫ = ⟪sample t (σ i),sample t (σ j)⟫ := by
    change _ = ⟪sample t (τ i),sample t (τ j)⟫
    rw [hτ,hτ,Q.inner_map_map]
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [ordered,ordered]
  simp_rw [eq]
  have hf (i : Fin 8) : ∑ j, f ⟪sample t (σ i),sample t (σ j)⟫ =
      ∑ j, f ⟪sample t (σ i),sample t j⟫ :=
    Equiv.sum_comp σ (fun j => f ⟪sample t (σ i),sample t j⟫)
  simp_rw [hf]
  exact Equiv.sum_comp σ (fun i => (∑ j, f ⟪sample t i,sample t j⟫)-
    f ⟪sample t i,sample t i⟫)

private def off (f : ℝ → ℝ) (a : Fin 3 → ℝ) := ∑ k, f (2*(a k)^2-1)
private def mixed (f : ℝ → ℝ) (t : Fin 3 → ℝ) := ∑ j, f (four (rad t) j)

private lemma energy (ht : Valid t) (f : ℝ → ℝ) :
    Energy (dot f) (sample t) = 2*(off f (plus t)+off f (minus t))+4*mixed f t := by
  have diag (i : Fin 8) : ⟪sample t i,sample t i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,(config ht).2 i,one_pow]
  let g := fun i => (∑ j, f ⟪sample t i,sample t j⟫)-f ⟪sample t i,sample t i⟫
  have r₁ (i : Fin 4) : g (Fin.castAdd 4 i) = off f (plus t)+mixed f t := by
    unfold g
    rw [diag,Fin.sum_univ_add (a:=4) (b:=4)]
    simp only [low,high,inner_neg_right]
    rw [self_row _ (plus_mass ht),cross_row]
    change f 1+off f (plus t)+mixed f t-f 1=_
    ring
  have r₂ (i : Fin 4) : g (Fin.natAdd 4 i) = off f (minus t)+mixed f t := by
    unfold g
    rw [diag,Fin.sum_univ_add (a:=4) (b:=4)]
    simp only [low,high,inner_neg_right,inner_neg_left,neg_neg]
    rw [self_row _ (minus_mass ht),cross_row]
    have he : (fun k => minus t k*plus t k) = rad t := by funext i;exact mul_comm _ _
    rw [he]
    change mixed f t+(f 1+off f (minus t))-f 1=_
    ring
  have he : 2*Energy (dot f) (sample t) = ∑ i, g i := ordered _ _
  rw [Fin.sum_univ_add (a:=4) (b:=4)] at he
  simp only [r₁,r₂,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  norm_num at he
  linarith only [he]

private lemma exponent (ht : Valid t) (s : ℝ) :
    Energy (dot (expPot s)) (sample t) =
      2*Real.exp (-s/3)*(∑ i, Real.exp ((2*s)*six t i))+
      4*(∑ i, Real.exp (s*four (rad t) i)) := by
  have e₁ (i : Fin 3) : expPot s (2*(plus t i)^2-1) =
      Real.exp (-s/3)*Real.exp ((2*s)*t i) := by
    rw [expPot,lsq ht,←Real.exp_add]
    congr 1
    ring
  have e₂ (i : Fin 3) : expPot s (2*(minus t i)^2-1) =
      Real.exp (-s/3)*Real.exp ((2*s)*(-t i)) := by
    rw [expPot,rsq ht,←Real.exp_add]
    congr 1
    ring
  rw [energy ht,off,off,mixed]
  simp only [e₁,e₂]
  simp [six,Fin.sum_univ_succ,expPot]
  ring

private lemma improve (ht : Valid t) (hu : Valid u) (hm : mass u=mass t)
    (hne : prod3 t ≠ 0) (hz : prod3 u = 0) (s : ℝ) (hs : 0 < s) :
    Energy (dot (expPot s)) (sample u) < Energy (dot (expPot s)) (sample t) := by
  rw [exponent hu,exponent ht]
  have h₁ := diff6 ht hu hm hne hz (2*s) (by positivity)
  have h₂ := diff4 ht hu hm hne hz s hs
  simp only [diff,base,one_mul,sub_pos] at h₁ h₂
  exact add_lt_add (mul_lt_mul_of_pos_left h₁ (by positivity))
    (mul_lt_mul_of_pos_left h₂ (by norm_num))

end
end M459Work
open M459Work

theorem verifiedM459 (hM406 : M406) (hM205 : M205) : M459 := by
  intro X t hx ht hne
  have h : Valid t := ⟨ht.1,ht.2.1⟩
  obtain ⟨u,hu,hm,hz⟩ := endpoint h
  refine ⟨sample u,u,config hu,deviations hu,hm,hz,?_⟩
  intro s hs
  rw [transport hx ht]
  exact improve h hu hm hne hz s hs

end Sphere.Proofs
