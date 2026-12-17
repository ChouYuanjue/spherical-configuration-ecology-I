import SphereTasks.Part1A
import SphereTasks.Part3
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
open scoped RealInnerProductSpace
open Set

namespace Sphere.Proofs
open Sphere.Tasks

namespace M323Aux

abbrev I := Fin 7
abbrev Table := I → I → ℤ
abbrev Mat := I → I → ℝ

-- Rounded integer surrogate for 10^4 (6 G - 7 I).
def A : Table := ![![-10000,-47417,-47417,8708,8708,8708,8708],
    ![-47417,-10000,14944,16242,-30006,16242,-30006],
    ![-47417,14944,-10000,-30006,16242,-30006,16242],
    ![8708,16242,-30006,-10000,12528,-10000,-57472],
    ![8708,-30006,16242,12528,-10000,-57472,-10000],
    ![8708,16242,-30006,-10000,-57472,-10000,12528],
    ![8708,-30006,16242,-57472,-10000,12528,-10000]]

-- Each dual certificate bounds a signed individual Gram entry by a
-- combination of linearized projection rows, center rows and a
-- nonnegative combination of the four active inequalities.
structure Cert where
  d : Table
  r : I → ℤ
  e : Fin 4 → ℤ

def spike (u v i j : I) : ℤ := if i = u ∧ j = v then 1 else 0

def coeff (p : Cert) (i j : I) : ℤ :=
  (∑ k,(A k i * p.d k j + p.d i k * A j k)) + 10000*p.r i +
    10000 * ∑ k,p.e k * spike (activeRef k).1 (activeRef k).2 i j

def error (p : Cert) (u v : I) (s : ℤ) (i j : I) : ℤ :=
  coeff p i j + coeff p j i - 100000000*s*(spike u v i j + spike v u i j)

def Valid (p : Cert) (u v : I) (s : ℤ) : Prop :=
  (∀ i j, |p.d i j| ≤ 1200) ∧ (∀ k, 0 ≤ p.e k) ∧
    ∀ i j,i ≠ j → |error p u v s i j| ≤ 400000


def mulA (g h : Mat) (i j : I) := ∑ k,(g i k * h k j + h i k * g k j)
def pairing (g h : Mat) := ∑ i,∑ j,g i j * h i j
def cast (g : Table) : Mat := fun i j => g i j
def transpose (g : Mat) : Mat := fun i j => g j i

lemma reverse_sum (f : I → I → I → ℝ) :
    (∑ i,∑ j,∑ k,f i j k) = ∑ k,∑ j,∑ i,f i j k := by
  calc
    _ = ∑ i,∑ k,∑ j,f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k,∑ i,∑ j,f i j k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma adjoint (g d h : Mat) :
    pairing d (mulA g h) = pairing (mulA (transpose g) d) h := by
  simp only [pairing,mulA,transpose,Finset.mul_sum,Finset.sum_mul,mul_add,add_mul,
    Finset.sum_add_distrib]
  congr 1
  · rw [reverse_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    ring
  · refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

lemma spike_pair (u v : I) (h : Mat) :
    pairing (cast (spike u v)) h = h u v := by
  simp [pairing,cast,spike,ite_and]

lemma coeff_pair (p : Cert) (h : Mat) (hr : ∀ i,∑ j,h i j = 0) :
    pairing (cast (coeff p)) h =
      pairing (cast p.d) (mulA (cast A) h) +
      10000*∑ k,(p.e k:ℝ)*h (activeRef k).1 (activeRef k).2 := by
  have he (i j : I) : cast (coeff p) i j =
      mulA (transpose (cast A)) (cast p.d) i j + 10000 * p.r i +
      10000*∑ k,(p.e k:ℝ)*cast (spike (activeRef k).1 (activeRef k).2) i j := by
    unfold cast coeff mulA transpose
    push_cast
    rfl
  rw [adjoint]
  simp only [pairing,he,add_mul,mul_assoc,Finset.sum_add_distrib]
  have hh (i : I) : ∑ j,10000 * ((p.r i:ℝ)*h i j) = 0 := by
    rw [← Finset.mul_sum,← Finset.mul_sum,hr,mul_zero,mul_zero]
  simp only [hh,Finset.sum_const_zero,add_zero]
  simp only [← Finset.mul_sum,Finset.sum_mul,mul_assoc]
  congr 1
  congr 1
  calc
    _ = ∑ i,∑ k,∑ j,(p.e k:ℝ)*(cast (spike (activeRef k).1 (activeRef k).2) i j * h i j) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [← Finset.mul_sum]
      rw [← spike_pair (activeRef k).1 (activeRef k).2 h]
      rfl


lemma error_pair (p : Cert) (u v : I) (s : ℤ) (h : Mat) (hs : ∀ i j,h i j = h j i) :
    pairing (cast (error p u v s)) h =
      2 * pairing (cast (coeff p)) h - 200000000 * (s:ℝ) * h u v := by
  have he (i j : I) : cast (error p u v s) i j =
      cast (coeff p) i j + cast (coeff p) j i -
        100000000 * (s:ℝ) * (cast (spike u v) i j + cast (spike v u) i j) := by
    unfold cast error
    push_cast
    rfl
  have hsw : (∑ i,∑ j,cast (coeff p) j i * h i j) = pairing (cast (coeff p)) h := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg _ (hs j i)
  unfold pairing at *
  simp only [he,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,hsw]
  have ht : ∑ i,∑ j,100000000 * (s:ℝ) * (cast (spike u v) i j +
      cast (spike v u) i j) * h i j = 200000000 * (s:ℝ) * h u v := by
    simp only [mul_assoc,add_mul,← Finset.mul_sum,Finset.sum_add_distrib]
    have h1 := spike_pair u v h
    have h2 := spike_pair v u h
    unfold pairing at h1 h2
    rw [h1,h2,hs v u]
    ring
  rw [ht]
  ring

lemma sum_bound (f : I → ℝ) (C : ℝ) (h : ∀ i,|f i| ≤ C) :
    |∑ i,f i| ≤ 7*C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [I] using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

lemma double_bound (f : Mat) (C : ℝ) (h : ∀ i j,|f i j| ≤ C) :
    |∑ i,∑ j,f i j| ≤ 49*C := by
  rw [show (49:ℝ)*C = 7*(7*C) by ring]
  exact sum_bound _ _ fun i => sum_bound _ _ (h i)

structure Bounded (h : Mat) (δ : ℝ) : Prop where
  pos : 0 < δ
  entries : ∀ i j, |h i j| ≤ δ
  diag : ∀ i,h i i = 0
  symm : ∀ i j,h i j = h j i
  centered : ∀ i,∑ j,h i j = 0
  active : ∀ k,h (activeRef k).1 (activeRef k).2 ≤ 0
  linear : ∀ i j, |mulA (cast A) h i j| ≤ 1330*δ

lemma bound_certificate {h : Mat} {δ : ℝ} (hb : Bounded h δ)
    {p : Cert} {u v : I} {s : ℤ} (hp : Valid p u v s) : (s:ℝ)*h u v < δ := by
  have hd : |pairing (cast p.d) (mulA (cast A) h)| ≤ 49*(1200*(1330*δ)) := by
    refine double_bound (fun i j => cast p.d i j * mulA (cast A) h i j) _ (fun i j => ?_)
    rw [abs_mul]
    exact mul_le_mul (by unfold cast;exact_mod_cast hp.1 i j) (hb.linear _ _)
      (abs_nonneg _) (by norm_num)
  have he : |pairing (cast (error p u v s)) h| ≤ 49*(400000*δ) := by
    refine double_bound (fun i j => cast (error p u v s) i j * h i j) _ (fun i j => ?_)
    by_cases hij : i = j
    · rw [hij,hb.diag,mul_zero,abs_zero]
      exact mul_nonneg (by norm_num) hb.pos.le
    rw [abs_mul]
    exact mul_le_mul (by unfold cast;exact_mod_cast hp.2.2 i j hij) (hb.entries _ _)
      (abs_nonneg _) (by norm_num)
  have hn : (∑ k,(p.e k:ℝ)*h (activeRef k).1 (activeRef k).2) ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos
      (by exact_mod_cast hp.2.1 k) (hb.active k)
  rw [error_pair _ _ _ _ _ hb.symm,coeff_pair p h hb.centered] at he
  linarith [(abs_le.mp hd).2,(abs_le.mp he).1,hb.pos]

def exactA (g : Mat) : Mat :=
  fun i j => 60000*g i j - if i = j then 70000 else 0

structure Frame (g : Mat) : Prop where
  symm : ∀ i j,g i j = g j i
  diag : ∀ i,g i i = 1
  center : ∀ i,∑ j,g i j = 0
  proj : ∀ i j,3*∑ k,g i k * g k j = 7*g i j

lemma frame (hM301 : M301) (X : Points 7) (hX : design7 X) :
    Frame (dGram X) := by
  have hx := (hM301 7 (by decide) (fun i j => 3/(7:ℝ)*dGram X i j)).mpr
    ⟨X,hX.1,hX.2,by norm_num⟩
  refine ⟨fun i j => real_inner_comm _ _,fun i => ?_,fun i => ?_,fun i j => ?_⟩
  · rw [dGram,real_inner_self_eq_norm_sq,hX.1 i,one_pow]
  · have h := hx.2.2.1 i
    rw [← Finset.mul_sum] at h
    linarith
  · have h := hx.2.1 i j
    simp only [show ∀ x y : ℝ,3/7*x*(3/7*y) = 9/49*(x*y) from fun _ _ => by ring,
      ← Finset.mul_sum] at h
    linarith

lemma Frame.relabel {g : Mat} (h : Frame g) (σ : Equiv.Perm I) :
    Frame (fun i j => g (σ i) (σ j)) := by
  exact ⟨fun _ _ => h.symm _ _,fun _ => h.diag _,fun i =>
    (Equiv.sum_comp σ (g (σ i))).trans (h.center _),fun i j => by
      rw [Equiv.sum_comp σ (fun k => g (σ i) k * g k (σ j)),h.proj]⟩

lemma quadratic {f g : Mat} (hf : Frame f) (hg : Frame g)
    (h : Mat) (he : ∀ i j,h i j = f i j - g i j) (i j : I) :
    mulA (exactA g) h i j = -60000 * ∑ k,h i k * h k j := by
  unfold mulA
  have ht (k : I) :
      exactA g i k * h k j + h i k * exactA g k j =
        60000 * (f i k * f k j - g i k * g k j - h i k * h k j) -
        (if i = k then 70000 * h k j else 0) -
        (if k = j then 70000 * h i k else 0) := by
    simp only [exactA,he]
    split_ifs <;> ring
  simp only [ht,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [he i j]
  linarith [hf.proj i j,hg.proj i j]

lemma linear_bound {f g : Mat} (hf : Frame f) (hg : Frame g)
    (ha : ∀ i j,|cast A i j - exactA g i j| ≤ 20) (h : Mat)
    (he : ∀ i j,h i j = f i j - g i j) {δ : ℝ} (hd : δ ≤ 1/400)
    (hb : ∀ i j, |h i j| ≤ δ) (i j : I) : |mulA (cast A) h i j| ≤ 1330*δ := by
  have hn := (abs_nonneg _).trans (hb i j)
  have hm : |mulA (exactA g) h i j| ≤ 1050*δ := by
    rw [quadratic hf hg h he,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 60000)]
    have hq : |∑ k,h i k * h k j| ≤ 7 * (δ*δ) := by
      apply sum_bound
      intro k
      rw [abs_mul]
      exact mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) hn
    nlinarith
  have hr : |mulA (cast A) h i j - mulA (exactA g) h i j| ≤ 7*(40*δ) := by
    unfold mulA
    rw [← Finset.sum_sub_distrib]
    apply sum_bound
    intro k
    rw [show cast A i k * h k j + h i k * cast A k j -
        (exactA g i k * h k j + h i k * exactA g k j) =
      (cast A i k - exactA g i k)*h k j + (cast A k j - exactA g k j)*h i k by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,show (40:ℝ)*δ = 20*δ + 20*δ by ring]
    exact add_le_add (mul_le_mul (ha _ _) (hb _ _) (abs_nonneg _) (by norm_num))
      (mul_le_mul (ha _ _) (hb _ _) (abs_nonneg _) (by norm_num))
  linarith [abs_sub_abs_le_abs_sub (mulA (cast A) h i j) (mulA (exactA g) h i j)]

abbrev P := Points 7

def base (a b m r z : ℝ) : P :=
  ![xyz 1 0 0,xyz (-a) 0 r,xyz (-a) 0 (-r),
    xyz b m z,xyz b m (-z),xyz b (-m) z,xyz b (-m) (-z)]

def a₀ := (1 + Real.sqrt 14) / 6
def B := (2*a₀ - 1) / 4
def M := Real.sqrt (7/12)
def R := Real.sqrt (1 - a₀^2)
def Z := Real.sqrt (1 - B^2 - M^2)

lemma reference : reference7 = base a₀ B M R Z := rfl

lemma a_bound : 0.79027 < a₀ ∧ a₀ < 0.79028 := by
  unfold a₀
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 14)
  constructor <;> nlinarith [Real.sqrt_nonneg (14:ℝ)]

lemma b_bound : 0.14513 < B ∧ B < 0.14515 := by
  unfold B
  constructor <;> linarith [a_bound.1,a_bound.2]

lemma mm : M^2 = 7/12 := Real.sq_sqrt (by norm_num)
lemma rr : R^2 = 1 - a₀^2 := Real.sq_sqrt (by nlinarith [a_bound.1,a_bound.2])
lemma zz : Z^2 = 1 - B^2 - M^2 := Real.sq_sqrt (by nlinarith [mm,b_bound.1,b_bound.2])

lemma ref_design : design7 reference7 := by
  rw [reference]
  have ha : 36*a₀^2 - 12*a₀ - 13 = 0 := by
    unfold a₀
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 14)]
  refine ⟨fun i => ?_,?_,fun i j => ?_⟩
  · have h : dGram (base a₀ B M R Z) i i = 1 := by
      simp only [dGram,PiLp.inner_apply]
      fin_cases i <;> simp [base,xyz,Fin.sum_univ_succ] <;>
        nlinarith [rr,zz]
    rw [dGram,real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (base a₀ B M R Z i)]
  · apply PiLp.ext
    intro i
    fin_cases i <;> simp [base,xyz,B,Fin.sum_univ_succ]
    ring
  · have hb : 1 + 2*a₀^2 + 4*B^2 = 7/3 := by
      unfold B
      nlinarith
    fin_cases i <;> fin_cases j <;> simp [base,xyz,Fin.sum_univ_succ] <;>
      nlinarith [mm,rr,zz]

lemma ref_active (k : Fin 4) :
    dGram reference7 (activeRef k).1 (activeRef k).2 = qRef := by
  fin_cases k <;> simp [dGram,activeRef,qRef,reference,base,xyz,PiLp.inner_apply,Fin.sum_univ_succ]

def Near (k : ℝ) (x : ℝ) : Prop := |k - 60000*x| ≤ 20

lemma near_entries :
    Near (-47417) (-a₀) ∧
    Near (8708) (B) ∧
    Near (14944) (a₀^2 - R^2) ∧
    Near (16242) (-a₀*B + R*Z) ∧
    Near (-30006) (-a₀*B - R*Z) ∧
    Near (12528) (B^2+M^2-Z^2) ∧
    Near (-10000) (B^2-M^2+Z^2) ∧
    Near (-57472) (B^2-M^2-Z^2) := by
  obtain ⟨a,b⟩ := a_bound
  obtain ⟨c,d⟩ := b_bound
  have r : 0.61274 < R := by nlinarith [rr,show 0 ≤ R from Real.sqrt_nonneg _]
  have s : R < 0.61276 := by nlinarith [rr]
  have t : 0.62895 < Z := by nlinarith [zz,mm,show 0 ≤ Z from Real.sqrt_nonneg _]
  have u : Z < 0.62899 := by nlinarith [zz,mm]
  have h1 : 0.79027*0.14513 < a₀*B := (mul_lt_mul_of_pos_right a (by linarith)).trans (mul_lt_mul_of_pos_left c (by linarith))
  have h2 : a₀*B < 0.79028*0.14515 := (mul_lt_mul_of_pos_right b (by linarith)).trans (mul_lt_mul_of_pos_left d (by linarith))
  have h3 : 0.61274*0.62895 < R*Z := (mul_lt_mul_of_pos_right r (by linarith)).trans (mul_lt_mul_of_pos_left t (by linarith))
  have h4 : R*Z < 0.61276*0.62899 := (mul_lt_mul_of_pos_right s (by linarith)).trans (mul_lt_mul_of_pos_left u (by linarith))
  have h5 : 0.79027^2 < a₀^2 := by nlinarith
  have h6 : a₀^2 < 0.79028^2 := by nlinarith
  have h7 : 0.14513^2 < B^2 := by nlinarith
  have h8 : B^2 < 0.14515^2 := by nlinarith
  simp only [Near,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith [mm,rr,zz]

set_option maxHeartbeats 1500000 in
lemma round_bound (i j : I) : |cast A i j - exactA (dGram reference7) i j| ≤ 20 := by
  by_cases h : i = j
  · subst j
    have hd : cast A i i = -10000 := by fin_cases i <;> norm_num [cast,A]
    rw [hd,exactA,dGram,real_inner_self_eq_norm_sq,ref_design.1 i]
    norm_num
  rw [exactA,ite_eq_right h,sub_zero]
  change Near _ _
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := near_entries
  rw [reference,dGram,PiLp.inner_apply]
  ring_nf at h1 h2 h3 h4 h5
  fin_cases i <;> fin_cases j <;> norm_num at h <;>
    norm_num [cast,A,base,xyz,Fin.sum_univ_succ] <;>
    ring_nf <;> (try simp only [mul_comm B a₀,mul_comm Z R]) <;> assumption

-- Integer witnesses are checked by kernel reduction, including the
-- signed residual bound at all off-diagonal positions.
def c0 : Cert := ⟨![![-381,-425,-493,403,-37,403,-37],
    ![-425,-651,323,156,446,156,446],
    ![-493,323,-81,-154,27,-154,27],
    ![403,156,-154,-175,138,-175,477],
    ![-37,446,27,138,43,477,43],
    ![403,156,-154,-175,477,-175,138],
    ![-37,446,27,477,43,138,43]],
    ![3164,-5274,341,-2441,3219,-2441,3219],![26563,26563,0,0]⟩

lemma v0 : Valid c0 0 1 (1) := by
  unfold Valid
  decide +kernel

def c1 : Cert := ⟨![![128,-425,-357,-15,426,-15,426],
    ![-425,154,569,11,-191,11,-191],
    ![-357,569,-416,409,140,409,140],
    ![-15,11,409,38,144,38,450],
    ![426,-191,140,144,-180,450,-180],
    ![-15,11,409,38,450,38,144],
    ![426,-191,140,450,-180,144,-180]],
    ![2447,835,-4780,3127,-2533,3127,-2533],![0,0,26563,26563]⟩

lemma v1 : Valid c1 0 1 (-1) := by
  unfold Valid
  decide +kernel

def c2 : Cert := ⟨![![-381,-493,-425,-37,403,-37,403],
    ![-493,-81,323,27,-154,27,-154],
    ![-425,323,-651,446,156,446,156],
    ![-37,27,446,43,138,43,477],
    ![403,-154,156,138,-175,477,-175],
    ![-37,27,446,43,477,43,138],
    ![403,-154,156,477,-175,138,-175]],
    ![3164,341,-5274,3219,-2441,3219,-2441],![0,0,26563,26563]⟩

lemma v2 : Valid c2 0 2 (1) := by
  unfold Valid
  decide +kernel

def c3 : Cert := ⟨![![128,-357,-425,426,-15,426,-15],
    ![-357,-416,569,140,409,140,409],
    ![-425,569,154,-191,11,-191,11],
    ![426,140,-191,-180,144,-180,450],
    ![-15,409,11,144,38,450,38],
    ![426,140,-191,-180,450,-180,144],
    ![-15,409,11,450,38,144,38]],
    ![2447,-4780,835,-2533,3127,-2533,3127],![26563,26563,0,0]⟩

lemma v3 : Valid c3 0 2 (-1) := by
  unfold Valid
  decide +kernel

def c4 : Cert := ⟨![![-103,-326,-664,239,242,261,-87],
    ![-326,-307,469,14,395,35,254],
    ![-664,469,-212,-389,71,189,99],
    ![239,14,-389,-120,227,-98,146],
    ![242,395,71,227,-47,884,-19],
    ![261,35,189,-98,884,-77,88],
    ![-87,254,99,146,-19,88,9]],
    ![3890,-4548,-1558,-593,2281,-1378,1677],![17953,22692,15573,0]⟩

lemma v4 : Valid c4 0 3 (1) := by
  unfold Valid
  decide +kernel

def c5 : Cert := ⟨![![-113,-399,-62,93,90,71,419],
    ![-399,-117,293,129,-177,108,-36],
    ![-62,293,-212,606,71,29,43],
    ![93,129,606,3,14,-19,646],
    ![90,-177,71,14,-70,-93,-98],
    ![71,108,29,-19,-93,-40,153],
    ![419,-36,43,646,-98,153,-126]],
    ![903,755,-2234,1179,-1695,1963,-1091],![4739,0,7120,22692]⟩

lemma v5 : Valid c5 0 3 (-1) := by
  unfold Valid
  decide +kernel

def c6 : Cert := ⟨![![-103,-664,-326,242,239,-87,261],
    ![-664,-212,469,71,-389,99,189],
    ![-326,469,-307,395,14,254,35],
    ![242,71,395,-47,227,-19,884],
    ![239,-389,14,227,-120,146,-98],
    ![-87,99,254,-19,146,9,88],
    ![261,189,35,884,-98,88,-77]],
    ![3890,-1558,-4548,2281,-593,1677,-1378],![15573,0,17953,22692]⟩

lemma v6 : Valid c6 0 4 (1) := by
  unfold Valid
  decide +kernel

def c7 : Cert := ⟨![![-113,-62,-399,90,93,419,71],
    ![-62,-212,293,71,606,43,29],
    ![-399,293,-117,-177,129,-36,108],
    ![90,71,-177,-70,14,-98,-93],
    ![93,606,129,14,3,646,-19],
    ![419,43,-36,-98,646,-126,153],
    ![71,29,108,-93,-19,153,-40]],
    ![903,-2234,755,-1695,1179,-1091,1963],![7120,22692,4739,0]⟩

lemma v7 : Valid c7 0 4 (-1) := by
  unfold Valid
  decide +kernel

def c8 : Cert := ⟨![![-103,-326,-664,261,-87,239,242],
    ![-326,-307,469,35,254,14,395],
    ![-664,469,-212,189,99,-389,71],
    ![261,35,189,-77,88,-98,884],
    ![-87,254,99,88,9,146,-19],
    ![239,14,-389,-98,146,-120,227],
    ![242,395,71,884,-19,227,-47]],
    ![3890,-4548,-1558,-1378,1677,-593,2281],![22692,17953,0,15573]⟩

lemma v8 : Valid c8 0 5 (1) := by
  unfold Valid
  decide +kernel

def c9 : Cert := ⟨![![-113,-399,-62,71,419,93,90],
    ![-399,-117,293,108,-36,129,-177],
    ![-62,293,-212,29,43,606,71],
    ![71,108,29,-40,153,-19,-93],
    ![419,-36,43,153,-126,646,-98],
    ![93,129,606,-19,646,3,14],
    ![90,-177,71,-93,-98,14,-70]],
    ![903,755,-2234,1963,-1091,1179,-1695],![0,4739,22692,7120]⟩

lemma v9 : Valid c9 0 5 (-1) := by
  unfold Valid
  decide +kernel

def c10 : Cert := ⟨![![-103,-664,-326,-87,261,242,239],
    ![-664,-212,469,99,189,71,-389],
    ![-326,469,-307,254,35,395,14],
    ![-87,99,254,9,88,-19,146],
    ![261,189,35,88,-77,884,-98],
    ![242,71,395,-19,884,-47,227],
    ![239,-389,14,146,-98,227,-120]],
    ![3890,-1558,-4548,1677,-1378,2281,-593],![0,15573,22692,17953]⟩

lemma v10 : Valid c10 0 6 (1) := by
  unfold Valid
  decide +kernel

def c11 : Cert := ⟨![![-113,-62,-399,419,71,90,93],
    ![-62,-212,293,43,29,71,606],
    ![-399,293,-117,-36,108,-177,129],
    ![419,43,-36,-126,153,-98,646],
    ![71,29,108,153,-40,-93,-19],
    ![90,71,-177,-98,-93,-70,14],
    ![93,606,129,646,-19,14,3]],
    ![903,-2234,755,-1091,1963,-1695,1179],![22692,7120,0,4739]⟩

lemma v11 : Valid c11 0 6 (-1) := by
  unfold Valid
  decide +kernel

def c12 : Cert := ⟨![![-47,-299,-299,13,13,13,13],
    ![-299,50,-7,-75,42,-75,42],
    ![-299,-7,50,42,-75,42,-75],
    ![13,-75,42,24,-31,24,147],
    ![13,42,-75,-31,24,147,24],
    ![13,-75,42,24,147,24,-31],
    ![13,42,-75,147,24,-31,24]],
    ![-985,835,835,-159,-159,-159,-159],![112,112,112,112]⟩

lemma v12 : Valid c12 1 2 (1) := by
  unfold Valid
  decide +kernel

def c13 : Cert := ⟨![![46,296,296,-11,-11,-11,-11],
    ![296,-52,11,75,-40,75,-40],
    ![296,11,-52,-40,75,-40,75],
    ![-11,75,-40,-24,32,-24,-143],
    ![-11,-40,75,32,-24,-143,-24],
    ![-11,75,-40,-24,-143,-24,32],
    ![-11,-40,75,-143,-24,32,-24]],
    ![1009,-854,-854,162,162,162,162],![0,0,0,0]⟩

lemma v13 : Valid c13 1 2 (-1) := by
  unfold Valid
  decide +kernel

def c14 : Cert := ⟨![![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0]],
    ![0,0,0,0,0,0,0],![10000,0,0,0]⟩

lemma v14 : Valid c14 1 3 (1) := by
  unfold Valid
  decide +kernel

def c15 : Cert := ⟨![![-95,-320,-320,146,146,146,146],
    ![-320,-187,336,63,96,63,96],
    ![-320,336,-187,96,63,96,63],
    ![146,63,96,-52,106,-52,349],
    ![146,96,63,106,-52,349,-52],
    ![146,63,96,-52,349,-52,106],
    ![146,96,63,349,-52,106,-52]],
    ![2112,-1671,-1671,258,258,258,258],![0,10000,10000,10000]⟩

lemma v15 : Valid c15 1 3 (-1) := by
  unfold Valid
  decide +kernel

def c16 : Cert := ⟨![![-124,-528,-375,73,232,120,286],
    ![-528,-339,553,174,40,-136,-302],
    ![-375,553,-386,126,117,566,171],
    ![73,174,126,-46,211,1,-39],
    ![232,40,117,211,-278,1130,-224],
    ![120,-136,566,1,1130,48,139],
    ![286,-302,171,-39,-224,139,-170]],
    ![2301,429,-4047,3249,-1301,1741,-2614],![0,11102,29334,18331]⟩

lemma v16 : Valid c16 1 4 (1) := by
  unfold Valid
  decide +kernel

def c17 : Cert := ⟨![![-154,-411,-564,356,197,309,143],
    ![-411,-209,432,10,241,321,583],
    ![-564,432,-162,155,67,-285,13],
    ![356,10,155,-105,101,-152,1063],
    ![197,241,67,101,126,-107,73],
    ![309,321,-285,-152,-107,-199,173],
    ![143,583,13,1063,73,173,19]],
    ![3895,-5331,-855,-2492,2058,-984,3371],![29334,18232,0,11002]⟩

lemma v17 : Valid c17 1 4 (-1) := by
  unfold Valid
  decide +kernel

def c18 : Cert := ⟨![![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0]],
    ![0,0,0,0,0,0,0],![0,10000,0,0]⟩

lemma v18 : Valid c18 1 5 (1) := by
  unfold Valid
  decide +kernel

def c19 : Cert := ⟨![![-95,-320,-320,146,146,146,146],
    ![-320,-187,336,63,96,63,96],
    ![-320,336,-187,96,63,96,63],
    ![146,63,96,-52,106,-52,349],
    ![146,96,63,106,-52,349,-52],
    ![146,63,96,-52,349,-52,106],
    ![146,96,63,349,-52,106,-52]],
    ![2112,-1671,-1671,258,258,258,258],![10000,0,10000,10000]⟩

lemma v19 : Valid c19 1 5 (-1) := by
  unfold Valid
  decide +kernel

def c20 : Cert := ⟨![![-124,-528,-375,120,286,73,232],
    ![-528,-339,553,-136,-302,174,40],
    ![-375,553,-386,566,171,126,117],
    ![120,-136,566,48,139,1,1130],
    ![286,-302,171,139,-170,-39,-224],
    ![73,174,126,1,-39,-46,211],
    ![232,40,117,1130,-224,211,-278]],
    ![2301,429,-4047,1741,-2614,3249,-1301],![11102,0,18331,29334]⟩

lemma v20 : Valid c20 1 6 (1) := by
  unfold Valid
  decide +kernel

def c21 : Cert := ⟨![![-154,-411,-564,309,143,356,197],
    ![-411,-209,432,321,583,10,241],
    ![-564,432,-162,-285,13,155,67],
    ![309,321,-285,-199,173,-152,-107],
    ![143,583,13,173,19,1063,73],
    ![356,10,155,-152,1063,-105,101],
    ![197,241,67,-107,73,101,126]],
    ![3895,-5331,-855,-984,3371,-2492,2058],![18232,29334,11002,0]⟩

lemma v21 : Valid c21 1 6 (-1) := by
  unfold Valid
  decide +kernel

def c22 : Cert := ⟨![![-124,-375,-528,232,73,286,120],
    ![-375,-386,553,117,126,171,566],
    ![-528,553,-339,40,174,-302,-136],
    ![232,117,40,-278,211,-224,1130],
    ![73,126,174,211,-46,-39,1],
    ![286,171,-302,-224,-39,-170,139],
    ![120,566,-136,1130,1,139,48]],
    ![2301,-4047,429,-1301,3249,-2614,1741],![29334,18331,0,11102]⟩

lemma v22 : Valid c22 2 3 (1) := by
  unfold Valid
  decide +kernel

def c23 : Cert := ⟨![![-154,-564,-411,197,356,143,309],
    ![-564,-162,432,67,155,13,-285],
    ![-411,432,-209,241,10,583,321],
    ![197,67,241,126,101,73,-107],
    ![356,155,10,101,-105,1063,-152],
    ![143,13,583,73,1063,19,173],
    ![309,-285,321,-107,-152,173,-199]],
    ![3895,-855,-5331,2058,-2492,3371,-984],![0,11002,29334,18232]⟩

lemma v23 : Valid c23 2 3 (-1) := by
  unfold Valid
  decide +kernel

def c24 : Cert := ⟨![![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0]],
    ![0,0,0,0,0,0,0],![0,0,10000,0]⟩

lemma v24 : Valid c24 2 4 (1) := by
  unfold Valid
  decide +kernel

def c25 : Cert := ⟨![![-95,-320,-320,146,146,146,146],
    ![-320,-187,336,63,96,63,96],
    ![-320,336,-187,96,63,96,63],
    ![146,63,96,-52,106,-52,349],
    ![146,96,63,106,-52,349,-52],
    ![146,63,96,-52,349,-52,106],
    ![146,96,63,349,-52,106,-52]],
    ![2112,-1671,-1671,258,258,258,258],![10000,10000,0,10000]⟩

lemma v25 : Valid c25 2 4 (-1) := by
  unfold Valid
  decide +kernel

def c26 : Cert := ⟨![![-124,-375,-528,286,120,232,73],
    ![-375,-386,553,171,566,117,126],
    ![-528,553,-339,-302,-136,40,174],
    ![286,171,-302,-170,139,-224,-39],
    ![120,566,-136,139,48,1130,1],
    ![232,117,40,-224,1130,-278,211],
    ![73,126,174,-39,1,211,-46]],
    ![2301,-4047,429,-2614,1741,-1301,3249],![18331,29334,11102,0]⟩

lemma v26 : Valid c26 2 5 (1) := by
  unfold Valid
  decide +kernel

def c27 : Cert := ⟨![![-154,-564,-411,143,309,197,356],
    ![-564,-162,432,13,-285,67,155],
    ![-411,432,-209,583,321,241,10],
    ![143,13,583,19,173,73,1063],
    ![309,-285,321,173,-199,-107,-152],
    ![197,67,241,73,-107,126,101],
    ![356,155,10,1063,-152,101,-105]],
    ![3895,-855,-5331,3371,-984,2058,-2492],![11002,0,18232,29334]⟩

lemma v27 : Valid c27 2 5 (-1) := by
  unfold Valid
  decide +kernel

def c28 : Cert := ⟨![![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0]],
    ![0,0,0,0,0,0,0],![0,0,0,10000]⟩

lemma v28 : Valid c28 2 6 (1) := by
  unfold Valid
  decide +kernel

def c29 : Cert := ⟨![![-95,-320,-320,146,146,146,146],
    ![-320,-187,336,63,96,63,96],
    ![-320,336,-187,96,63,96,63],
    ![146,63,96,-52,106,-52,349],
    ![146,96,63,106,-52,349,-52],
    ![146,63,96,-52,349,-52,106],
    ![146,96,63,349,-52,106,-52]],
    ![2112,-1671,-1671,258,258,258,258],![10000,10000,10000,0]⟩

lemma v29 : Valid c29 2 6 (-1) := by
  unfold Valid
  decide +kernel

def c30 : Cert := ⟨![![-48,-121,-121,38,38,142,142],
    ![-121,-80,149,-63,216,40,-51],
    ![-121,149,-80,216,-63,-51,40],
    ![38,-63,216,73,-63,-181,105],
    ![38,216,-63,-63,73,105,-181],
    ![142,40,-51,-181,105,-78,147],
    ![142,-51,40,105,-181,147,-78]],
    ![1610,-1283,-1283,1673,1673,-1222,-1222],![0,10367,0,10367]⟩

lemma v30 : Valid c30 3 4 (1) := by
  unfold Valid
  decide +kernel

def c31 : Cert := ⟨![![-51,-210,-210,113,113,10,10],
    ![-210,-113,199,128,-116,25,151],
    ![-210,199,-113,-116,128,151,25],
    ![113,128,-116,-126,173,128,257],
    ![113,-116,128,173,-126,257,128],
    ![10,25,151,128,257,24,-37],
    ![10,151,25,257,128,-37,24]],
    ![580,-450,-450,-1406,-1406,1490,1490],![10367,0,10367,0]⟩

lemma v31 : Valid c31 3 4 (-1) := by
  unfold Valid
  decide +kernel

def c32 : Cert := ⟨![![-184,-829,-454,80,471,80,471],
    ![-829,-162,624,134,-236,134,-236],
    ![-454,624,-536,493,139,493,139],
    ![80,134,493,-11,31,-11,720],
    ![471,-236,139,31,-202,720,-202],
    ![80,134,493,-11,720,-11,31],
    ![471,-236,139,720,-202,31,-202]],
    ![3790,2370,-8342,5887,-4949,5887,-4949],![0,0,35818,35818]⟩

lemma v32 : Valid c32 3 5 (1) := by
  unfold Valid
  decide +kernel

def c33 : Cert := ⟨![![-156,-316,-691,444,53,444,53],
    ![-316,-508,579,91,580,91,580],
    ![-691,579,-133,-149,86,-149,86],
    ![444,91,-149,-174,350,-174,530],
    ![53,580,86,350,17,530,17],
    ![444,91,-149,-174,530,-174,350],
    ![53,580,86,530,17,350,17]],
    ![3776,-8356,2356,-4963,5873,-4963,5873],![35818,35818,0,0]⟩

lemma v33 : Valid c33 3 5 (-1) := by
  unfold Valid
  decide +kernel

def c34 : Cert := ⟨![![-26,-50,-50,59,56,56,59],
    ![-50,-39,74,-24,164,-27,-43],
    ![-50,74,-39,-43,-27,164,-24],
    ![59,-24,-43,-345,18,9,-364],
    ![56,164,-27,18,5,418,9],
    ![56,-27,164,9,418,5,18],
    ![59,-43,-24,-364,9,18,-345]],
    ![1138,-909,-909,215,120,120,215],![0,5896,5896,0]⟩

lemma v34 : Valid c34 3 6 (1) := by
  unfold Valid
  decide +kernel

def c35 : Cert := ⟨![![-30,-139,-139,27,31,31,27],
    ![-139,-72,124,61,-108,64,99],
    ![-139,124,-72,99,64,-108,61],
    ![27,61,99,314,45,-39,570],
    ![31,-108,64,45,-36,-212,-39],
    ![31,64,-108,-39,-212,-36,45],
    ![27,99,61,570,-39,45,314]],
    ![108,-76,-76,-63,32,32,-63],![5896,0,0,5896]⟩

lemma v35 : Valid c35 3 6 (-1) := by
  unfold Valid
  decide +kernel

def c36 : Cert := ⟨![![-26,-50,-50,56,59,59,56],
    ![-50,-39,74,-27,-43,-24,164],
    ![-50,74,-39,164,-24,-43,-27],
    ![56,-27,164,5,18,9,418],
    ![59,-43,-24,18,-345,-364,9],
    ![59,-24,-43,9,-364,-345,18],
    ![56,164,-27,418,9,18,5]],
    ![1138,-909,-909,120,215,215,120],![5896,0,0,5896]⟩

lemma v36 : Valid c36 4 5 (1) := by
  unfold Valid
  decide +kernel

def c37 : Cert := ⟨![![-30,-139,-139,31,27,27,31],
    ![-139,-72,124,64,99,61,-108],
    ![-139,124,-72,-108,61,99,64],
    ![31,64,-108,-36,45,-39,-212],
    ![27,99,61,45,314,570,-39],
    ![27,61,99,-39,570,314,45],
    ![31,-108,64,-212,-39,45,-36]],
    ![108,-76,-76,32,-63,-63,32],![0,5896,5896,0]⟩

lemma v37 : Valid c37 4 5 (-1) := by
  unfold Valid
  decide +kernel

def c38 : Cert := ⟨![![-184,-454,-829,471,80,471,80],
    ![-454,-536,624,139,493,139,493],
    ![-829,624,-162,-236,134,-236,134],
    ![471,139,-236,-202,31,-202,720],
    ![80,493,134,31,-11,720,-11],
    ![471,139,-236,-202,720,-202,31],
    ![80,493,134,720,-11,31,-11]],
    ![3790,-8342,2370,-4949,5887,-4949,5887],![35818,35818,0,0]⟩

lemma v38 : Valid c38 4 6 (1) := by
  unfold Valid
  decide +kernel

def c39 : Cert := ⟨![![-156,-691,-316,53,444,53,444],
    ![-691,-133,579,86,-149,86,-149],
    ![-316,579,-508,580,91,580,91],
    ![53,86,580,17,350,17,530],
    ![444,-149,91,350,-174,530,-174],
    ![53,86,580,17,530,17,350],
    ![444,-149,91,530,-174,350,-174]],
    ![3776,2356,-8356,5873,-4963,5873,-4963],![0,0,35818,35818]⟩

lemma v39 : Valid c39 4 6 (-1) := by
  unfold Valid
  decide +kernel

def c40 : Cert := ⟨![![-48,-121,-121,142,142,38,38],
    ![-121,-80,149,40,-51,-63,216],
    ![-121,149,-80,-51,40,216,-63],
    ![142,40,-51,-78,147,-181,105],
    ![142,-51,40,147,-78,105,-181],
    ![38,-63,216,-181,105,73,-63],
    ![38,216,-63,105,-181,-63,73]],
    ![1610,-1283,-1283,-1222,-1222,1673,1673],![10367,0,10367,0]⟩

lemma v40 : Valid c40 5 6 (1) := by
  unfold Valid
  decide +kernel

def c41 : Cert := ⟨![![-51,-210,-210,10,10,113,113],
    ![-210,-113,199,25,151,128,-116],
    ![-210,199,-113,151,25,-116,128],
    ![10,25,151,24,-37,128,257],
    ![10,151,25,-37,24,257,128],
    ![113,128,-116,128,257,-126,173],
    ![113,-116,128,257,128,173,-126]],
    ![580,-450,-450,1490,1490,-1406,-1406],![0,10367,0,10367]⟩

lemma v41 : Valid c41 5 6 (-1) := by
  unfold Valid
  decide +kernel

lemma all_certs (u v : I) (h : u < v) :
    (∃ p,Valid p u v 1) ∧ (∃ p,Valid p u v (-1)) := by
  fin_cases u <;> fin_cases v <;> norm_num at h
  · exact ⟨⟨_,v0⟩,⟨_,v1⟩⟩
  · exact ⟨⟨_,v2⟩,⟨_,v3⟩⟩
  · exact ⟨⟨_,v4⟩,⟨_,v5⟩⟩
  · exact ⟨⟨_,v6⟩,⟨_,v7⟩⟩
  · exact ⟨⟨_,v8⟩,⟨_,v9⟩⟩
  · exact ⟨⟨_,v10⟩,⟨_,v11⟩⟩
  · exact ⟨⟨_,v12⟩,⟨_,v13⟩⟩
  · exact ⟨⟨_,v14⟩,⟨_,v15⟩⟩
  · exact ⟨⟨_,v16⟩,⟨_,v17⟩⟩
  · exact ⟨⟨_,v18⟩,⟨_,v19⟩⟩
  · exact ⟨⟨_,v20⟩,⟨_,v21⟩⟩
  · exact ⟨⟨_,v22⟩,⟨_,v23⟩⟩
  · exact ⟨⟨_,v24⟩,⟨_,v25⟩⟩
  · exact ⟨⟨_,v26⟩,⟨_,v27⟩⟩
  · exact ⟨⟨_,v28⟩,⟨_,v29⟩⟩
  · exact ⟨⟨_,v30⟩,⟨_,v31⟩⟩
  · exact ⟨⟨_,v32⟩,⟨_,v33⟩⟩
  · exact ⟨⟨_,v34⟩,⟨_,v35⟩⟩
  · exact ⟨⟨_,v36⟩,⟨_,v37⟩⟩
  · exact ⟨⟨_,v38⟩,⟨_,v39⟩⟩
  · exact ⟨⟨_,v40⟩,⟨_,v41⟩⟩

lemma strict_bound {h : Mat} {δ : ℝ} (hb : Bounded h δ) (u v : I) :
    |h u v| < δ := by
  have lt (i j : I) (hij : i < j) : |h i j| < δ := by
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := all_certs i j hij
    have h₁ := bound_certificate hb hp
    have h₂ := bound_certificate hb hq
    norm_num at h₁ h₂
    exact abs_lt.mpr ⟨by linarith,h₁⟩
  rcases lt_trichotomy u v with hl|hl|hl
  · exact lt _ _ hl
  · rw [hl,hb.diag,abs_zero]
    exact hb.pos
  · rw [hb.symm]
    exact lt _ _ hl

end M323Aux

open M323Aux in
theorem verifiedM323 (hM322 : M322) (hM101 : M101) (hM301 : M301) : M323 := by
  intro X hX hcap hnear
  obtain ⟨σ,hσ⟩ := hnear
  let f : Mat := fun i j => dGram X (σ i) (σ j)
  let g : Mat := dGram reference7
  let h : Mat := fun i j => f i j - g i j
  have hf : Frame f := (frame hM301 _ hX).relabel σ
  have hg : Frame g := frame hM301 _ ref_design
  obtain ⟨⟨u,v⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : I × I => |h p.1 p.2|) Finset.univ_nonempty
  let δ := |h u v|
  have hb : ∀ i j, |h i j| ≤ δ := fun i j => hm (i,j) (Finset.mem_univ _)
  by_cases he : 0 < δ
  · have hd : Bounded h δ := by
      refine ⟨he,hb,fun i => ?_,fun i j => ?_,fun i => ?_,fun k => ?_,
        linear_bound hf hg round_bound h (fun _ _ => rfl) (hσ u v) hb⟩
      · simp only [h,hf.diag,hg.diag,sub_self]
      · simp only [h,hf.symm i j,hg.symm i j]
      · simp only [h,Finset.sum_sub_distrib,hf.center,hg.center,sub_self]
      · have hn : (activeRef k).1 ≠ (activeRef k).2 := by fin_cases k <;> decide
        have hn' := σ.injective.ne hn
        unfold h g
        rw [ref_active,sub_nonpos]
        rcases lt_or_gt_of_ne hn' with hl|hl
        · exact hcap _ _ hl
        · rw [hf.symm]
          exact hcap _ _ hl
    exact False.elim ((lt_irrefl δ) (strict_bound hd u v))
  apply (hM101 _ X reference7).1.mpr
  refine ⟨σ.symm,fun i j => ?_⟩
  have h0 := sub_eq_zero.mp (abs_nonpos_iff.mp
    ((hb (σ.symm i) (σ.symm j)).trans (not_lt.mp he)))
  simpa [f,g,dGram] using h0

end Sphere.Proofs
