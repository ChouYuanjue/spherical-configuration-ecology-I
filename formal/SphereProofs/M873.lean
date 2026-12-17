import SphereTasks.Part8C
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M873
open Polynomial Set
noncomputable section

private abbrev lo := (-1 : ℝ)
private abbrev hi := (0.3 : ℝ)
private theorem gap : lo < hi := by norm_num [lo,hi]
private abbrev Poly := Polynomial ℝ
private def NN (P : Poly) := ∀ t ∈ Icc lo hi, 0 ≤ P.eval t
private def lin (x : ℝ) : Poly := X - C x
private def left : Poly := lin lo
private def right : Poly := C hi-X

private theorem cont_nn {P : Poly} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, 0 ≤ P.eval t) : ∀ t ∈ Icc a b, 0 ≤ P.eval t := by
  rw [← closure_Ioo hab.ne]
  exact fun _ ht => closure_minimal (s:=Ioo a b) (t:={x | 0 ≤ P.eval x})
    (fun x hx => h x hx) (isClosed_le continuous_const P.continuous) ht

private theorem to_poly {d : ℕ} {p : ℝ → ℝ} (hp : cPoly d p) :
    ∃ P : Poly, P.natDegree ≤ d ∧ ∀ t, P.eval t = p t := by
  obtain ⟨c,hc⟩ := hp
  refine ⟨∑ i, C (c i) * X^i.val,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (by simp; omega)
  · intro t
    rw [hc]
    change (evalRingHom t) _ = _
    simp [map_sum]

private theorem small_div {P Q F : Poly} {m : ℕ} (h : P = F * Q) (hf : F ≠ 0)
    (hd : P.natDegree ≤ m) : Q.natDegree ≤ m-F.natDegree := by
  by_cases hq : Q = 0
  · simp [hq]
  rw [h,natDegree_mul hf hq] at hd
  omega

private theorem lin_degree (a : ℝ) : (lin a).natDegree = 1 := natDegree_X_sub_C _
private theorem lin_ne (a : ℝ) : lin a ≠ 0 := X_sub_C_ne_zero _
private theorem right_eq : right = -(lin hi) := by unfold right lin; ring
private theorem right_degree : right.natDegree = 1 := by rw [right_eq,natDegree_neg,lin_degree]
private theorem right_ne : right ≠ 0 := by rw [right_eq,neg_ne_zero]; exact lin_ne _

private theorem divide_left {P : Poly} (h : NN P) (hz : P.eval lo = 0) :
    ∃ Q : Poly, P = left * Q ∧ NN Q := by
  obtain ⟨Q,hq⟩ := dvd_iff_isRoot.mpr (show P.IsRoot lo from hz)
  refine ⟨Q,hq,cont_nn gap ?_⟩
  intro t ht
  have hp := h t ⟨ht.1.le,ht.2.le⟩
  rw [hq,eval_mul,eval_sub,eval_X,eval_C] at hp
  exact nonneg_of_mul_nonneg_right hp (sub_pos.mpr ht.1)

private theorem divide_right {P : Poly} (h : NN P) (hz : P.eval hi = 0) :
    ∃ Q : Poly, P = right * Q ∧ NN Q := by
  obtain ⟨Q,hq⟩ := dvd_iff_isRoot.mpr (show P.IsRoot hi from hz)
  have he : P = right * (-Q) := by rw [right_eq,neg_mul_neg]; exact hq
  refine ⟨-Q,he,cont_nn gap ?_⟩
  intro t ht
  have hp := h t ⟨ht.1.le,ht.2.le⟩
  rw [he,eval_mul] at hp
  exact nonneg_of_mul_nonneg_right hp (by simp [right,ht.2])

/-- The first quotient has opposite weak signs on the two sides of
    an interior root. Its continuity forces a second factor. -/
private theorem divide_mid {P : Poly} {a : ℝ} (h : NN P)
    (ha : a ∈ Ioo lo hi) (hz : P.eval a = 0) :
    ∃ Q : Poly, P = (lin a)^2 * Q ∧ NN Q := by
  obtain ⟨R,hr⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from hz)
  have hl : ∀ t ∈ Icc lo a, 0 ≤ (-R).eval t := by
    refine cont_nn ha.1 ?_
    intro t ht
    have hp := h t ⟨ht.1.le,ht.2.le.trans ha.2.le⟩
    rw [hr,eval_mul,eval_sub,eval_X,eval_C] at hp
    rw [eval_neg]
    exact nonneg_of_mul_nonneg_right (by rw [neg_mul_neg];exact hp)
      (neg_pos.mpr (sub_neg.mpr ht.2))
  have hu : ∀ t ∈ Icc a hi, 0 ≤ R.eval t := by
    refine cont_nn ha.2 ?_
    intro t ht
    have hp := h t ⟨ha.1.le.trans ht.1.le,ht.2.le⟩
    rw [hr,eval_mul,eval_sub,eval_X,eval_C] at hp
    exact nonneg_of_mul_nonneg_right hp (sub_pos.mpr ht.1)
  have hr0 : R.IsRoot a := by
    have he := hl a ⟨ha.1.le,le_rfl⟩
    rw [eval_neg] at he
    exact le_antisymm (neg_nonneg.mp he) (hu a ⟨le_rfl,ha.2.le⟩)
  obtain ⟨Q,hq⟩ := dvd_iff_isRoot.mpr hr0
  have he : P = (lin a)^2 * Q := by rw [hr,hq,pow_two,mul_assoc];rfl
  have hpos (t : ℝ) (ht : t ∈ Icc lo hi) (hne : t ≠ a) : 0 ≤ Q.eval t := by
    have hp := h t ht
    rw [he,eval_mul,eval_pow] at hp
    exact nonneg_of_mul_nonneg_right hp (sq_pos_of_ne_zero (by simp [lin,hne,sub_eq_zero]))
  refine ⟨Q,he,fun t ht => ?_⟩
  by_cases hta : t = a
  · subst t
    exact cont_nn (P:=Q) ha.1 (fun s hs =>
      hpos s ⟨hs.1.le,hs.2.le.trans ha.2.le⟩ hs.2.ne) a ⟨ha.1.le,le_rfl⟩
  exact hpos t ht hta

private def Cert (m : ℕ) (P : Poly) : Prop :=
  ∃ (n : ℕ) (g h : Fin n → ℝ → ℝ), (∀ i, cPoly m (g i) ∧ cPoly m (h i)) ∧
    ∀ t, P.eval t = (1+t)*(∑ i, g i t ^ 2) + (0.3-t)*(∑ i, h i t ^ 2)

private theorem Cert.add {m : ℕ} {P Q : Poly} (hp : Cert m P) (hq : Cert m Q) :
    Cert m (P+Q) := by
  obtain ⟨n,g,h,hg,he⟩ := hp
  obtain ⟨r,a,b,ha,hf⟩ := hq
  refine ⟨n+r,Fin.append g a,Fin.append h b,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa using hg j
    | right j => simpa using ha j
  · intro t
    simp only [eval_add,he,hf,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
    ring

private theorem scale_poly {m : ℕ} (P : Poly) (hp : P.natDegree ≤ m) (u : ℝ) :
    cPoly m (fun t => u * P.eval t) := by
  refine ⟨fun i => u * P.coeff i.val,?_⟩
  intro t
  have h := congrArg (evalRingHom t) (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp))
  simp only [map_sum,map_mul,map_pow,coe_evalRingHom,eval_C,eval_X] at h
  change u * P.eval t = ∑ i : Fin (m+1), u * P.coeff i.val * t^i.val
  rw [h,Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => u * P.coeff i * t^i)]
  simp only [mul_assoc]

private theorem linear_nn {P : Poly} (hp : NN P) (hd : P.natDegree ≤ 1) :
    ∃ u v : ℝ, ∀ t, P.eval t = (1+t)*u^2 + (0.3-t)*v^2 := by
  let a := P.eval hi / (hi-lo)
  let b := P.eval lo / (hi-lo)
  have ha : 0 ≤ a := div_nonneg (hp hi ⟨gap.le,le_rfl⟩) (sub_nonneg.mpr gap.le)
  have hb : 0 ≤ b := div_nonneg (hp lo ⟨le_rfl,gap.le⟩) (sub_nonneg.mpr gap.le)
  refine ⟨Real.sqrt a,Real.sqrt b,fun t => ?_⟩
  rw [Real.sq_sqrt ha,Real.sq_sqrt hb]
  have he (t : ℝ) : P.eval t = P.coeff 1 * t + P.coeff 0 := by
    have h := eq_X_add_C_of_degree_le_one (show P.degree ≤ 1 by
      exact P.degree_le_natDegree.trans (by exact_mod_cast hd))
    conv_lhs => rw [h]
    simp
  unfold a b
  rw [he,he,he]
  unfold hi lo
  ring

private theorem atom {P Q : Poly} {m : ℕ} (hp : NN P) (hd : P.natDegree ≤ 1)
    (hq : Q.natDegree ≤ m) : Cert m (P * Q^2) := by
  obtain ⟨u,v,h⟩ := linear_nn hp hd
  refine ⟨1,fun _ t => u*Q.eval t,fun _ t => v*Q.eval t,
    fun _ => ⟨scale_poly Q hq u,scale_poly Q hq v⟩,?_⟩
  intro t
  simp [h]
  ring

private theorem linear_cert {P : Poly} {m : ℕ} (hp : NN P)
    (hd : P.natDegree ≤ 1) : Cert m P := by
  simpa using (atom hp hd (show (1 : Poly).natDegree ≤ m by simp))

private theorem mixed {P : Poly} (hp : NN P) (hd : P.natDegree ≤ 1) :
    Cert 1 (left*right*P) := by
  obtain ⟨u,v,h⟩ := linear_nn hp hd
  refine ⟨1,fun _ t => v*right.eval t,fun _ t => u*left.eval t,
    fun _ => ⟨scale_poly right right_degree.le v,scale_poly left (lin_degree lo).le u⟩,?_⟩
  intro t
  simp [h,left,right,lin,lo,hi]
  ring

private theorem take_min {P : Poly} (hp : NN P) :
    ∃ (c : ℝ) (Q : Poly), P = C c + Q ∧ 0 ≤ c ∧ NN Q ∧ Q.natDegree ≤ P.natDegree ∧
      ∃ x ∈ Icc lo hi, Q.eval x = 0 := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr gap.le) P.continuous.continuousOn
  refine ⟨P.eval x,P-C (P.eval x),by ring,hp x hx,?_,?_,x,hx,by simp⟩
  · intro t ht
    rw [eval_sub,eval_C]
    exact sub_nonneg.mpr (hm ht)
  · exact (natDegree_sub_le _ _).trans (by simp)

private theorem endpoint_product {F P : Poly} (hf : F = left ∨ F = right)
    (hp : NN P) (hd : P.natDegree ≤ 0) : NN (F*P) ∧ (F*P).natDegree ≤ 1 := by
  have hn : F.natDegree = 1 := by
    rcases hf with rfl|rfl
    · exact lin_degree _
    · exact right_degree
  refine ⟨?_,natDegree_mul_le.trans (by omega)⟩
  intro t ht
  rw [eval_mul]
  refine mul_nonneg ?_ (hp t ht)
  rcases hf with rfl|rfl
  · rw [left,lin,eval_sub,eval_X,eval_C]; exact sub_nonneg.mpr ht.1
  · simpa [right] using ht.2

private theorem edge_cert {F P : Poly} (hf : F = left ∨ F = right)
    (hp : NN P) (hd : P.natDegree ≤ 2) : Cert 1 (F*P) := by
  obtain ⟨c,Q,he,hc,hq,hdeg,x,hx,hz⟩ := take_min hp
  have hq2 := hdeg.trans hd
  rw [he,mul_add]
  have hcn : NN (C c) := fun t _ => by simpa using hc
  obtain ⟨hn,hl⟩ := endpoint_product hf hcn (by simp)
  apply (linear_cert hn hl).add
  rcases hx.1.eq_or_lt with rfl|h1
  · obtain ⟨R,hr,hrn⟩ := divide_left hq hz
    have hd' : R.natDegree ≤ 1 := by
      simpa only [left,lin_degree] using small_div hr (lin_ne lo) hq2
    rcases hf with rfl|rfl
    · rw [hr,show left*(left*R) = R*left^2 by ring]
      exact atom hrn hd' (lin_degree lo).le
    · rw [hr,show right*(left*R) = left*right*R by ring]
      exact mixed hrn hd'
  rcases hx.2.eq_or_lt with rfl|h2
  · obtain ⟨R,hr,hrn⟩ := divide_right hq hz
    have hd' : R.natDegree ≤ 1 := by
      simpa only [right_degree] using small_div hr right_ne hq2
    rcases hf with rfl|rfl
    · rw [hr,← mul_assoc]
      exact mixed hrn hd'
    · rw [hr,show right*(right*R) = R*right^2 by ring]
      exact atom hrn hd' right_degree.le
  obtain ⟨R,hr,hrn⟩ := divide_mid hq ⟨h1,h2⟩ hz
  have hd' : R.natDegree ≤ 0 := by
    simpa [natDegree_pow,lin_degree] using small_div hr (pow_ne_zero 2 (lin_ne x)) hq2
  obtain ⟨hr0,hr1⟩ := endpoint_product hf hrn hd'
  rw [hr,show F*(lin x^2*R) = F*R*lin x^2 by ring]
  exact atom hr0 hr1 (lin_degree x).le

/-- The degree-three interval certificate follows by removing the minimum.
    A remaining zero is an endpoint or contributes a square. -/
private theorem cubic_cert {P : Poly} (hp : NN P) (hd : P.natDegree ≤ 3) : Cert 1 P := by
  obtain ⟨c,Q,he,hc,hq,hdeg,x,hx,hz⟩ := take_min hp
  have hq3 := hdeg.trans hd
  rw [he]
  have hcn : NN (C c) := fun t _ => by simpa using hc
  apply (linear_cert hcn (by simp)).add
  rcases hx.1.eq_or_lt with rfl|h1
  · obtain ⟨R,hr,hrn⟩ := divide_left hq hz
    rw [hr]
    exact edge_cert (Or.inl rfl) hrn (by
      simpa only [left,lin_degree] using small_div hr (lin_ne lo) hq3)
  rcases hx.2.eq_or_lt with rfl|h2
  · obtain ⟨R,hr,hrn⟩ := divide_right hq hz
    rw [hr]
    exact edge_cert (Or.inr rfl) hrn (by
      simpa only [right_degree] using small_div hr right_ne hq3)
  obtain ⟨R,hr,hrn⟩ := divide_mid hq ⟨h1,h2⟩ hz
  have hd' : R.natDegree ≤ 1 := by
    simpa [natDegree_pow,lin_degree] using small_div hr (pow_ne_zero 2 (lin_ne x)) hq3
  rw [hr,mul_comm]
  exact atom hrn hd' (lin_degree x).le
private def score (X : Points 8) (v : E) := ∑ i,⟪v,X i⟫^2

/-- Count each choice of an edge and a third vertex once. -/
private theorem regroup (F : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), ∑ k ∈ Finset.univ.filter (j < ·),
      (F i j k + F i k j + F j k i)) =
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), F i j k := by
  let A := fun i j k : Fin 8 => if i < j ∧ j < k then F i j k else 0
  let B := fun i j k : Fin 8 => if i < k ∧ k < j then F i j k else 0
  let C := fun i j k : Fin 8 => if k < i ∧ i < j then F i j k else 0
  have hb : (∑ i, ∑ j, ∑ k,B i k j) = ∑ i, ∑ j, ∑ k,B i j k :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hc : (∑ i, ∑ j, ∑ k,C j k i) = ∑ i, ∑ j, ∑ k,C i j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h (i j k : Fin 8) :
      A i j k + B i j k + C i j k =
        if i < j ∧ k ≠ i ∧ k ≠ j then F i j k else 0 := by
    unfold A B C
    split_ifs <;> try omega
    all_goals simp
  simp only [Finset.sum_add_distrib,Finset.sum_filter,Finset.ite_sum_zero,← ite_and]
  change (∑ i, ∑ j, ∑ k,A i j k) + (∑ i, ∑ j, ∑ k,B i k j) +
    (∑ i, ∑ j, ∑ k,C j k i) = _
  rw [hb,hc]
  simp only [← Finset.sum_add_distrib,h]

private theorem collect (X : Points 8) (f : ℝ → ℝ → ℝ → ℝ) :
    cTriangles (fun a b c => f a b c + f b a c + f c a b) X =
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
        f ⟪X i,X j⟫ ⟪X i,X k⟫ ⟪X j,X k⟫ := by
  rw [← regroup (fun i j k => f ⟪X i,X j⟫ ⟪X i,X k⟫ ⟪X j,X k⟫)]
  unfold cTriangles
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm (X j) (X k),real_inner_comm (X i) (X j),real_inner_comm (X i) (X k)]

private theorem drop_two {i j : Fin 8} (hij : i < j) (g : Fin 8 → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),g k) =
    (∑ k,g k) - g i - g j := by
  rw [show Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j) = (Finset.univ.erase i).erase j by
    ext k; simp [and_comm]]
  rw [Finset.sum_erase_eq_sub (by simp [Ne.symm hij.ne] : j ∈ Finset.univ.erase i),
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]

private theorem local_sum (X : Points 8) (hx : UnitPoints X)
    (σ : ℝ) (hs : Sign σ) (p : ℝ → ℝ) :
    cTriangles (cLocal σ p) X =
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
        p ⟪X i,X j⟫ * (73/25*‖X i + σ • X j‖^2 - score X (X i + σ • X j)) := by
  let f := fun t u v : ℝ => p t * ((1+σ*t)*(73/25-1-σ*t)/3 - (u+σ*v)^2)
  unfold cLocal
  rw [collect X f]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij := (Finset.mem_filter.mp hj).2
  let w := X i + σ • X j
  let t := ⟪X i,X j⟫
  let a := (1+σ*t)*(73/25-1-σ*t)/3
  have he (k) : f t ⟪X i,X k⟫ ⟪X j,X k⟫ = p t * (a-⟪w,X k⟫^2) := by
    simp only [f,w,inner_add_left,real_inner_smul_left,a]
  change (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
    f t ⟪X i,X k⟫ ⟪X j,X k⟫) = p t * (73/25*‖w‖^2 - score X w)
  rw [drop_two hij]
  simp only [he,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have h1 : ⟪w,X i⟫ = 1+σ*t := by
    simp [w,t,inner_add_left,real_inner_smul_left,real_inner_comm (X i) (X j),hx i]
  have h2 : ⟪w,X j⟫ = t+σ := by
    simp [w,t,inner_add_left,real_inner_smul_left,hx j]
  have h3 : ‖w‖^2 = 2*(1+σ*t) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; unfold w
    rw [inner_add_right,real_inner_smul_right,h1,h2]
    rcases hs with rfl|rfl <;> ring
  rw [h1,h2,h3]
  unfold score a
  rcases hs with rfl|rfl <;> ring

private theorem edge_range {X : Points 8} (hx : UnitPoints X) (hm : MaxLe X 0.3)
    {i j : Fin 8} (hij : i < j) : ⟪X i,X j⟫ ∈ Set.Icc (-1:ℝ) 0.3 := by
  have h := abs_real_inner_le_norm (X i) (X j)
  rw [hx i,hx j,mul_one] at h
  exact ⟨(abs_le.mp h).1,hm i j hij⟩


private def A : ℝ := (73+Real.sqrt 1729)/200
private def B : ℝ := (73-Real.sqrt 1729)/200
private def s := Real.sqrt A
private def t := Real.sqrt B
private def u := Real.sqrt (1-A)
private def v := Real.sqrt (1-B)

private theorem arange : 0.57 < A ∧ A < 0.58 := by
  have h1 : 41 < Real.sqrt 1729 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 1729 < 42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold A
  constructor <;> linarith

private theorem brange : 0.15 < B ∧ B < 0.16 := by
  have h1 : 41 < Real.sqrt 1729 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 1729 < 42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold B
  constructor <;> linarith

private theorem aplus : A+B = 0.73 := by unfold A B; ring
private theorem atimes : A*B = 0.09 := by
  unfold A B
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1729)]
private theorem ss : s^2 = A := Real.sq_sqrt (by linarith [arange])
private theorem tt : t^2 = B := Real.sq_sqrt (by linarith [brange])
private theorem uu : u^2 = 1-A := Real.sq_sqrt (by linarith [arange])
private theorem vv : v^2 = 1-B := Real.sq_sqrt (by linarith [brange])
private theorem st : s*t = hi := by
  unfold s t hi
  rw [← Real.sqrt_mul (by linarith [arange] : 0 ≤ A), atimes,
    show (0.09:ℝ) = 0.3^2 by norm_num,Real.sqrt_sq (by norm_num)]
private theorem uv : u*v = 0.6 := by
  unfold u v
  rw [← Real.sqrt_mul (by linarith [arange] : 0 ≤ 1-A),
    show (1-A)*(1-B) = 0.6^2 by nlinarith only [atimes,aplus],Real.sqrt_sq (by norm_num)]

private theorem ref_eq : cReference = ![xyz u 0 s, xyz (-u) 0 s, xyz 0 v t, xyz 0 (-v) t,
    xyz 0 u (-s), xyz 0 (-u) (-s), xyz v 0 (-t), xyz (-v) 0 (-t)] := rfl

private theorem coords (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  ring

private theorem ref_score (x : E) :
    73/25*‖x‖^2 - score cReference x = 19/50*(x 0^2+x 1^2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [score,Fin.sum_univ_three,Fin.sum_univ_eight,ref_eq,coords,xyz]
  ring_nf
  rw [ss,tt,uu,vv]
  linear_combination (2*x 0^2+2*x 1^2-4*x 2^2)*aplus

private theorem force (hM871 : M871) {σ : ℝ} (hs : Sign σ) {p : ℝ → ℝ}
    (hp : ∀ a ∈ Icc lo hi, 0 ≤ p a)
    (hz : cTriangles (cLocal σ p) cReference = 0)
    (i j : Fin 8) (hij : i < j)
    (hd : cReference i 0 + σ*cReference j 0 ≠ 0 ∨
      cReference i 1 + σ*cReference j 1 ≠ 0) :
    p ⟪cReference i,cReference j⟫ = 0 := by
  let y (i j : Fin 8) := cReference i + σ • cReference j
  let w (i j : Fin 8) := p ⟪cReference i,cReference j⟫ * (19/50*((y i j) 0^2+(y i j) 1^2))
  have hn (i j : Fin 8) (hij : i < j) : 0 ≤ w i j :=
    mul_nonneg (hp _ (edge_range hM871.1.2 hM871.2.2.1 hij)) (by positivity)
  rw [local_sum cReference hM871.1.2 σ hs p] at hz
  simp only [ref_score] at hz
  change (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), w i j) = 0 at hz
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    (fun j hj => hn i j (Finset.mem_filter.mp hj).2))).mp hz i (Finset.mem_univ _)
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
    hn i j (Finset.mem_filter.mp hj).2)).mp hsum j (by simpa using hij)
  have hd' : (y i j) 0 ≠ 0 ∨ (y i j) 1 ≠ 0 := by simpa [y] using hd
  have hv : 0 < (19/50)*((y i j) 0^2+(y i j) 1^2) := by
    rcases hd' with h|h <;> positivity
  exact (mul_eq_zero.mp he).resolve_right hv.ne'

private theorem un : u ≠ 0 := fun h => by have e := uu; rw [h] at e; linarith [arange]
private theorem vn : v ≠ 0 := fun h => by have e := vv; rw [h] at e; linarith [brange]

private theorem common_roots (hM871 : M871) {σ : ℝ} (hs : Sign σ) {p : ℝ → ℝ}
    (hp : ∀ a ∈ Icc lo hi, 0 ≤ p a) (hz : cTriangles (cLocal σ p) cReference = 0) :
    p hi = 0 ∧ p (-0.9) = 0 ∧ p (-A) = 0 ∧ p (-B) = 0 := by
  have h := force hM871 hs hp hz
  have he : u + σ*(-v) ≠ 0 := by
    intro e
    have hu : u^2 = (σ*v)^2 := by rw [show u = σ*v by linarith]
    have hσ : σ^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
    rw [mul_pow,hσ,one_mul,uu,vv] at hu
    linarith [arange,brange]
  have h1 := h 0 2 (by decide) (Or.inl (by simpa [ref_eq,xyz] using un))
  have h2 := h 0 7 (by decide) (Or.inl (by simpa [ref_eq,xyz] using he))
  have h3 := h 0 4 (by decide) (Or.inl (by simpa [ref_eq,xyz] using un))
  have h4 := h 2 6 (by decide) (Or.inr (by simpa [ref_eq,xyz] using vn))
  simp [coords,ref_eq,xyz,← sq,ss,tt,st,uv] at h1 h2 h3 h4
  refine ⟨h1,?_,h3,h4⟩
  simpa [hi,show (-0.6:ℝ) + -0.3 = -0.9 by norm_num] using h2

private theorem other_roots (hM871 : M871) {p : ℝ → ℝ}
    (hp : ∀ a ∈ Icc lo hi, 0 ≤ p a) (hz : cTriangles (cLocal (-1) p) cReference = 0) :
    p (2*A-1) = 0 ∧ p (2*B-1) = 0 := by
  have h := force hM871 (Or.inr rfl) hp hz
  have h1 := h 0 1 (by decide) (Or.inl (by simp [ref_eq,xyz];exact fun h => un (by linarith)))
  have h2 := h 2 3 (by decide) (Or.inr (by simp [ref_eq,xyz];exact fun h => vn (by linarith)))
  simp [coords,ref_eq,xyz,← sq,ss,tt,uu,vv] at h1 h2
  constructor
  · rw [show 2*A-1 = A-1+A by ring]
    exact h1
  · rw [show 2*B-1 = B-1+B by ring]
    exact h2

private theorem strip {P : Poly} {a : ℝ} (h : NN P) (ha : a ∈ Ioo lo hi) (hz : P.eval a = 0) :
    ∃ Q : Poly, P = lin a ^ 2 * Q ∧ NN Q ∧ Q.natDegree ≤ P.natDegree - 2 ∧
      ∀ x, x ≠ a → P.eval x = 0 → Q.eval x = 0 := by
  obtain ⟨Q,he,hn⟩ := divide_mid h ha hz
  refine ⟨Q,he,hn,?_,?_⟩
  · simpa [natDegree_pow,lin_degree] using small_div he (pow_ne_zero _ (lin_ne a)) le_rfl
  · intro x hx hpx
    rw [he,eval_mul,eval_pow,lin,eval_sub,eval_X,eval_C] at hpx
    exact (mul_eq_zero.mp hpx).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hx))

private theorem factor {d : ℕ} {σ : ℝ} {p : ℝ → ℝ}
    (hM871 : M871) (hs : Sign σ) (hp : cWeight d p)
    (hz : cTriangles (cLocal σ p) cReference = 0) :
    ∃ Q : Poly, NN Q ∧ Q.natDegree ≤ 2*d-9 ∧
      (∀ x, x ≠ hi → x ≠ -0.9 → x ≠ -A → x ≠ -B → p x = 0 → Q.eval x = 0) ∧
      ∀ x, p x = (0.3-x)*(x+0.9)^2*(x^2+0.73*x+0.09)^2 * Q.eval x := by
  obtain ⟨P,hd,he⟩ := to_poly hp.1
  have hn : NN P := fun x hx => by rw [he]; exact hp.2 x hx
  obtain ⟨h1,h2,h3,h4⟩ := common_roots hM871 hs hp.2 hz
  obtain ⟨Q,eQ,nQ⟩ := divide_right hn (by rwa [he])
  have hQ : Q.natDegree ≤ 2*d-3 := by
    have h := small_div eQ right_ne hd
    rw [right_degree] at h
    omega
  have zQ (x) (hx : x ≠ hi) (hz : p x = 0) : Q.eval x = 0 := by
    rw [← he,eQ,eval_mul,right,eval_sub,eval_C,eval_X] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hx))
  have ha := arange
  have hb := brange
  obtain ⟨R,eR,nR,hR,zR⟩ := strip nQ (a:=-0.9) (by norm_num [lo,hi])
    (zQ _ (by norm_num [hi]) h2)
  obtain ⟨S,eS,nS,hS,zS⟩ := strip nR (a:=-A) (by unfold lo hi; constructor <;> linarith)
    (zR _ (by linarith) (zQ _ (by unfold hi;linarith) h3))
  obtain ⟨T,eT,nT,hT,zT⟩ := strip nS (a:=-B) (by unfold lo hi; constructor <;> linarith)
    (zS _ (by linarith) (zR _ (by linarith) (zQ _ (by unfold hi;linarith) h4)))
  refine ⟨T,nT,by omega,fun x hq hr hs ht hz => zT _ ht (zS _ hs (zR _ hr (zQ _ hq hz))),?_⟩
  intro x
  rw [← he,eQ,eR,eS,eT]
  simp only [lin,right,eval_mul,eval_pow,eval_sub,eval_C,eval_X,sub_neg_eq_add]
  have he' : x^2+0.73*x+0.09 = (x+A)*(x+B) := by rw [← aplus,← atimes]; ring
  rw [he']
  unfold hi
  ring

end

end M873

theorem verifiedM873 (hM871 : M871) (hM872 : M872) : M873 := by
  intro d p q hlo hhi hp hq hz hw
  constructor
  · obtain ⟨Q,hn,hd,hroot,hval⟩ :=
      M873.factor hM871 (Or.inr rfl : Sign (-1)) hq hw
    obtain ⟨ha,hb⟩ := M873.other_roots hM871 hq.2 hw
    have hA := M873.arange
    have hB := M873.brange
    have qa : Q.eval (2*M873.A-1) = 0 :=
      hroot _ (by unfold M873.hi; linarith) (by linarith) (by linarith) (by linarith) ha
    have qb : Q.eval (2*M873.B-1) = 0 :=
      hroot _ (by unfold M873.hi; linarith) (by linarith) (by linarith) (by linarith) hb
    obtain ⟨R,er,nr,dr,zr⟩ := M873.strip hn
      (by unfold M873.lo M873.hi; constructor <;> linarith) qa
    obtain ⟨S,es,_⟩ := M873.divide_mid nr (a:=2*M873.B-1)
      (by unfold M873.lo M873.hi; constructor <;> linarith) (zr _ (by linarith) qb)
    have hs : S = 0 := by
      by_contra h
      rw [es,Polynomial.natDegree_mul (pow_ne_zero 2 (M873.lin_ne _)) h,
        Polynomial.natDegree_pow,M873.lin_degree] at dr
      omega
    intro x
    rw [hval,er,es,hs,mul_zero,mul_zero,Polynomial.eval_zero,mul_zero]
  · obtain ⟨P,hn,hd,_,hval⟩ :=
      M873.factor hM871 (Or.inl rfl : Sign 1) hp hz
    have hr : M873.Cert (d-5) P := by
      rcases (by omega : d = 5 ∨ d = 6) with rfl|rfl
      · exact M873.linear_cert hn (by omega)
      · exact M873.cubic_cert hn (by omega)
    obtain ⟨m,g,h,hpol,he⟩ := hr
    exact ⟨m,g,h,hpol,fun x => by rw [hval,he]⟩

end Sphere.Proofs
