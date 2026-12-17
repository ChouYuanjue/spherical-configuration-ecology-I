import SphereTasks.Part1B
import SphereTasks.Part6
import SphereTasks.Part8C
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M872
open scoped RealInnerProductSpace
noncomputable section

private def entry (X : Points 8) (a b : Fin 3) := ∑ i,X i a * X i b
private def err (X : Points 8) (a b : Fin 3) := entry X a b - if a = b then (8:ℝ)/3 else 0
private def traceless (v : E) (a b : Fin 3) := v a * v b - if a = b then ‖v‖^2/3 else 0
private def score (X : Points 8) (v : E) := ∑ i,⟪v,X i⟫^2

private theorem norm2 (v : E) : ∑ a,v a * v a = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [pow_two]

private theorem trace (X : Points 8) (hx : UnitPoints X) : ∑ a,entry X a a = 8 := by
  unfold entry
  rw [Finset.sum_comm]
  unfold UnitPoints at hx
  simp [norm2,hx]

private theorem score_eq (X : Points 8) (v : E) :
    ∑ a, ∑ b, entry X a b * (v a * v b) = score X v := by
  unfold entry score
  simp only [Finset.sum_mul]
  rw [show (∑ a, ∑ b, ∑ i,X i a * X i b * (v a * v b)) =
    ∑ i, ∑ a, ∑ b,X i a * X i b * (v a * v b) by
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply,pow_two,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [RCLike.inner_apply]
  ring

private theorem pair (X : Points 8) (v : E) (hx : UnitPoints X) :
    ∑ a, ∑ b, err X a b * traceless v a b = score X v - (8/3)*‖v‖^2 := by
  have ht := trace X hx
  have hs := score_eq X v
  have hn := norm2 v
  simp [Fin.sum_univ_three,err,traceless] at ht hs hn ⊢
  linear_combination hs - (‖v‖^2/3)*ht - (8/3)*hn

private theorem trunc_sq (v : E) :
    ∑ a, ∑ b, (traceless v a b)^2 = (2/3)*‖v‖^4 := by
  have hn := norm2 v
  simp [Fin.sum_univ_three,traceless] at hn ⊢
  rw [show ‖v‖^4 = (‖v‖^2)^2 by ring,← hn]
  ring

private theorem frame_bound (hM122 : M122) {X : Points 8} (hx : UnitPoints X)
    (hm : moment X 2 ≤ 16787/2500) (v : E) : score X v ≤ (73/25)*‖v‖^2 := by
  have he : ∑ a, ∑ b, (err X a b)^2 ≤ 361/3750 := by
    have h := (hM122 _ _ hx).2
    norm_num at h
    have he' : frameError X = ∑ a, ∑ b, (err X a b)^2 := by
      norm_num [frameError,err,entry]
    linarith only [he',h,hm]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => err X p.1 p.2) (fun p => traceless v p.1 p.2)
  simp only [Fintype.sum_prod_type] at hs
  rw [pair X v hx,trunc_sq] at hs
  have h := hs.trans (mul_le_mul_of_nonneg_right he (by positivity))
  have hpos : 0 ≤ (19/75)*‖v‖^2 := by positivity
  by_contra! hbad
  have hp : (19/75)*‖v‖^2 < score X v - (8/3)*‖v‖^2 := by linarith
  nlinarith only [h,pow_lt_pow_left₀ hp hpos (by decide : 2 ≠ 0)]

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

private theorem local_nonneg (hM122 : M122) {X : Points 8} (hx : UnitPoints X)
    (hm : MaxLe X 0.3) (h2 : moment X 2 ≤ 16787/2500) {σ : ℝ} (hs : Sign σ)
    {p : ℝ → ℝ} (hp : ∀ t ∈ Set.Icc (-1) 0.3, 0 ≤ p t) :
    0 ≤ cTriangles (cLocal σ p) X := by
  rw [local_sum X hx σ hs]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
    mul_nonneg (hp _ (edge_range hx hm (Finset.mem_filter.mp hj).2))
      (sub_nonneg.mpr (frame_bound hM122 hx h2 _))

private theorem gram_det {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ 1 + 2*⟪x,y⟫*⟪x,z⟫*⟪y,z⟫ - ⟪x,y⟫^2 - ⟪x,z⟫^2 - ⟪y,z⟫^2 := by
  let u := y - ⟪x,y⟫ • x
  let v := z - ⟪x,z⟫ • x
  have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mpr
    (abs_real_inner_le_norm u v)
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq] at h
  simp only [u,v,inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm x z,real_inner_comm x y,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx,hy,hz] at h
  nlinarith only [h]

private def raw (k i j : ℕ) (a b c : ℝ) :=
  ((1-a^2)^k/6)*(a^i*a^j) + ((1-b^2)^k/6)*(b^i*b^j) +
  ((1-c^2)^k/6)*(c^i*c^j) + projectedPower a b c k*(a^i*b^j) +
  projectedPower a c b k*(a^i*c^j) + projectedPower b c a k*(b^i*c^j)

private theorem polarized (k i j : ℕ) (a b c : ℝ) :
    cKernelPair k i j a b c = (raw k i j a b c + raw k j i a b c)/2 := by
  norm_num [cKernelPair,triKernel,raw]
  ring

private theorem tri_eq (k : ℕ) (p : ℝ → ℝ) (a b c : ℝ) :
    triKernel 8 k p 0 a b c =
    ((1-a^2)^k/6)*(p a*p a) + ((1-b^2)^k/6)*(p b*p b) +
    ((1-c^2)^k/6)*(p c*p c) + projectedPower a b c k*(p a*p b) +
    projectedPower a c b k*(p a*p c) + projectedPower b c a k*(p b*p c) := by
  norm_num [triKernel]
  ring

private theorem rank_one {m : ℕ} (k : ℕ) (z : Fin m → ℝ) (a b c : ℝ) :
    ∑ i, ∑ j, z i * z j * cKernelPair k i.val j.val a b c =
      triKernel 8 k (fun t => ∑ i, z i * t^i.val) 0 a b c := by
  let M := fun i j : Fin m => z i * z j * raw k i.val j.val a b c
  have aux (i j : Fin m) :
      z i * z j * cKernelPair k i.val j.val a b c = (M i j + M j i)/2 := by
    rw [polarized]
    unfold M
    ring
  have sym : (∑ i, ∑ j, M j i) = ∑ i, ∑ j, M i j := Finset.sum_comm
  simp only [aux,← Finset.sum_div,Finset.sum_add_distrib,sym,add_self_div_two]
  rw [tri_eq]
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold M raw
  ring

open scoped MatrixOrder in
private theorem factor {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (hC : C.PosSemidef) :
    ∃ z : Fin m → Fin m → ℝ, ∀ i j,C i j = ∑ l, z l i * z l j := by
  have h : star (CFC.sqrt C) * CFC.sqrt C = C := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg C)).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ hC.nonneg
  refine ⟨(CFC.sqrt C : Matrix (Fin m) (Fin m) ℝ),fun i j => ?_⟩
  have hh := congrArg (fun m : Matrix (Fin m) (Fin m) ℝ => m i j) h
  simpa [Matrix.star_eq_conjTranspose,Matrix.mul_apply] using hh.symm

private def total (X : Points 8) : (ℝ → ℝ → ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun g := cTriangles g X
  map_add' g h := by simp [cTriangles,Finset.sum_add_distrib]
  map_smul' z g := by simp [cTriangles,Finset.mul_sum]

private def block {m : ℕ} (k : ℕ) (C : Matrix (Fin m) (Fin m) ℝ) :=
  ∑ i, ∑ j, C i j • cKernelPair k i.val j.val

private theorem block_nonneg (hM602 : M602) (X : Points 8) (hx : UnitPoints X)
    {m : ℕ} (k : ℕ) (C : Matrix (Fin m) (Fin m) ℝ) (hC : C.PosSemidef) :
    0 ≤ total X (block k C) := by
  obtain ⟨z,hz⟩ := factor C hC
  have he : block k C = ∑ l, triKernel 8 k (fun t => ∑ i, z l i * t^i.val) 0 := by
    funext a b c
    simp only [block,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hz,Finset.sum_mul,← rank_one]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [he,map_sum]
  refine Finset.sum_nonneg fun l _ => ?_
  exact hM602 8 k X (fun t => ∑ i, z l i * t^i.val) 0 (by decide) hx (fun _ => rfl)

private theorem collect_one (X : Points 8) (p : ℝ → ℝ) :
    total X (fun a b c => (p a + p b + p c)/6) =
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), p ⟪X i,X j⟫ := by
  have h := collect X (fun a _ _ => p a / 6)
  simp only [← add_div] at h
  change cTriangles (fun a b c => (p a + p b + p c)/6) X = _
  rw [h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [drop_two (Finset.mem_filter.mp hj).2]
  simp
  ring

private theorem total_moment (X : Points 8) :
    total X (fun a b c => (a^2+b^2+c^2)/6) = moment X 2 :=
  collect_one X (fun a => a^2)

private theorem total_const (X : Points 8) (B : ℝ) :
    total X (fun _ _ _ => B/56) = B := by
  have he : (fun _ _ _ : ℝ => B/56) = (fun _ _ _ : ℝ => (B/28+B/28+B/28)/6) := by
    funext a b c; ring
  rw [he,collect_one X (fun _ => B/28)]
  have hcount : (∑ i : Fin 8, (Finset.univ.filter (i < ·)).card) = 28 := by decide
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,← Nat.cast_sum,hcount]
  push_cast
  ring

private theorem pointwise (X : Points 8) (hx : UnitPoints X) (hm : MaxLe X 0.3)
    (H : ℝ → ℝ → ℝ → ℝ) (h : ∀ a b c, cTriangleDomain a b c → 0 ≤ H a b c) :
    0 ≤ total X H := by
  change 0 ≤ cTriangles H X
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
    Finset.sum_nonneg fun k hk => ?_
  have hij := (Finset.mem_filter.mp hj).2
  have hjk := (Finset.mem_filter.mp hk).2
  exact h _ _ _ ⟨edge_range hx hm hij,edge_range hx hm (lt_trans hij hjk),
    edge_range hx hm hjk,gram_det (hx i) (hx j) (hx k)⟩

end

end M872

theorem verifiedM872 (hM602 : M602) (hM871 : M871) (hM122 : M122) : M872 := by
  constructor
  · intro X σ p hx hm h2 hs hp
    exact M872.local_nonneg hM122 hx.2 hm h2 hs hp
  intro d B hB hcert X hx hc hm
  by_cases h : B ≤ moment X 2
  · exact h
  have h2 := (lt_of_not_ge h).le.trans hB
  obtain ⟨C,β,p,q,hC,hp,hq,hw⟩ := hcert
  let K := ∑ k : Fin (d+1), M872.block k.val (C k)
  let J := ∑ j : Fin (2*d+1), β j • cCentered j.val
  let H := (fun a b c : ℝ => (a^2+b^2+c^2)/6) - (fun _ _ _ : ℝ => B/56)
    - K - J - cLocal 1 p - cLocal (-1) q
  have hh : 0 ≤ M872.total X H := by
    refine M872.pointwise X hx.2 hm H (fun a b c habc => ?_)
    simpa only [H,K,J,M872.block,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul] using hw a b c habc
  have hk : 0 ≤ M872.total X K := by
    unfold K
    rw [map_sum]
    exact Finset.sum_nonneg fun k _ => M872.block_nonneg hM602 X hx.2 k.val (C k) (hC k)
  have hj : M872.total X J = 0 := by
    unfold J
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have he : M872.total X (cCentered j.val) = 0 := hM871.2.2.2.2 X j.val hx hc
    rw [map_smul,he,smul_zero]
  have hp' : 0 ≤ M872.total X (cLocal 1 p) :=
    M872.local_nonneg hM122 hx.2 hm h2 (Or.inl rfl) hp.2
  have hq' : 0 ≤ M872.total X (cLocal (-1) q) :=
    M872.local_nonneg hM122 hx.2 hm h2 (Or.inr rfl) hq.2
  simp only [H,map_sub,M872.total_moment,M872.total_const,hj] at hh
  linarith only [hh,hk,hp',hq']

end Sphere.Proofs
