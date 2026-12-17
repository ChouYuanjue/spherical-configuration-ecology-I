import SphereWork.M629.LargeOrder
import SphereTasks.Part4
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Orbit decomposition and relabelling are adapted from accepted M443
(Runcheng Zhang, dd6d08d), CC BY-NC 4.0. The proof here uses the actual
order-three isometry, not an assumed classification of optimizers. -/
namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M629Work.RingNormal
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



private def orient (a s h : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s h
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz] <;> ring
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz] <;> ring

private lemma orient_iso (a s h : ℝ) (hs : Sign s) (hh : Sign h) :
    ∃ Q : O, ∀ x, Q x = turn a s h x := by
  have iso : ∀ x : E, ‖orient a s h x‖ = ‖x‖ := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    rcases hs with rfl | rfl <;> rcases hh with rfl | rfl <;>
      simp [orient,turn,xyz,Fin.sum_univ_succ] <;>
      linear_combination (x 0 ^ 2+x 1 ^ 2)*(cos_sq_add_sin_sq a)
  let Q : E →ₗᵢ[ℝ] E := ⟨orient a s h,iso⟩
  exact ⟨Q.toLinearIsometryEquiv rfl,fun _ => rfl⟩

private lemma asPolar {x : E} (hx : ‖x‖ = 1) (ho : ¬axis x) :
    |x 2| < 1 ∧ ∃ a, x = polar (x 2) a := by
  let z : ℂ := ⟨x 0,x 1⟩
  have hz : ‖z‖^2 = 1-(x 2)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change x 0*x 0 + x 1*x 1 = _
    nlinarith only [unit_sq hx]
  have h₁ : 0 < x 0^2 + x 1^2 := by
    unfold axis at ho
    rcases not_and_or.mp ho with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hs : Real.sqrt (1-(x 2)^2) = ‖z‖ := by rw [←hz,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨?_,z.arg,?_⟩
  · rw [abs_lt]
    constructor <;> nlinarith only [unit_sq hx,h₁]
  · rw [polar,hs,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
    exact coords x

private lemma rotate (k : ℕ) (b a : ℝ) (j : ℕ) :
    pos k (polar b a) j = polar b (a+j*delta k) := by
  unfold pos turn polar
  simp only [xyz,cos_add,sin_add,one_mul]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp <;> ring

private lemma stepPolar {k : ℕ} {S : Finset E} (hc : closed k S)
    {a b : ℝ} (hx : polar b a ∈ S) (j : ℕ) : polar b (a+j*delta k) ∈ S := by
  rw [←rotate]
  induction j with
  | zero => rwa [base]
  | succ j ih => rw [←step]; exact hc _ ih

/-- Advance one of the two representatives by an integral number of steps.
    No assumption on the relative heights, including equality, is used. -/
private lemma align {k : ℕ} (hk : 0 < k) (a b : ℝ) :
    ∃ i j : ℕ, ∃ s θ : ℝ, Sign s ∧ θ ∈ Set.Icc 0 (π/k) ∧
      b+j*delta k = a+i*delta k+s*θ := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp : 0 < delta k := by unfold delta; positivity
  let n := round ((b-a)/delta k)
  let u := b-a-(n:ℝ)*delta k
  have hu : |u| ≤ π/k := by
    have h := mul_le_mul_of_nonneg_right (abs_sub_round ((b-a)/delta k)) hp.le
    change |(b-a)/delta k - (n:ℝ)| * delta k ≤ _ at h
    have h' : |u| = |(b-a)/delta k - (n:ℝ)| * delta k := by
      conv_rhs => rhs; rw [←abs_of_pos hp]
      rw [←abs_mul,sub_mul,div_mul_cancel₀ _ hp.ne']
    rw [h']
    exact h.trans (le_of_eq (by unfold delta; ring))
  have he : (n.toNat : ℝ) - ((-n).toNat : ℝ) = n := by
    exact_mod_cast Int.toNat_sub_toNat_neg n
  have eq : b+(-n).toNat*delta k = a+n.toNat*delta k+u := by
    unfold u
    linear_combination -delta k * he
  rcases le_total 0 u with h|h
  · exact ⟨n.toNat,(-n).toNat,1,u,Or.inl rfl,⟨h,(le_abs_self _).trans hu⟩,by rw [one_mul,eq]⟩
  · exact ⟨n.toNat,(-n).toNat,-1,-u,Or.inr rfl,⟨neg_nonneg.mpr h,(neg_le_abs _).trans hu⟩,
      by rw [neg_mul_neg,one_mul,eq]⟩

private lemma turned (a z b s h : ℝ) (hs : Sign s) (hh : Sign h) :
    turn a s h (polar (h*z) b) = polar z (a+s*b) := by
  rcases hs with rfl|rfl <;> rcases hh with rfl|rfl <;>
    simp [turn,polar,xyz,cos_add,sin_add] <;> constructor <;> ring

private lemma relabel {k : ℕ} (j : Fin k) (a z θ s h : ℝ) (hs : Sign s) (hh : Sign h) :
    ∃ l : Fin k, polar z (a+s*θ+j.val*delta k) =
      turn a s h (polar (h*z) (l.val*delta k+θ)) := by
  rcases hs with rfl|rfl
  · refine ⟨j,?_⟩
    rw [turned _ _ _ _ _ (Or.inl rfl) hh]
    congr 1
    ring
  · by_cases e : j.val = 0
    · refine ⟨j,?_⟩
      rw [turned _ _ _ _ _ (Or.inr rfl) hh,e]
      simp
    · let l : Fin k := ⟨k-j.val,by omega⟩
      have hk' : (0:ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
      have hl : (l.val:ℝ)*delta k = 2*π - j.val*delta k := by
        unfold l delta
        rw [Nat.cast_sub j.isLt.le,sub_mul,mul_div_cancel₀ _ hk'.ne']
      refine ⟨l,?_⟩
      rw [turned _ _ _ _ _ (Or.inr rfl) hh,hl,
        show a+ -1*(2*π-j.val*delta k+θ) = a+ -1*θ+j.val*delta k-2*π by ring]
      rw [polar,polar,Real.cos_sub_two_pi,Real.sin_sub_two_pi]

private def poles {n : ℕ} (Y : Points n) := (Finset.univ.image Y).filter axis
private def movers {n : ℕ} (Y : Points n) := (Finset.univ.image Y).filter (fun x => ¬axis x)

private lemma ring_param {k : ℕ} (hk : 0 < k) (S : Finset E) (hc : closed k S)
    (hn : S.card = k) (hu : ∀ x ∈ S, ‖x‖ = 1 ∧ ¬axis x) :
    ∃ z a : ℝ, |z| < 1 ∧ ∀ i : ℕ, S = block k (polar z (a+i*delta k)) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (hn.symm ▸ hk : 0 < S.card)
  obtain ⟨hz,a,ha⟩ := asPolar (hu x hx).1 (hu x hx).2
  refine ⟨x 2,a,hz,fun i => ?_⟩
  have h' := stepPolar hc (ha ▸ hx : polar (x 2) a ∈ S) i
  exact (Finset.eq_of_subset_of_card_le (peel hk hc h').1
    (by rw [cardinal (hu _ h').2,hn])).symm

private lemma getPole {n : ℕ} {Y : Points n} (hy : Configuration Y) (ha : (poles Y).card ≤ 1) :
    ∃ h : ℝ, Sign h ∧ ∀ x ∈ poles Y, x = xyz 0 0 h := by
  rcases (poles Y).eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨1,Or.inl rfl,by simp [h]⟩
  have same (y) (hy : y ∈ poles Y) := Finset.card_le_one.mp ha y hy x hx
  obtain ⟨h,h₁⟩ := Finset.mem_filter.mp hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  rcases pole (hy.2 _) h₁ with e|e
  · exact ⟨1,Or.inl rfl,fun y h => (same y h).trans e⟩
  · exact ⟨-1,Or.inr rfl,fun y h => (same y h).trans e⟩

private lemma rings {n k : ℕ} {Y : Points n} (hy : Configuration Y) (hk : 0 < k)
    (hc : closed k (movers Y)) (hm : (movers Y).card = 2*k) :
    ∃ z w a θ s : ℝ, |z| < 1 ∧ |w| < 1 ∧ θ ∈ Set.Icc 0 (π/k) ∧ Sign s ∧
      ∀ p ∈ movers Y, p ∈ block k (polar z a) ∨ p ∈ block k (polar w (a+s*θ)) := by
  have hu (p) (h : p ∈ movers Y) : ‖p‖ = 1 ∧ ¬axis p := by
    obtain ⟨h,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨hy.2 i,hp⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (movers Y).card by omega)
  obtain ⟨hsub,hrest⟩ := peel hk hc hx
  have hsize := cardinal (k := k) (hu x hx).2
  have hsize' : (movers Y \ block k x).card = k := by rw [Finset.card_sdiff_of_subset hsub];omega
  obtain ⟨z,a,hz,ha⟩ := ring_param hk _ (stable hk x) hsize (fun y h => hu y (hsub h))
  obtain ⟨w,b,hw,hb⟩ := ring_param hk _ hrest hsize' (fun y h => hu y (Finset.mem_sdiff.mp h).1)
  obtain ⟨i,j,s,θ,hs,hθ,he⟩ := align hk a b
  refine ⟨z,w,a+i*delta k,θ,s,hz,hw,hθ,hs,fun p h => ?_⟩
  rw [←ha i,←he,←hb j]
  exact or_iff_not_imp_left.mpr fun e => Finset.mem_sdiff.mpr ⟨h,e⟩

private lemma canonical {n k : ℕ} {Y : Points n} (hy : Configuration Y) (hk : 0 < k)
    (hs : Preserves Y (rot k)) (ha : (poles Y).card ≤ 1) (hm : (movers Y).card = 2*k)
    (P : ℝ → ℝ → ℝ → Points n)
    (top : 2*k < n → ∀ a b θ, ∃ i, P a b θ i = xyz 0 0 1)
    (left : ∀ a b θ (j : Fin k), ∃ i, P a b θ i = polar a (j.val*delta k))
    (right : ∀ a b θ (j : Fin k), ∃ i, P a b θ i = polar b (j.val*delta k + θ)) :
    ∃ a b θ : ℝ, |a| < 1 ∧ |b| < 1 ∧ θ ∈ Set.Icc 0 (π/k) ∧ shape Y = shape (P a b θ) := by
  obtain ⟨_,size,hc⟩ := split_axis hy hs
  change (poles Y).card + (movers Y).card = n at size
  obtain ⟨z,w,a,θ,s,hz,hw,hθ,hsg,hcover⟩ := rings hy hk hc hm
  obtain ⟨h,hh,hp⟩ := getPole hy ha
  obtain ⟨Q,hQ⟩ := orient_iso a s h hsg hh
  have label (i : Fin n) : ∃ j, Y i = Q (P (h*z) (h*w) θ j) := by
    have mem : Y i ∈ Finset.univ.image Y := Finset.mem_image_of_mem Y (Finset.mem_univ _)
    by_cases pole : axis (Y i)
    · have hi : Y i ∈ poles Y := Finset.mem_filter.mpr ⟨mem,pole⟩
      have hn : 0 < (poles Y).card := Finset.card_pos.mpr ⟨_,hi⟩
      obtain ⟨j,hj⟩ := top (by omega) (h*z) (h*w) θ
      exact ⟨j,by rw [hp _ hi,hj,hQ]; simp [turn,xyz]⟩
    have hi : Y i ∈ movers Y := Finset.mem_filter.mpr ⟨mem,pole⟩
    rcases hcover _ hi with hl|hr
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hl
      obtain ⟨l,hl⟩ := relabel j a z 0 s h hsg hh
      rw [mul_zero,add_zero,add_zero] at hl
      obtain ⟨m,h₁⟩ := left (h*z) (h*w) θ l
      refine ⟨m,?_⟩
      rw [←hj,rotate,h₁,hQ,hl]
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hr
      obtain ⟨l,hl⟩ := relabel j a w θ s h hsg hh
      obtain ⟨m,h₁⟩ := right (h*z) (h*w) θ l
      refine ⟨m,?_⟩
      rw [←hj,rotate,h₁,hQ,hl]
  choose σ hσ using label
  have hinj : Function.Injective σ := by
    intro i j he
    exact hy.1 ((hσ i).trans (by rw [he,←hσ j]))
  have he : |h| = 1 := by rcases hh with rfl|rfl <;> simp
  refine ⟨h*z,h*w,θ,by rwa [abs_mul,he,one_mul],by rwa [abs_mul,he,one_mul],hθ,?_⟩
  exact (shape_eq_iff _ _).mpr ⟨Q,Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj),hσ⟩


private def zeta : ℂ := ⟨cos (2*π/3), sin (2*π/3)⟩

private lemma zeta_re : zeta.re = -(1/2 : ℝ) := by
  change cos (2*π/3) = _
  rw [show 2*π/3 = π - π/3 by ring, cos_sub, cos_pi, sin_pi, cos_pi_div_three]
  ring

private lemma zeta_im : zeta.im = (√3)/2 := by
  change sin (2*π/3) = _
  rw [show 2*π/3 = π - π/3 by ring, sin_sub, cos_pi, sin_pi, sin_pi_div_three]
  ring

private lemma zeta_polynomial : zeta^2 + zeta + 1 = 0 := by
  apply Complex.ext
  · simp [pow_two,Complex.mul_re,zeta_re,zeta_im]
    have h : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
    nlinarith only [h]
  · simp [pow_two,Complex.mul_im,zeta_re,zeta_im] <;> ring

private lemma zeta_cube : zeta^3 = 1 := by linear_combination (zeta-1)*zeta_polynomial

private lemma rot_zeta (x : E) : rotC zeta 1 x = rot 3 x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [rotC, horizontal, zeta, rot, delta, turn, xyz,Complex.mul_re,Complex.mul_im] <;> ring

private lemma has_rot_three {Y : Points 7} (F : O) (hF : F ≠ 1)
    (z : ℂ) (h3 : z^3=1) (hact : ∀ x, F x = rotC z 1 x)
    (h : Preserves Y F) : Preserves Y (rot 3) := by
  have hz : z ≠ 1 := by
    intro e
    apply hF
    apply LinearIsometryEquiv.ext
    intro x
    change F x = x
    rw [hact,e,rotC_one]
  have hquad : z^2 + z + 1 = 0 := by
    have e : (z-1)*(z^2+z+1)=0 := by linear_combination h3
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hz)
  have e : (z-zeta)*(z+zeta+1)=0 := by linear_combination hquad - zeta_polynomial
  rcases mul_eq_zero.mp e with e|e
  · have hzeta : z = zeta := sub_eq_zero.mp e
    have hfun : (fun x : E => F x) = rot 3 := by
      funext x
      rw [hact,hzeta,rot_zeta]
    simpa only [←hfun] using h
  · have hzeta : z^2 = zeta := by
      have hzeta' : z = zeta^2 := by linear_combination e - zeta_polynomial
      rw [hzeta', ← pow_mul]
      change zeta^4 = _
      rw [show (4:ℕ)=3+1 by decide,pow_succ,zeta_cube,one_mul]
    have hfun : (fun x : E => F (F x)) = rot 3 := by
      funext x
      rw [hact (F x),hact x,rotC_mul,←pow_two,hzeta,one_mul,rot_zeta]
    rw [←hfun,Preserves]
    change (fun x : E => F (F x)) '' Set.range Y = Set.range Y
    calc
      _ = F '' (F '' Set.range Y) := (Set.image_image (F : E → E) (F : E → E) (Set.range Y)).symm
      _ = _ := by rw [show F '' Set.range Y = Set.range Y from h,
        show F '' Set.range Y = Set.range Y from h]

lemma shape_of_order_three (X : Points 7) (hx : Configuration X)
    (f : O) (σ : Equiv.Perm (Fin 7)) (hf : f ≠ 1) (hf3 : f^3=1)
    (hσ : ∀ i, f (X i) = X (σ i)) :
    ∃ a b θ : ℝ, |a|<1 ∧ |b|<1 ∧ θ ∈ Set.Icc 0 (π/3) ∧ shape X = shape (triangles7 a b θ) := by
  obtain ⟨Q,z,s,_,hsign,hF⟩ := axis_classification f
  let Y : Points 7 := fun i => Q (X i)
  let F : O := Q*f*Q⁻¹
  have hy : Configuration Y := mapped_config Q hx
  have hFpow : F^3=1 := by rw [show F=Q*f*Q⁻¹ from rfl,conjugate_power,hf3,mul_one,mul_inv_cancel]
  obtain ⟨hz3,hs3⟩ := rotC_parameters_of_power_eq_one F z s hF 3 hFpow
  have hs1 : s=1 := sign_eq_one_of_odd s 3 hsign (by decide) hs3
  rw [hs1] at hF
  have hl : ∀ i, F (Y i) = Y (σ i) := map_labels_conjugate Q f X σ hσ
  have hFn : F ≠ 1 := by
    intro e
    apply hf
    apply LinearIsometryEquiv.ext
    intro x
    change f x = x
    apply Q.injective
    rw [←conj_apply Q f x]
    change F (Q x) = Q x
    rw [e] <;> rfl
  have hp : Preserves Y F := preserves_of_labels Y F σ hl
  have hrot : Preserves Y (rot 3) := has_rot_three F hFn z hz3 hF hp
  obtain ⟨ha,hsum,hb⟩ := split_axis hy hrot
  change (poles Y).card ≤ 2 at ha
  change (poles Y).card + (movers Y).card = 7 at hsum
  change closed 3 (movers Y) at hb
  obtain ⟨m,hm⟩ := divides (by decide : 0 < (3:ℕ)) (movers Y) hb
    (fun x e => (Finset.mem_filter.mp e).2)
  have hA : (poles Y).card ≤ 1 := by omega
  have hB : (movers Y).card = 2*3 := by omega
  have he : shape X=shape Y :=
    ((shape_eq_iff Y X).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩).symm
  rw [he]
  have target := canonical hy (by decide : 0 < (3:ℕ)) hrot hA hB triangles7
    (by intro _ a b θ; exact ⟨0,by simp [triangles7]⟩)
  norm_num only [Nat.cast_ofNat] at target
  apply target
  · intro a b θ j
    refine ⟨⟨j.val+1,by omega⟩,?_⟩
    simp [triangles7,delta,show j.val+1 ≤ 3 by omega]
  · intro a b θ j
    refine ⟨⟨j.val+4,by omega⟩,?_⟩
    simp [triangles7,delta,show ¬j.val+4 ≤ 3 by omega]

end
end M629Work.RingNormal
end Sphere.Proofs
