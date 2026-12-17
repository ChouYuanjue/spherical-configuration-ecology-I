import SphereTasks.Part2
import SphereTasks.Part4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Tauto
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter Classical
namespace M442Work
noncomputable section
variable {n : ℕ} {X Y : Points n}

/- The orbit-counting argument of M441, retained here to obtain the actual
   pole indices and the common height, not just their cardinalities. -/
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


/- Shape transport, adapted from the project proof of M102. -/
private lemma preserves_of_range_eq {n : ℕ} {X Y : Points n}
    (h : Set.range X = Set.range Y) : FullGroup X = FullGroup Y := by
  ext g
  simp [FullGroup, Preserves, h]

private lemma range_eq_image_of_perm {n : ℕ} (X Y : Points n) (Q : O)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i, X i = Q (Y (σ i))) :
    Set.range X = Q '' Set.range Y := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Y (σ i), ⟨σ i, rfl⟩, (h i).symm⟩
  · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
    exact ⟨σ.symm j, by rw [h (σ.symm j), σ.apply_symm_apply]⟩

private lemma orbit_image_eq {n : ℕ} (X Y : Points n) (Q : O)
    (hrange : Set.range X = Q '' Set.range Y) (y : E) :
    orbit (FullGroup X) (Q y) = Q '' orbit (FullGroup Y) y := by
  ext z
  constructor
  · rintro ⟨g, ⟨⟨U, rfl⟩, hpres⟩, rfl⟩
    let V : O := Q.trans (U.trans Q.symm)
    have hVpres : Preserves Y V := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hQu : Q u ∈ Set.range X := by rw [hrange]; exact ⟨u, hu, rfl⟩
        have hUQu : U (Q u) ∈ Set.range X := by
          rw [← hpres]; exact ⟨Q u, hQu, rfl⟩
        rw [hrange] at hUQu
        obtain ⟨v, hv, hQv⟩ := hUQu
        have : V u = v := by
          change Q.symm (U (Q u)) = v
          rw [← hQv, Q.symm_apply_apply]
        rwa [this]
      · intro hw
        have hQw : Q w ∈ Set.range X := by rw [hrange]; exact ⟨w, hw, rfl⟩
        rw [← hpres, hrange] at hQw
        obtain ⟨x, ⟨u, hu, rfl⟩, hUx⟩ := hQw
        refine ⟨u, hu, ?_⟩
        change Q.symm (U (Q u)) = w
        rw [hUx, Q.symm_apply_apply]
    refine ⟨V y, ⟨V, ⟨⟨V, rfl⟩, hVpres⟩, rfl⟩, ?_⟩
    change Q (Q.symm (U (Q y))) = U (Q y)
    exact Q.apply_symm_apply (U (Q y))
  · rintro ⟨w, ⟨g, ⟨⟨V, rfl⟩, hpres⟩, rfl⟩, rfl⟩
    let U : O := Q.symm.trans (V.trans Q)
    have hUpres : Preserves X U := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [hrange] at ha ⊢
        obtain ⟨u, hu, rfl⟩ := ha
        refine ⟨V u, ?_, ?_⟩
        · rw [← hpres]; exact ⟨u, hu, rfl⟩
        · simp [U]
      · intro hx
        rw [hrange] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        rw [← hpres] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        refine ⟨Q u, ?_, ?_⟩
        · rw [hrange]; exact ⟨u, hu, rfl⟩
        · simp [U]
    refine ⟨U, ⟨⟨U, rfl⟩, hUpres⟩, ?_⟩
    simp [U]

private lemma hasType_of_shape_eq {n : ℕ} (X Y : Points n) (hxy : shape X = shape Y)
    (G : Set (E → E)) (L : List ℕ) (h : HasType X G L) : HasType Y G L := by
  obtain ⟨Q, σ, hperm⟩ := (Sphere.shape_eq_iff X Y).mp hxy
  have hrange : Set.range X = Q '' Set.range Y := range_eq_image_of_perm X Y Q σ hperm
  obtain ⟨⟨R, hR⟩, ⟨p, hp1, hp2⟩⟩ := h
  constructor
  · refine ⟨Q.trans R, ?_⟩
    rw [← hR]
    symm
    apply preserves_of_range_eq
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨σ i, ?_⟩
      change R (Q (Y (σ i))) = R (X i)
      rw [← hperm i]
    · rintro ⟨i, rfl⟩
      refine ⟨σ.symm i, ?_⟩
      change R (X (σ.symm i)) = R (Q (Y i))
      rw [hperm (σ.symm i), σ.apply_symm_apply]
  · refine ⟨fun i => Q.symm (p i), ?_, ?_⟩
    · intro i
      obtain ⟨hmem, hcard⟩ := hp1 i
      constructor
      · rw [hrange] at hmem
        obtain ⟨y, hy, hyq⟩ := hmem
        simpa [← hyq] using hy
      · have horb : orbit (FullGroup X) (p i) = Q '' orbit (FullGroup Y) (Q.symm (p i)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p i))
        rw [← hcard, horb, Set.ncard_image_of_injective _ Q.injective]
    · intro y hy
      have hQy : Q y ∈ Set.range X := by rw [hrange]; exact ⟨y, hy, rfl⟩
      obtain ⟨i, hi, huniq⟩ := hp2 (Q y) hQy
      refine ⟨i, ?_, ?_⟩
      · have horb : orbit (FullGroup X) (p i) = Q '' orbit (FullGroup Y) (Q.symm (p i)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p i))
        have hQmem : Q y ∈ Q '' orbit (FullGroup Y) (Q.symm (p i)) := horb ▸ hi
        exact (Q.injective.mem_set_image).mp hQmem
      · intro j hj
        have horb : orbit (FullGroup X) (p j) = Q '' orbit (FullGroup Y) (Q.symm (p j)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p j))
        apply huniq j
        rw [horb]
        exact ⟨y, hj, rfl⟩

/- Strict increase and a supporting tangent for every admissible spectrum. -/
private lemma up {F G : ℝ → ℝ}
    (hd : ∀ t, t < 1 → HasDerivAt F (G t) t) (hp : ∀ t, t < 1 → 0 < G t) :
    StrictMonoOn F (Set.Iio 1) := by
  intro a ha b hb hab
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F G hab
    (fun t h => (hd t (h.2.trans_lt hb)).continuousAt.continuousWithinAt)
    (fun t h => hd t (h.2.trans hb))
  have hi := hp t (ht.2.trans hb)
  rw [e,lt_div_iff₀ (sub_pos.mpr hab),zero_mul] at hi
  exact sub_pos.mp hi

private lemma laplace (h₁ : M201) (h₂ : M202) {f : ℝ → ℝ} (hf : Spectrum f) :
    StrictMonoOn f (Set.Iio 1) ∧
    ∃ g : ℝ, ∀ x, x < 1 → f 0 + g*x ≤ f x := by
  obtain ⟨μ,c,hμ,eq⟩ := (h₁ f).mp hf
  have d (k : ℕ) (t : ℝ) (ht : t < 1) :
      HasDerivAt (iteratedDeriv k (Laplace μ)) (iteratedDeriv (k+1) (Laplace μ) t) t := by
    rw [iteratedDeriv_succ]
    exact (h₂ μ hμ k t ht).1.hasDerivAt
  have up₀ : StrictMonoOn (Laplace μ) (Set.Iio 1) := by
    simpa only [iteratedDeriv_zero] using
      up (d 0) (fun t ht => (h₂ μ hμ 1 t ht).2.2)
  have h₀ : (0:ℝ) ∈ Set.Iio 1 := by norm_num
  have up₁ := up (d 1) (fun t ht => (h₂ μ hμ 2 t ht).2.2)
  have slope (a b : ℝ) (hab : a < b) (hb : b < 1) :
      ∃ t ∈ Set.Ioo a b, iteratedDeriv 1 (Laplace μ) t * (b-a) = f b-f a := by
    have hd (t : ℝ) (ht : t < 1) :
        HasDerivAt (Laplace μ) (iteratedDeriv 1 (Laplace μ) t) t := d 0 _ ht
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (Laplace μ) (iteratedDeriv 1 (Laplace μ)) hab
      (fun t h => (hd t (h.2.trans_lt hb)).continuousAt.continuousWithinAt)
      (fun t h => hd t (h.2.trans hb))
    refine ⟨t,ht,?_⟩
    rw [eq _ hb,eq _ (hab.trans hb),add_sub_add_left_eq_sub,e,
      div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
  constructor
  · intro x hx y hy hxy
    rw [eq x hx,eq y hy]
    exact add_lt_add_right (up₀ hx hy hxy) _
  · refine ⟨iteratedDeriv 1 (Laplace μ) 0,fun x hx => ?_⟩
    rcases lt_trichotomy x 0 with he|rfl|he
    · obtain ⟨t,ht,ht'⟩ := slope x 0 he zero_lt_one
      have h := up₁ (ht.2.trans zero_lt_one) h₀ ht.2
      linarith only [ht',mul_le_mul_of_nonpos_right h.le he.le]
    · simp
    · obtain ⟨t,ht,ht'⟩ := slope 0 x he hx
      have h := up₁ h₀ (ht.2.trans hx) ht.1
      linarith only [ht',mul_le_mul_of_nonneg_right h.le he.le]

private def poleP : E := xyz 0 0 1
private def poleM : E := xyz 0 0 (-1)

private def Belt (X : Points 7) (p q : Fin 7) (z : ℝ) : Prop :=
  p≠q ∧ X p=poleP ∧ X q=poleM ∧ z^2 < 1 ∧ ∀ i, i≠p → i≠q → X i 2=z

private lemma off_axis {x : E} (hx : ‖x‖=1) (he : ¬axis x) : x 2^2<1 := by
  have h := unit_sq hx
  by_contra! h'
  apply he
  exact ⟨by nlinarith [sq_nonneg (x 1)],by nlinarith [sq_nonneg (x 0)]⟩

private lemma one_ring {W : Points 7} (hw : Configuration W) (hp : Preserves W (rot 5)) :
    ∃ p q z, Belt W p q z := by
  let S := Finset.univ.image W
  let A := S.filter axis
  let B := S.filter (fun x => ¬axis x)
  obtain ⟨hA,hs,hB⟩ := split_axis hw hp
  have hd := divides (show 0 < 5 by decide) B hB (fun _ h => (Finset.mem_filter.mp h).2)
  change A.card ≤ 2 at hA
  change A.card+B.card=7 at hs
  have h₁ : A.card=2 := by omega
  have h₂ : B.card=5 := by omega
  have eq : A = {poleP,poleM} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      simpa only [Finset.mem_insert,Finset.mem_singleton,poleP,poleM] using pole (hw.2 i) ha
    · exact (Finset.card_insert_le _ _).trans (by simp [h₁])
  have u (x : E) (hx : x ∈ S) : ∃ i, W i=x := by
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp hx
    exact ⟨i,h⟩
  obtain ⟨p,hp⟩ := u poleP (Finset.mem_filter.mp (show poleP ∈ A by simp [eq])).1
  obtain ⟨q,hq⟩ := u poleM (Finset.mem_filter.mp (show poleM ∈ A by simp [eq])).1
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  obtain ⟨hsx,hax⟩ := Finset.mem_filter.mp hx
  obtain ⟨j,hj⟩ := u _ hsx
  have hb : block 5 x=B := Finset.eq_of_subset_of_card_le (peel (by decide) hB hx).1
    (by rw [cardinal hax,h₂])
  refine ⟨p,q,x 2,?_,hp,hq,?_,?_⟩
  · intro e
    have ee := congrArg (fun a : E => a 2) (hp.symm.trans ((congrArg W e).trans hq))
    change (1:ℝ) = -1 at ee
    norm_num at ee
  · exact off_axis (hj ▸ hw.2 j) hax
  · intro i hi hk
    have h : W i ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem W (Finset.mem_univ i),?_⟩
      intro ha
      rcases pole (hw.2 i) ha with e|e
      · exact hi (hw.1 (e.trans hp.symm))
      · exact hk (hw.1 (e.trans hq.symm))
    rw [←hb] at h
    obtain ⟨r,_,e⟩ := Finset.mem_image.mp h
    rw [←e]
    simp [pos,turn,xyz]

private lemma ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]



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

private lemma energy_eq {n : ℕ} {X Y : Points n} (e : shape X=shape Y) (f : ℝ → ℝ) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff X Y).mp e
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [ordered,ordered]
  simp_rw [hσ,Q.inner_map_map]
  have he (i : Fin n) : ∑ j, f ⟪Y (σ i),Y (σ j)⟫ =
      ∑ j, f ⟪Y (σ i),Y j⟫ :=
    Equiv.sum_comp σ (fun j => f ⟪Y (σ i),Y j⟫)
  simp_rw [he]
  exact Equiv.sum_comp σ (fun i => (∑ j, f ⟪Y i,Y j⟫)-f ⟪Y i,Y i⟫)



private def kernel (V : ℝ → ℝ) (t : ℝ) := V (2-2*t)

private lemma chord_eq (V : ℝ → ℝ) (hu : UnitPoints X) :
    Energy (chord V) X = Energy (dot (kernel V)) X := by
  unfold Energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [chord,dot,kernel,norm_sub_sq_real,hu,hu]
  congr 1
  ring


private lemma minimum {V : ℝ → ℝ} (h : Minimum (chord V) X) (e : shape X=shape Y) :
    Minimum (dot (kernel V)) Y := by
  obtain ⟨Q,σ,hσ⟩ := (shape_eq_iff Y X).mp e.symm
  constructor
  · constructor
    · intro i j he
      rw [hσ,hσ] at he
      exact σ.injective (h.1.1 (Q.injective he))
    · intro i
      rw [hσ,Q.norm_map,h.1.2]
  · intro Z hz
    rw [←energy_eq e,←chord_eq V h.1.2,←chord_eq V hz.2]
    exact h.2 Z hz

variable {W : Points 7} {p q : Fin 7} {z : ℝ}

private abbrev rim (p q i : Fin 7) := i≠p ∧ i≠q
private def flat (W : Points 7) (p q : Fin 7) (z : ℝ) : Points 7 := fun i =>
  if rim p q i then xyz (W i 0/√(1-z^2)) (W i 1/√(1-z^2)) 0 else W i

private lemma outer (h : Belt W p q z) (i : Fin 7) (hi : ¬rim p q i) :
    W i=poleP ∨ W i=poleM := by
  by_cases he : i=p
  · exact Or.inl (he ▸ h.2.1)
  · exact Or.inr ((show i=q from Classical.byContradiction fun e => hi ⟨he,e⟩) ▸ h.2.2.1)

private lemma flat_gram (h : Belt W p q z) {i j : Fin 7} (hi : rim p q i) (hj : rim p q j) :
    ⟪W i,W j⟫ = (1-z^2)*⟪flat W p q z i,flat W p q z j⟫ + z^2 := by
  have hp := h.2.2.2.1
  have hr : 0 < √(1-z^2) := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  rw [ip,ip,h.2.2.2.2 i hi.1 hi.2,h.2.2.2.2 j hj.1 hj.2]
  simp only [flat,ite_eq_left hi,ite_eq_left hj]
  change _ = (1-z^2)*(W i 0/√(1-z^2)*(W j 0/√(1-z^2))+
    W i 1/√(1-z^2)*(W j 1/√(1-z^2))+0*0)+z^2
  rw [div_mul_div_comm,div_mul_div_comm,←sq (√(1-z^2)),Real.sq_sqrt (sub_nonneg.mpr hp.le)]
  have hz := (sub_pos.mpr hp).ne'
  field_simp
  ring

private lemma flat_unit (hw : Configuration W) (h : Belt W p q z) :
    UnitPoints (flat W p q z) := by
  intro i
  by_cases hi : rim p q i
  · have he := flat_gram h hi hi
    rw [real_inner_self_eq_norm_sq,hw.2,real_inner_self_eq_norm_sq] at he
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    apply mul_left_cancel₀ (sub_pos.mpr h.2.2.2.1).ne'
    linarith
  · simpa only [flat,ite_eq_right hi] using hw.2 i

private lemma flat_config (hw : Configuration W) (h : Belt W p q z) :
    Configuration (flat W p q z) := by
  refine ⟨?_,flat_unit hw h⟩
  intro i j e
  have base (i : Fin 7) (hi : rim p q i) : flat W p q z i 2=0 := by
    unfold flat;rw [ite_eq_left hi];rfl
  have out (i : Fin 7) (hi : ¬rim p q i) : flat W p q z i 2≠0 := by
    unfold flat
    rw [ite_eq_right hi]
    rcases outer h i hi with h|h <;> rw [h] <;> norm_num [poleP,poleM,xyz]
  by_cases hi : rim p q i <;> by_cases hj : rim p q j
  · have eu := flat_unit hw h
    have ee := flat_gram h hi hj
    rw [e,real_inner_self_eq_norm_sq,eu] at ee
    have eb : ‖W i-W j‖^2=0 := by rw [norm_sub_sq_real,hw.2,hw.2,ee];ring
    exact hw.1 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp eb)))
  · exact (out j hj (e ▸ base i hi)).elim
  · exact (out i hi (e.symm ▸ base j hj)).elim
  · simpa only [flat,ite_eq_right hi,ite_eq_right hj,hw.1.eq_iff] using e

private lemma off {i j : Fin n} (hx : Configuration X) (hne : i≠j) :
    ⟪X i,X j⟫ < 1 := by
  have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1.ne hne)))
  rw [norm_sub_sq_real,hx.2,hx.2] at hn
  linarith

private lemma mixed {f : ℝ → ℝ} (h : Belt W p q z) (hz : z≠0)
    (hf : StrictMonoOn f (Set.Iio 1)) (hw : Configuration W) {i j : Fin 7} (hne : i≠j)
    (hi : rim p q i) (hj : rim p q j) :
    f ⟪flat W p q z i,flat W p q z j⟫ < f ⟪W i,W j⟫ := by
  have he := off (flat_config hw h) hne
  have hh : ⟪flat W p q z i,flat W p q z j⟫ < ⟪W i,W j⟫ := by
    rw [flat_gram h hi hj]
    linarith only [mul_pos (sq_pos_of_ne_zero hz) (sub_pos.mpr he)]
  exact hf he (off hw hne) hh

private def flipped (W : Points 7) (p q : Fin 7) := W ∘ Equiv.swap p q

private lemma average (h : Belt W p q z) (_hw : Configuration W)
    {f : ℝ → ℝ} {g : ℝ} (hs : ∀ x, x < 1 → f 0+g*x ≤ f x)
    {i j : Fin 7} (hi : ¬rim p q i) (hj : rim p q j) :
    2*f ⟪flat W p q z i,flat W p q z j⟫ ≤
      f ⟪W i,W j⟫+f ⟪flipped W p q i,flipped W p q j⟫ := by
  have h₁ : z < 1 := by nlinarith only [h.2.2.2.1]
  have h₂ : -z < 1 := by nlinarith only [h.2.2.2.1]
  have hi' : i=p ∨ i=q := by unfold rim at hi;tauto
  have e : flipped W p q j=W j := by simp [flipped,Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
  rw [e]
  have eq := h.2.2.2.2 j hj.1 hj.2
  have ep : ¬rim p q p := by simp [rim]
  have em : ¬rim p q q := by simp [rim]
  rcases hi' with rfl|rfl <;>
    simp [ip,flat,flipped,ep,em,ite_eq_left hj,h.2.1,h.2.2.1,poleP,poleM,xyz,eq] <;>
    linarith only [hs z h₁,hs (-z) h₂]

private lemma bound (h : Belt W p q z) (hw : Configuration W) (hz : z ≠ 0)
    {f : ℝ → ℝ} {g : ℝ} (hf : StrictMonoOn f (Set.Iio 1))
    (hs : ∀ x, x < 1 → f 0+g*x ≤ f x) {i j : Fin 7} (hij : i≠j) :
    2*f ⟪flat W p q z i,flat W p q z j⟫ ≤
      f ⟪W i,W j⟫+f ⟪flipped W p q i,flipped W p q j⟫ ∧
    (rim p q i → rim p q j →
      2*f ⟪flat W p q z i,flat W p q z j⟫ <
        f ⟪W i,W j⟫+f ⟪flipped W p q i,flipped W p q j⟫) := by
  by_cases hi : rim p q i <;> by_cases hj : rim p q j
  · have ht := mixed h hz hf hw hij hi hj
    simp only [flipped,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi.1 hi.2,
      Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
    constructor
    · linarith only [ht]
    · intro _ _;linarith only [ht]
  · have ho := average h hw hs hj hi
    rw [real_inner_comm (flat W p q z i),real_inner_comm (W i),
      real_inner_comm (flipped W p q i)] at ho
    exact ⟨ho,fun _ k => (hj k).elim⟩
  · exact ⟨average h hw hs hi hj,fun k => (hi k).elim⟩
  · refine ⟨?_,fun k => (hi k).elim⟩
    have hi' : i=p ∨ i=q := by unfold rim at hi;tauto
    have hj' : j=p ∨ j=q := by unfold rim at hj;tauto
    simp only [flat,ite_eq_right hi,ite_eq_right hj,two_mul]
    rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl
    · contradiction
    · simp [flipped,real_inner_comm]
    · simp [flipped,real_inner_comm]
    · contradiction

private lemma five (p q : Fin 7) (hne : p≠q) :
    ({i | rim p q i} : Set (Fin 7)).ncard=5 := by
  have he : {i | rim p q i} = Set.univ \ {p,q} := by ext i;simp [rim]
  rw [he,Set.ncard_sdiff (Set.subset_univ _),Set.ncard_pair hne,Set.ncard_univ]
  simp

private lemma witness (p q : Fin 7) (hne : p ≠ q) :
    ∃ i j, i < j ∧ rim p q i ∧ rim p q j := by
  let S := ({i | rim p q i} : Set (Fin 7))
  have hs : 1 < S.toFinset.card := by
    rw [←Set.ncard_eq_toFinset_card',show S.ncard=5 from five p q hne]
    decide
  obtain ⟨i,hi,j,hj,h⟩ := Finset.one_lt_card.mp hs
  rw [Set.mem_toFinset] at hi hj
  rcases lt_or_gt_of_ne h with e|e
  · exact ⟨i,j,e,hi,hj⟩
  · exact ⟨j,i,e,hj,hi⟩

private lemma improved (h : Belt W p q z) (hw : Configuration W) (hz : z ≠ 0)
    {f : ℝ → ℝ} {g : ℝ} (hf : StrictMonoOn f (Set.Iio 1))
    (hs : ∀ x, x < 1 → f 0+g*x ≤ f x) :
    Energy (dot f) (flat W p q z) < Energy (dot f) W := by
  have e : shape (flipped W p q) = shape W :=
    (shape_eq_iff _ _).mpr ⟨LinearIsometryEquiv.refl ℝ E,Equiv.swap p q,fun _ => rfl⟩
  have hb : 2*Energy (dot f) (flat W p q z) <
      Energy (dot f) W + Energy (dot f) (flipped W p q) := by
    simp only [Energy,dot,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro i _
      exact Finset.sum_le_sum fun j hj => (bound h hw hz hf hs (Finset.mem_filter.mp hj).2.ne).1
    · obtain ⟨i,j,hij,hi,hj⟩ := witness p q h.1
      refine ⟨i,Finset.mem_univ i,Finset.sum_lt_sum (fun l hl =>
        (bound h hw hz hf hs (Finset.mem_filter.mp hl).2.ne).1) ?_⟩
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,
        (bound h hw hz hf hs hij.ne).2 hi hj⟩
  rw [energy_eq e] at hb
  linarith only [hb]

private lemma circle (h : Belt W p q 0) : fiveCircle W := by
  have hn : ‖poleP‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,ip]
    norm_num [poleP,xyz]
  refine ⟨poleP,hn,?_⟩
  have sub : {i | rim p q i} ⊆ {i | ⟪W i,poleP⟫=0} := by
    intro i hi
    simp [ip,poleP,xyz,h.2.2.2.2 i hi.1 hi.2]
  rw [←five p q h.1]
  exact Set.ncard_le_ncard sub

end
end M442Work
open M442Work

theorem verifiedM442 (hM441 : M441) (hM434 : M434) (hM202 : M202) (hM201 : M201) : M442 := by
  intro X hr hrot
  obtain ⟨V,hv,hm⟩ := hr
  obtain ⟨_,Q,hQ⟩ := hrot
  let W := fun i => Q (X i)
  have e : shape W=shape X :=
    (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩
  have hmin := minimum hm e.symm
  have hf : Spectrum (kernel V) := ⟨V,hv,0,fun _ _ => (add_zero _).symm⟩
  obtain ⟨p,q,z,hb⟩ := one_ring hmin.1 hQ
  have hz : z=0 := by
    by_contra hn
    obtain ⟨hmono,g,hg⟩ := laplace hM201 hM202 hf
    exact (not_le.mpr (improved hb hmin.1 hn hmono hg)) (hmin.2 _ (flat_config hmin.1 hb))
  subst z
  obtain ⟨hc,ht,hopt⟩ := hM434
  obtain ⟨he,heq⟩ := hopt W hmin.1 (circle hb) _ hf
  have hshape := e.symm.trans (heq.mp (le_antisymm he (hmin.2 _ hc)))
  exact ⟨hshape,hasType_of_shape_eq _ _ hshape.symm _ _ ht⟩

end Sphere.Proofs
