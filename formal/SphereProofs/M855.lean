import SphereTasks.Part8C
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M855
open Real
open scoped RealInnerProductSpace
noncomputable section

private abbrev N := xyz 0 0 1
private theorem unit_sq {x : E} (h : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have h' := EuclideanSpace.norm_sq_eq x
  rw [h] at h'
  simp [Fin.sum_univ_succ] at h'
  linarith

private theorem coord (x y : E) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  ring

private theorem height (x : E) : ⟪x,N⟫ = x 2 := by rw [coord]; simp [N,xyz]

private theorem put {v : E} (h : v ≠ 0) :
    ∃ Q : O, ∀ x, ‖v‖ * Q x 2 = ⟪x,v⟫ := by
  let u := ‖v‖⁻¹ • v
  have hv := norm_pos_iff.mpr h
  have hn : ‖N‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]
    simp [N,xyz,Fin.sum_univ_three]
  have hu : ‖u‖ = ‖N‖ := by simp [u,norm_smul,hn,hv.ne']
  let Q : O := (ℝ ∙ (u-N))ᗮ.reflection
  have hq : Q u = N := Submodule.reflection_sub hu
  refine ⟨Q,fun x => ?_⟩
  rw [←height,←hq,Q.inner_map_map]
  unfold u
  rw [real_inner_smul_right]
  exact mul_inv_cancel_left₀ hv.ne' _

private theorem cut {X : Points 7} (h : smallSeven X) {i j} (hne : i ≠ j) :
    ⟪X i,X j⟫ ≤ 222001/1000000 := by
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact h.2.1 i j h'
  · rw [real_inner_comm]
    exact h.2.1 j i h'

/-- Cut the argument interval at its smallest occupied value. If the wraparound
    sector is empty, five arguments must share four sectors. -/
private theorem gap (S : Finset (Fin 7)) (hs : S.card = 5)
    (a : Fin 7 → ℝ) (ha : ∀ i, -π < a i ∧ a i ≤ π) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ 309/1000 ≤ cos (a i - a j) := by
  let d := 2*π/5
  have hp : 0 < d := by unfold d; positivity
  have hpi : d ≤ π := by unfold d; linarith [pi_pos]
  have hcos : 309/1000 ≤ cos d := by
    rw [show d = 2*(π/5) by unfold d; ring,cos_two_mul,cos_pi_div_five]
    have hx : 2236/1000 ≤ Real.sqrt 5 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  obtain ⟨m,hm,hmn⟩ := S.exists_min_image a (Finset.card_pos.mp (by omega))
  by_cases he : ∃ i ∈ S, 4*d ≤ a i - a m
  · obtain ⟨i,hi,h4⟩ := he
    refine ⟨i,hi,m,hm,fun e => ?_,hcos.trans ?_⟩
    · rw [e] at h4;linarith
    rw [← cos_two_pi_sub (a i-a m)]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [(ha i).2,(ha m).1]) hpi
      (by unfold d at h4 ⊢; linarith)
  push Not at he
  let k := fun i => ⌊(a i - a m)/d⌋₊
  have hf (i) (hi : i ∈ S) : 0 ≤ (a i - a m)/d :=
    div_nonneg (sub_nonneg.mpr (hmn i hi)) hp.le
  have hk : Set.MapsTo k (S : Set (Fin 7)) (Finset.range 4 : Set ℕ) := by
    intro i hi
    apply Finset.mem_range.mpr
    unfold k
    rw [Nat.floor_lt (hf i hi),div_lt_iff₀ hp]
    simpa using he i hi
  obtain ⟨i,hi,j,hj,hn,hk'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s:=S) (t:=Finset.range 4)
    (by rw [Finset.card_range,hs]; decide) hk
  have h1 (t) (ht : t ∈ S) : (k t:ℝ)*d ≤ a t - a m :=
    (le_div_iff₀ hp).mp (Nat.floor_le (hf t ht))
  have h2 (t) : a t - a m < ((k t:ℝ)+1)*d :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  refine ⟨i,hi,j,hj,hn,hcos.trans ?_⟩
  rw [← Real.cos_abs (a i-a j)]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi
  have hl := h1 i hi
  have hu := h2 i
  rw [hk'] at hl hu
  exact abs_le.mpr ⟨by linarith [h2 j],by linarith [h1 j hj]⟩

private def side (x : E) : ℂ := ⟨x 0,x 1⟩

private theorem polar (x y : E) :
    ⟪x,y⟫ = ‖side x‖ * ‖side y‖ * cos ((side x).arg - (side y).arg) + x 2*y 2 := by
  rw [coord,cos_sub]
  have ha (p) : ‖side p‖ * cos (side p).arg = p 0 := Complex.norm_mul_cos_arg _
  have hb (p) : ‖side p‖ * sin (side p).arg = p 1 := Complex.norm_mul_sin_arg _
  conv_lhs => rw [←ha x,←ha y,←hb x,←hb y]
  ring

private theorem radial {x : E} (h : ‖x‖ = 1) :
    ‖side x‖ ^ 2 + x 2 ^ 2 = 1 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  change x 0*x 0 + x 1*x 1 + x 2^2 = 1
  nlinarith [unit_sq h]

private theorem narrow {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hx' : |x 2| ≤ 255/1000) (hy' : |y 2| ≤ 255/1000)
    (hc : 309/1000 ≤ cos ((side x).arg - (side y).arg)) :
    222001/1000000 < ⟪x,y⟫ := by
  have hr (a : E) (ha : ‖a‖ = 1) (ha' : |a 2| ≤ 255/1000) :
      966/1000 ≤ ‖side a‖ := by
    obtain ⟨h1,h2⟩ := abs_le.mp ha'
    nlinarith [radial ha,norm_nonneg (side a)]
  have hm := mul_le_mul (hr _ hx hx') (hr _ hy hy') (by norm_num) (norm_nonneg _)
  have hb := mul_le_mul hm hc (by norm_num) (by positivity)
  have hz := mul_le_mul hx' hy' (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hz
  rw [polar]
  linarith [(abs_le.mp hz).1]

private theorem antic {X : Points 7} (h : smallSeven X) {i j : Fin 7} (hij : i ≠ j) :
    -499/500 < ⟪X i,X j⟫ := by
  by_contra! ha
  have hu := h.1.2
  have hs : ‖X i + X j‖ ≤ 64/1000 := by
    have he := norm_add_sq_real (X i) (X j)
    rw [hu,hu] at he
    nlinarith
  have hd : 1998/1000 ≤ ‖X i - X j‖ := by
    have he := norm_sub_sq_real (X i) (X j)
    rw [hu,hu] at he
    nlinarith [norm_nonneg (X i-X j)]
  obtain ⟨Q,hQ⟩ := put (sub_ne_zero.mpr (h.1.1.ne hij))
  let S : Finset (Fin 7) := {i,j}ᶜ
  have hs' : S.card = 5 := by simp [S,Finset.card_compl,hij]
  have band (k : Fin 7) (hk : k ∈ S) : |Q (X k) 2| ≤ 255/1000 := by
    simp [S] at hk
    have hh := abs_real_inner_le_norm (X k) (X i + X j)
    rw [hu,one_mul,inner_add_right] at hh
    have hw := hQ (X k)
    rw [inner_sub_right] at hw
    apply le_of_mul_le_mul_left _ (show 0 < ‖X i-X j‖ by linarith)
    rw [← abs_of_pos (show 0 < ‖X i-X j‖ by linarith),← abs_mul,hw,
      abs_of_pos (show 0 < ‖X i-X j‖ by linarith)]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).1,cut h hk.2],
      by linarith [(abs_le.mp hh).1,cut h hk.1]⟩
  obtain ⟨k,hk,l,hl,hkl,hg⟩ := gap S hs' (fun t => (side (Q (X t))).arg)
    (fun _ => ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩)
  have hh := narrow ((Q.norm_map _).trans (hu k)) ((Q.norm_map _).trans (hu l))
    (band k hk) (band l hl) hg
  rw [Q.inner_map_map] at hh
  exact (cut h hkl).not_gt hh

private theorem hclose {x y : E} {k : Fin 3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : 158/100 ≤ |x k + y k|) : 222001/1000000 < ⟪x,y⟫ := by
  have he := norm_add_sq_real x y
  rw [hx,hy] at he
  have hh : |x k+y k| ≤ ‖x+y‖ := by
    change ‖(x+y) k‖ ≤ ‖x+y‖
    exact PiLp.norm_apply_le _ _
  nlinarith

private def bucket (x : E) : Fin 3 :=
  if x 0 < -79/100 then 0 else if x 1 < 0 then 1 else 2

private theorem east {x : E} (hu : ‖x‖ = 1) (hz : x 2 = 0)
    (ha : -79/100 ≤ x 0) (hb : x 0 ≤ 3/8) :
    61/100 ≤ |x 1| ∧ (0 ≤ x 0 → 92/100 ≤ |x 1|) := by
  have he := unit_sq hu
  rw [hz] at he
  constructor
  · nlinarith [sq_abs (x 1),abs_nonneg (x 1)]
  · intro h
    nlinarith [sq_abs (x 1),abs_nonneg (x 1)]

private theorem big {a b : ℝ} (ha : -79/100 ≤ a) (hb : a ≤ 3/8)
    (hc : -79/100 ≤ b) (hd : b ≤ 3/8) : -237/800 ≤ a*b := by
  rcases le_total 0 a with h|h
  · nlinarith [mul_nonneg h (sub_nonneg.mpr hc)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hd)]

private theorem close {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : x 2 = 0) (hw : y 2 = 0) (ha : x 0 ≤ 3/8) (hb : y 0 ≤ 3/8)
    (he : bucket x = bucket y) : 222001/1000000 < ⟪x,y⟫ := by
  unfold bucket at he
  by_cases h₁ : x 0 < -79/100
  · by_cases h₂ : y 0 < -79/100
    · exact hclose (k:=0) hx hy (by rw [abs_of_neg (by linarith : x 0+y 0 < 0)];linarith)
    simp [h₁,h₂] at he
    split at he <;> contradiction
  by_cases h₂ : y 0 < -79/100
  · simp [h₁,h₂] at he
    split at he <;> contradiction
  rw [ite_eq_right h₁,ite_eq_right h₂] at he
  have hh : x 1*y 1 = |x 1| * |y 1| := by
    rw [← abs_mul,abs_of_nonneg]
    by_cases hx' : x 1 < 0 <;> by_cases hy' : y 1 < 0 <;> simp [hx',hy'] at he
    · exact mul_nonneg_of_nonpos_of_nonpos hx'.le hy'.le
    · exact mul_nonneg (not_lt.mp hx') (not_lt.mp hy')
  rw [coord,hz,hh]
  obtain ⟨u,v⟩ := east hx hz (not_lt.mp h₁) ha
  obtain ⟨w,t⟩ := east hy hw (not_lt.mp h₂) hb
  have hbig := big (not_lt.mp h₁) ha (not_lt.mp h₂) hb
  rcases le_total 0 (x 0) with hp|hp
  · nlinarith [mul_le_mul (v hp) w (by norm_num) (abs_nonneg _)]
  rcases le_total 0 (y 0) with hq|hq
  · nlinarith [mul_le_mul u (t hq) (by norm_num) (abs_nonneg _)]
  · nlinarith [mul_le_mul u w (by norm_num) (abs_nonneg _),
      mul_nonneg_of_nonpos_of_nonpos hp hq]

private theorem far {X : Points 7} (h : smallSeven X)
    (a : Fin 4 → Fin 7) (ha : Function.Injective a)
    (Q : O) (hp : ∀ i, Q (X (a i)) 2 = 0)
    (k : Fin 7) (hk : k ∉ Set.range a) : 79/100 < |Q (X k) 2| := by
  by_contra! he
  let y := Q (X k)
  have hy : ‖y‖ = 1 := (Q.norm_map _).trans (h.1.2 k)
  have hr : 3/5 ≤ ‖side y‖ := by
    change |y 2| ≤ 79/100 at he
    nlinarith [radial hy,abs_nonneg (y 2),sq_abs (y 2),norm_nonneg (side y)]
  let z := xyz ‖side y‖ 0 (y 2)
  have hz : ‖y‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hy,EuclideanSpace.norm_sq_eq]
    simpa [z,xyz,Fin.sum_univ_three] using (radial hy).symm
  let B : O := (ℝ ∙ (y-z))ᗮ.reflection
  have hB : B y = z := Submodule.reflection_sub hz
  have hN : B N = N := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,real_inner_comm,
      inner_sub_left,height,height]
    simp [z,xyz]
  let R := Q.trans B
  have hw (i) : R (X (a i)) 2 = 0 := by
    rw [← height]
    change ⟪B (Q (X (a i))),N⟫ = 0
    conv_lhs => rhs; rw [← hN]
    rw [B.inner_map_map,height,hp]
  have hu (i) : R (X i) 0 * ‖side y‖ + R (X i) 2 * y 2 = ⟪X i,X k⟫ := by
    have hh : ⟪R (X i), B y⟫ = ⟪X i,X k⟫ := R.inner_map_map _ _
    rw [hB,coord] at hh
    simpa [z,xyz] using hh
  have hx (i) : R (X (a i)) 0 ≤ 3/8 := by
    have hi : a i ≠ k := fun e => hk ⟨i,e⟩
    have hh := hu (a i)
    rw [hw] at hh
    apply le_of_mul_le_mul_right _ (show 0 < ‖side y‖ by linarith)
    linarith [cut h hi]
  have hn (i) : ‖R (X (a i))‖ = 1 := (R.norm_map _).trans (h.1.2 _)
  obtain ⟨i,j,hij,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => bucket (R (X (a i)))) (by simp)
  have hh := close (hn i) (hn j) (hw i) (hw j) (hx i) (hx j) heq
  rw [R.inner_map_map] at hh
  exact (cut h (ha.ne hij)).not_gt hh

private theorem span4 {X : Points 7} (h : smallSeven X)
    (a : Fin 4 → Fin 7) (ha : Function.Injective a) : FullRank (X ∘ a) := by
  let W := Submodule.span ℝ (Set.range (X ∘ a))
  change W = ⊤
  by_contra he
  have hW : Wᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp he
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨Q,hQ⟩ := put hn
  have hp (i) : Q (X (a i)) 2 = 0 := by
    have hh := hQ (X (a i))
    have h0 : ⟪X (a i),v⟫ = 0 := (W.mem_orthogonal v).mp hv _
      (Submodule.subset_span (Set.mem_range_self i))
    rw [h0] at hh
    exact (mul_eq_zero.mp hh).resolve_left (norm_ne_zero_iff.mpr hn)
  let S := (Finset.univ.image a)ᶜ
  have hs : S.card = 3 := by simp [S,Finset.card_compl,Finset.card_image_of_injective _ ha]
  have hb (i) (hi : i ∈ S) := far h a ha Q hp i (by simpa [S] using hi)
  let tag := fun i => decide (0 ≤ Q (X i) 2)
  have hm : Set.MapsTo tag (S : Set (Fin 7)) ((Finset.univ : Finset Bool) : Set Bool) :=
    fun _ _ => Finset.mem_univ _
  obtain ⟨i,hi,j,hj,hij,heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s:=S) (t:=(Finset.univ : Finset Bool))
      (by simp [hs]) hm
  have H : 158/100 ≤ |Q (X i) 2 + Q (X j) 2| := by
    simp [tag] at heq
    by_cases hi' : 0 ≤ Q (X i) 2
    · have hj' := heq.mp hi'
      have h1 := hb i hi
      have h2 := hb j hj
      rw [abs_of_nonneg hi'] at h1
      rw [abs_of_nonneg hj'] at h2
      linarith [le_abs_self (Q (X i) 2 + Q (X j) 2)]
    · have hj' := mt heq.mpr hi'
      have h1 := hb i hi
      have h2 := hb j hj
      rw [abs_of_neg (not_le.mp hi')] at h1
      rw [abs_of_neg (not_le.mp hj')] at h2
      linarith [neg_le_abs (Q (X i) 2 + Q (X j) 2)]
  have hh := hclose (k:=2) ((Q.norm_map _).trans (h.1.2 i)) ((Q.norm_map _).trans (h.1.2 j)) H
  rw [Q.inner_map_map] at hh
  exact (cut h hij).not_gt hh

private def bad (X : Points 7) (t i j : Fin 7) :=
  X t ∈ Submodule.span ℝ {X i,X j}

private theorem swap {X : Points 7} {t i j} (h : bad X t i j) : bad X t j i := by
  unfold bad at *
  rwa [Set.pair_comm]

private theorem recover {X : Points 7} (h : smallSeven X) {t i j}
    (ht : t ≠ i) (hb : bad X t i j) :
    X j ∈ Submodule.span ℝ {X t,X i} := by
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp hb
  have hne : b ≠ 0 := by
    intro hz
    rw [hz,zero_smul,add_zero] at he
    have ha : |a| = 1 := by
      have hh := congrArg norm he
      simpa [norm_smul,h.1.2] using hh
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp ha with ha|ha
    · rw [ha,one_smul] at he
      exact ht (h.1.1 he.symm)
    · rw [ha,neg_one_smul] at he
      have hh := antic h ht
      rw [← he,inner_neg_left,real_inner_self_eq_norm_sq,h.1.2] at hh
      norm_num at hh
  rw [← Submodule.smul_mem_iff _ hne,show b • X j = X t - a • X i by rw [←he,add_sub_cancel_left]]
  exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private theorem unique {X : Points 7} (h : smallSeven X) {t i j k}
    (hti : t ≠ i) (htj : t ≠ j) (htk : t ≠ k) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (h1 : bad X t i j) (h2 : bad X t i k) : False := by
  let a : Fin 4 → Fin 7 := ![t,i,j,k]
  have ha : Function.Injective a := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp [a,hti,htj,htk,hij,hik,hjk,Ne.symm hti,Ne.symm htj,Ne.symm htk,
        Ne.symm hij,Ne.symm hik,Ne.symm hjk] at huv ⊢
  let W := Submodule.span ℝ {X t,X i}
  have hw : W = ⊤ := by
    apply top_unique
    rw [← show Submodule.span ℝ (Set.range (X ∘ a)) = ⊤ from span4 h a ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    fin_cases u
    · exact Submodule.subset_span (by simp [a])
    · exact Submodule.subset_span (by simp [a])
    · exact recover h hti h1
    · exact recover h hti h2
  have hr : Module.finrank ℝ W ≤ 2 := by
    classical
    refine (finrank_span_le_card ({X t,X i} : Set E)).trans ?_
    by_cases eq : X t = X i <;> simp [eq]
  rw [hw] at hr
  simp [E] at hr

private theorem form {X : Points 7} {t i j} (h : ¬ bad X t i j) :
    ∃ F : E →ₗ[ℝ] ℝ, F (X t) ≠ 0 ∧ F (X i) = 0 ∧ F (X j) = 0 := by
  obtain ⟨f,hf,hw⟩ := Submodule.exists_le_ker_of_notMem h
  exact ⟨f,hf,hw (Submodule.subset_span (by simp)),hw (Submodule.subset_span (by simp))⟩

private theorem separate {X : Points 7} (h : smallSeven X) {e : Fin 5 → Fin 7}
    (he : Function.Injective e) (i : Fin 5) :
    ∃ F G : E →ₗ[ℝ] ℝ, F (X (e i)) ≠ 0 ∧ G (X (e i)) ≠ 0 ∧
      ∀ j, j ≠ i → F (X (e j)) = 0 ∨ G (X (e j)) = 0 := by
  let u := e ∘ i.succAbove
  have hu : Function.Injective u := he.comp Fin.succAbove_right_injective
  have ht (j) : e i ≠ u j := he.ne (Fin.succAbove_ne _ _).symm
  have cover (j) (hj : j ≠ i) :
      e j = u 0 ∨ e j = u 1 ∨ e j = u 2 ∨ e j = u 3 := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have matchings :
      (¬ bad X (e i) (u 0) (u 1) ∧ ¬ bad X (e i) (u 2) (u 3)) ∨
      (¬ bad X (e i) (u 0) (u 2) ∧ ¬ bad X (e i) (u 1) (u 3)) := by
    have no (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :=
      unique h (ht a) (ht b) (ht c) (hu.ne hab) (hu.ne hac) (hu.ne hbc)
    by_cases ha : bad X (e i) (u 0) (u 1)
    · right
      exact ⟨no 0 1 2 (by decide) (by decide) (by decide) ha,
        no 1 0 3 (by decide) (by decide) (by decide) (swap ha)⟩
    by_cases hb : bad X (e i) (u 2) (u 3)
    · right
      exact ⟨fun hc => no 2 3 0 (by decide) (by decide) (by decide) hb (swap hc),
        fun hc => no 3 2 1 (by decide) (by decide) (by decide) (swap hb) (swap hc)⟩
    exact Or.inl ⟨ha,hb⟩
  rcases matchings with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    obtain ⟨F,hF,a,b⟩ := form ha <;> obtain ⟨G,hG,c,d⟩ := form hb <;>
    refine ⟨F,G,hF,hG,fun j hj => ?_⟩ <;>
    rcases cover j hj with e'|e'|e'|e' <;> rw [e'] <;> simp [a,b,c,d]

private theorem li {X : Points 7} (h : smallSeven X)
    (e : Fin 5 → Fin 7) (he : Function.Injective e) :
    LinearIndependent ℝ (outerSeven X ∘ e) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨F,G,hF,hG,hkill⟩ := separate h he i
  have hcol (j : Fin 3) : ∑ t, (c t * X (e t) j) • X (e t) = 0 := by
    apply PiLp.ext
    intro k
    have hh := congrFun (congrFun hc j) k
    simpa [WithLp.ofLp_sum,Finset.sum_apply,outerSeven,mul_assoc] using hh
  have hv : ∑ t, (c t * F (X (e t))) • X (e t) = 0 := by
    apply PiLp.ext
    intro k
    have hh := congrArg F (hcol k)
    simpa [map_sum,WithLp.ofLp_sum,Finset.sum_apply,mul_assoc,mul_left_comm,mul_comm] using hh
  have hg := congrArg G hv
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hg
  · simp [map_smul,hG,hF] at hg
    exact hg
  · intro j _ hj
    rcases hkill j hj with ha|ha <;> simp [ha]

end

end M855

theorem verifiedM855 : M855 := by
  intro X h
  refine ⟨?_,M855.span4 h,M855.li h,?_⟩
  · rintro _ ⟨i,j,hij,rfl⟩
    exact M855.antic h hij.ne
  · let e := fun i : Fin 5 => (⟨i.val,by omega⟩ : Fin 7)
    have he : Function.Injective e := by
      intro i j h'
      exact Fin.ext (congrArg (fun z : Fin 7 => z.val) h')
    have hli := M855.li h e he
    have hs : Submodule.span ℝ (Set.range (outerSeven X ∘ e)) ≤
        Submodule.span ℝ (Set.range (outerSeven X)) :=
      Submodule.span_mono (Set.range_comp_subset_range _ _)
    have hh := Submodule.finrank_mono hs
    rw [finrank_span_eq_card hli,Fintype.card_fin] at hh
    exact hh

end Sphere.Proofs
