import SphereTasks.Part4
import Mathlib.Algebra.BigOperators.Field
import SphereWork.M440.Sums
import SphereWork.M440.Hermite
import SphereWork.M440.Polar
import SphereWork.M440.Edges
import SphereWork.M440.MirrorCount

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks
open M440Work
open scoped RealInnerProductSpace BigOperators

private def B (t : ℝ) : ℝ := (3/4)*(1+t)
private def U (q : ℝ) : ℝ := 3*(1-q)/2
private def T (q r g : ℝ) : ℝ := gapBase q r g + Real.sqrt (q*r)
private def W (q r g : ℝ) : ℝ := gapBase q r g - Real.sqrt (q*r)

private lemma B_mono : Monotone B := by
  intro a b h
  dsimp [B]
  linarith

private lemma B_nonneg {t : ℝ} (ht : -1 ≤ t) : 0 ≤ B t := by
  dsimp [B]
  linarith

private lemma B_inner_nonneg (X : Points 8) (hX : Configuration X) (i j : Fin 8) :
    0 ≤ B ⟪X i,X j⟫ := B_nonneg (unit_inner_bounds (hX.2 i) (hX.2 j)).1

private lemma J24_lt (h : M405) : normalizedJ 24 < 12 := by
  have hval := (h.2.2.2.2 (1/3 : ℝ) (by norm_num) (by norm_num)).2.1
    (fun t => B t ^ 24)
  change Energy (dot fun t => B t ^ 24) qEight = squareEnergy (fun t => B t ^ 24) (1/3) at hval
  rw [show normalizedJ 24 = Energy (dot fun t => B t ^ 24) qEight by
    exact (normalized_energy qEight 24).symm, hval]
  let r := Real.sqrt 2
  have hr : 7/5 ≤ r := Real.le_sqrt_of_sq_le (by norm_num)
  have hrp : 0 < r := by linarith
  have hdiv : 0 ≤ 1 / (2*r) := by positivity
  have hdiv2 : 1/(2*r) ≤ 5/14 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h1 : B (1/3) = 1 := by norm_num [B]
  have h2 : B (2*(1/3)-1) = 1/2 := by norm_num [B]
  have h3 : B (-(1/3)+(1-1/3)/r) = 1/2+1/(2*r) := by
    unfold B
    field_simp [hrp.ne']
    ring
  have h4 : B (-(1/3)-(1-1/3)/r) = 1/2-1/(2*r) := by
    unfold B
    field_simp [hrp.ne']
    ring
  change 8*B (1/3)^24 + 4*B (2*(1/3)-1)^24 +
    8*B (-(1/3)+(1-1/3)/r)^24 + 8*B (-(1/3)-(1-1/3)/r)^24 < 12
  rw [h1,h2,h3,h4]
  have hp := pow_le_pow_left₀ (show 0 ≤ 1/2+1/(2*r) by linarith)
    (show 1/2+1/(2*r) ≤ 6/7 by linarith) 24
  have hm := pow_le_pow_left₀ (show 0 ≤ 1/2-1/(2*r) by linarith)
    (show 1/2-1/(2*r) ≤ 1/2 by linarith) 24
  norm_num at *
  linarith only [hp,hm]

private lemma normalized_eq (X : Points 8) (k : ℕ) :
    Energy (dot fun t => B t ^ k) X = (3/4 : ℝ)^k * shiftSum X k :=
  normalized_energy X k

private lemma normalized_ref (k : ℕ) :
    Energy (dot fun t => B t ^ k) qEight = normalizedJ k :=
  normalized_eq _ _

private lemma compare_of_normalized (X : Points 8) (k : ℕ)
    (h : normalizedJ k < Energy (dot fun t => B t ^ k) X) :
    shiftSum qEight k < shiftSum X k := by
  rw [normalizedJ,normalized_eq] at h
  by_contra! hn
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (3/4 : ℝ)^k))) h

private lemma compare_small_pair (X : Points 8) (hX : Configuration X)
    (L : Fin 4 × Bool ≃ Fin 8) (q : Fin 4 → ℝ)
    (hi : ∀ i, ⟪X (L (i,false)), X (L (i,true))⟫ = 1-2*q i)
    (k : ℕ) (c : ℝ) (hc : c ≤ 1) (hj : normalizedJ k < U c ^ k) (i : Fin 4) (hq : q i ≤ c) :
    normalizedJ k < Energy (dot fun t => B t ^ k) X := by
  have hle : U c ≤ B ⟪X (L (i,false)), X (L (i,true))⟫ := by
    rw [hi]
    dsimp [U,B]
    linarith
  refine hj.trans_le ((pow_le_pow_left₀ (by unfold U; linarith) hle k).trans ?_)
  exact inside_lower X L _ (fun a b => pow_nonneg (B_inner_nonneg X hX a b) _) i

private lemma sum_gap_lines (A P M g : Fin 4 → ℝ) (s : ℝ) (hg : ∑ i, g i = 2) :
    (∑ i, ((A i + A (next i))/2 + 2*P i + 2*M i + s*(g i-1/2))) =
      (∑ i, ((A i + (P i+P i)) + (M i+M i))) := by
  have hhalves : (∑ _ : Fin 4, (1/2:ℝ)) = 2 := by
    norm_num [Finset.sum_const,nsmul_eq_mul]
  simp only [Finset.sum_add_distrib,add_div,mul_sub,←Finset.sum_div,←Finset.mul_sum,
    Finset.sum_sub_distrib,sum_rotate,hg,hhalves]
  ring

private lemma sum_tail_lines (A P g : Fin 4 → ℝ) (s : ℝ) (hg : ∑ i, g i = 2) :
    (∑ i, ((A i + A (next i))/2 + 2*P i + s*(g i-1/2))) =
      (∑ i, (A i + P i + P i)) := by
  simpa [add_assoc] using sum_gap_lines A P (fun _ => 0) g s hg

private lemma cubic_cmp (h : M405) (X : Points 8) (hX : Configuration X)
    (a b : ℝ) (k : ℕ) (hab : cubicPositive k a b) :
    Energy (dot (cubicAt (fun t => B t ^ k) a b)) qEight ≤
      Energy (dot (cubicAt (fun t => B t ^ k) a b)) X := by
  obtain ⟨c,d,e,f,hd,he,hf,hc⟩ := hab
  have hfun : (fun t => B t ^ k) = (fun t : ℝ => (3*(1+t)/4)^k) := by
    funext t
    congr 1
    unfold B
    ring
  have hh : cubicAt (fun t => B t ^ k) a b = fun t => c+d*t+e*t^2+f*t^3 := by
    rw [hfun]
    exact funext hc
  rw [hh,cubic_energy,cubic_energy]
  obtain ⟨m1,m2,m3⟩ := lower_moments X qEight hX h.2.1 h.2.2.1
  linarith only [mul_le_mul_of_nonneg_left m1 hd.le,mul_le_mul_of_nonneg_left m2 he.le,
    mul_le_mul_of_nonneg_left m3 hf.le]

private lemma rem_split (X : Points 8) (a b : ℝ) (k : ℕ) :
    Energy (dot fun t => B t ^ k) X =
      Energy (dot (cubicAt (fun t => B t ^ k) a b)) X +
      Energy (dot (remPower k (3/4) a b)) X := by
  simp only [Energy,dot,remPower,B,Finset.sum_sub_distrib]
  ring

private lemma mirror_low (h438 : M438) (h405 : M405)
    (X : Points 8) (hX : Configuration X) (L : Fin 4 × Bool ≃ Fin 8) (q g : Fin 4 → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hg : ∀ i, 0 ≤ g i) (hg2 : ∑ i, g i = 2)
    (hI : ∀ i, ⟪X (L (i,false)),X (L (i,true))⟫ = 1-2*q i)
    (hT : ∀ i b c, ⟪X (L (i,b)),X (L (next i,c))⟫ =
        gapBase (q i) (q (next i)) (g i) + sign b * sign c * Real.sqrt (q i*q (next i)))
    (k : ℕ) (hk4 : 4 ≤ k) (hk23 : k ≤ 23) :
    normalizedJ k < Energy (dot fun t => B t ^ k) X := by
  obtain ⟨a,b,s,q₀,ha,hab,hb,hc,hs,hq₀,hj,hlocal⟩ := h438 k hk4 hk23
  by_cases ht : ∀ i, q₀ ≤ q i
  swap
  · push_neg at ht
    obtain ⟨i,hi⟩ := ht
    exact compare_small_pair X hX L q hI k q₀ hq₀.2 (hj ((hq i).1.trans_lt hi)) i hi.le
  let R := remPower k (3/4) a b
  let A (i : Fin 4) := R (1-2*q i)
  let D (i : Fin 4) := R (T (q i) (q (next i)) (g i))
  let F (i : Fin 4) := R (W (q i) (q (next i)) (g i))
  have hrr : remSum8 k a b < (∑ i, ((A i + (D i+D i)) + (F i+F i))) := by
    rw [← sum_gap_lines A D F g s hg2]
    have hsum : (∑ _ : Fin 4, (remSum8 k a b /4)) <
        (∑ i, ((A i+A (next i))/2 + 2*D i + 2*F i+s*(g i-1/2))) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      exact hlocal (q i) (q (next i)) (g i)
        ⟨ht i,(hq i).2⟩ ⟨ht (next i),(hq (next i)).2⟩ (hg i)
    have hleft : (∑ _ : Fin 4, (remSum8 k a b /4)) = remSum8 k a b := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring
    rwa [hleft] at hsum
  have hpair :
      (∑ i, ((A i + (D i+D i)) + (F i+F i))) =
      pairedSum (fun i j => R ⟪X (L i),X (L j)⟫) := by
    unfold pairedSum
    apply Finset.sum_congr rfl
    intro i _
    dsimp [A,D,F]
    rw [hI,hT,hT,hT,hT]
    simp [T,W,sign,sub_eq_add_neg] <;> ring
  have hnon (i j : Fin 8) : 0 ≤ R ⟪X i,X j⟫ :=
    rem_nonneg k (3/4) a b _ hk4 (by norm_num) ha hab (unit_inner_bounds (hX.2 i) (hX.2 j)).1
  have hf := hrr.trans_le (hpair.le.trans (paired_lower X L R hnon))
  have hcr := cubic_cmp h405 X hX a b k hc
  rw [← normalized_ref,rem_split,rem_split]
  exact add_lt_add_of_le_of_lt hcr hf

private lemma cutoff24 : (12:ℝ) < U 0.26 ^ 24 := by
  have hU : U 0.26 = 111/100 := by norm_num [U]
  have h8 : (23/10:ℝ) ≤ (111/100:ℝ)^8 := by norm_num
  rw [hU]
  calc
    (12:ℝ) < (23/10:ℝ)^3 := by norm_num
    _ ≤ ((111/100:ℝ)^8)^3 := pow_le_pow_left₀ (by norm_num) h8 3
    _ = (111/100:ℝ)^24 := by rw [← pow_mul]

private lemma mirror_support_24 (h439 : M439)
    (X : Points 8) (L : Fin 4 × Bool ≃ Fin 8) (q g : Fin 4 → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hg : ∀ i, 0 ≤ g i) (hg2 : ∑ i, g i = 2)
    (ht : ∀ i, (0.26:ℝ) ≤ q i)
    (hI : ∀ i, ⟪X (L (i,false)),X (L (i,true))⟫ = 1-2*q i)
    (hT : ∀ i b c, ⟪X (L (i,b)),X (L (next i,c))⟫ =
        gapBase (q i) (q (next i)) (g i) + sign b * sign c * Real.sqrt (q i*q (next i))) :
    (12:ℝ) ≤ ∑ i : Fin 12, ((tailLabels (fun a b => B ⟪X (L a),X (L b)⟫) i)^24) := by
  let A (i : Fin 4) := U (q i) ^ 24
  let D (i : Fin 4) := B (T (q i) (q (next i)) (g i)) ^ 24
  let G : (Fin 4 × Bool) → (Fin 4 × Bool) → ℝ := fun i j => B ⟪X (L i),X (L j)⟫
  change (12:ℝ) ≤ ∑ i : Fin 12, ((tailLabels G i)^24)
  rw [tail_pow G 24]
  have hsum : 12 ≤ (∑ i, (A i + D i + D i)) := by
    rw [← sum_tail_lines A D g (24*Real.pi) hg2]
    have hh (i : Fin 4) : 3 ≤ (A i+A (next i))/2+2*D i+24*Real.pi*(g i-1/2) := by
      have hd : B (T (q i) (q (next i)) (g i)) =
          3*(1+gapBase (q i) (q (next i)) (g i)+Real.sqrt (q i*q (next i)))/4 := by
        unfold B T
        ring
      simpa only [A,U,D,hd] using h439 (q i) (q (next i)) (g i)
        ⟨ht i,(hq i).2⟩ ⟨ht (next i),(hq (next i)).2⟩ (hg i)
    have h : (∑ _ : Fin 4, (3:ℝ)) ≤
        (∑ i, ((A i+A (next i))/2+2*D i+24*Real.pi*(g i-1/2))) :=
      Finset.sum_le_sum fun i _ => hh i
    norm_num [Finset.sum_const,nsmul_eq_mul] at h
    exact h
  have hbase (i : Fin 4) : B (1-2*q i) = U (q i) := by unfold B U; ring
  have he : (∑ i, (A i + D i + D i)) =
      tailSum (fun i j => (G i j)^24) := by
    unfold tailSum
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [A,D,G]
    rw [hI,hT,hT,hbase]
    simp [T,sign]
  exact he ▸ hsum

private lemma lift_support (h427 : M427) (G : (Fin 4 × Bool) → (Fin 4 × Bool) → ℝ)
    (hG : ∀ i j, 0 ≤ G i j) (k : ℕ) (hk : 24 ≤ k)
    (hsum : (12:ℝ) ≤ (∑ i : Fin 12, ((tailLabels G i)^24))) :
    (12:ℝ) ≤ ∑ i : Fin 12, ((tailLabels G i)^k) := by
  have hz (i : Fin 12) : 0 ≤ tailLabels G i := by
    fin_cases i
    · exact hG (0,false) (0,true)
    · exact hG (1,false) (1,true)
    · exact hG (2,false) (2,true)
    · exact hG (3,false) (3,true)
    · exact hG (0,false) (1,false)
    · exact hG (1,false) (2,false)
    · exact hG (2,false) (3,false)
    · exact hG (3,false) (0,false)
    · exact hG (0,true) (1,true)
    · exact hG (1,true) (2,true)
    · exact hG (2,true) (3,true)
    · exact hG (3,true) (0,true)
  have htail := h427.2.1 12 24 k (tailLabels G) (by decide) hk hz
  change (12:ℝ) + ((k:ℝ)/24) * ((∑ i : Fin 12, ((tailLabels G i)^24))-12) ≤
    (∑ i : Fin 12, ((tailLabels G i)^k)) at htail
  have hn0 : 0 ≤ (k:ℝ)/24 := by positivity
  exact (le_add_of_nonneg_right (mul_nonneg hn0 (sub_nonneg.mpr hsum))).trans htail

private lemma mirror_high (h439 : M439) (h427 : M427) (h405 : M405)
    (X : Points 8) (hX : Configuration X) (L : Fin 4 × Bool ≃ Fin 8) (q g : Fin 4 → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hg : ∀ i, 0 ≤ g i) (hg2 : ∑ i, g i = 2)
    (hI : ∀ i, ⟪X (L (i,false)),X (L (i,true))⟫ = 1-2*q i)
    (hT : ∀ i b c, ⟪X (L (i,b)),X (L (next i,c))⟫ =
        gapBase (q i) (q (next i)) (g i) + sign b * sign c * Real.sqrt (q i*q (next i)))
    (k : ℕ) (hk : 24 ≤ k) :
    normalizedJ k < Energy (dot fun t => B t ^ k) X := by
  have hj : normalizedJ k < 12 := (h427.1 hk).trans_lt (J24_lt h405)
  by_cases ht : ∀ i, (0.26 : ℝ) ≤ q i
  · let G : (Fin 4 × Bool) → (Fin 4 × Bool) → ℝ := fun i j => B ⟪X (L i),X (L j)⟫
    have hG (i j : Fin 4 × Bool) : 0 ≤ G i j := B_inner_nonneg X hX (L i) (L j)
    have h24 : 12 ≤ ∑ i : Fin 12, ((tailLabels G i)^24) :=
      mirror_support_24 h439 X L q g hq hg hg2 ht hI hT
    have hk12 : 12 ≤ ∑ i : Fin 12, ((tailLabels G i)^k) := lift_support h427 G hG k hk h24
    rw [tail_pow G k] at hk12
    have ht2 : tailSum (fun i j => (G i j)^k) ≤ Energy (dot fun t => B t ^ k) X :=
      tail_lower X L (fun t => B t ^ k) (fun i j => pow_nonneg (B_inner_nonneg X hX i j) k)
    exact hj.trans_le (hk12.trans ht2)
  · push_neg at ht
    obtain ⟨i,hi⟩ := ht
    have hU : (1:ℝ) ≤ U 0.26 := by norm_num [U]
    have hb : normalizedJ k < U 0.26 ^ k :=
      (hj.trans cutoff24).trans_le (pow_le_pow_right₀ hU hk)
    exact compare_small_pair X hX L q hI k 0.26 (by norm_num) hb i hi.le

theorem verifiedM440 (hM438 : M438) (hM439 : M439) (hM427 : M427) (hM437 : M437)
    (hM411 : M411) (hM402 : M402) (hM405 : M405) : M440 := by
  have cmp : ∀ (X : Points 8) u, Configuration X → Mirror X u → (fixed X u).ncard = 0 →
      ∀ k : ℕ, 4 ≤ k → shiftSum qEight k < shiftSum X k := by
    intro X u hX hm h0 k hk
    by_cases hanti : hasOpposite X
    · exact hM437.1 X hX hanti k hk
    obtain ⟨l,hp,hr⟩ := mirror_four_pairs hX hm h0
    obtain ⟨L,q,g,hq,hg,hg2,hI,hT⟩ := mirror_data X u hm.1 hX l hp hr
    apply compare_of_normalized X k
    by_cases hk' : k ≤ 23
    · exact mirror_low hM438 hM405 X hX L q g hq hg hg2 hI hT k hk hk'
    · exact mirror_high hM439 hM427 hM405 X hX L q g hq hg hg2 hI hT k (by omega)
  refine ⟨cmp,?_⟩
  intro X u hx hm
  apply mirror_even_fixed_of_no_zero hM411 hx hm
  intro hf
  have hX : Configuration X := by obtain ⟨_,_,h⟩ := hx; exact h.1
  obtain ⟨m1,m2,m3⟩ := lower_moments X qEight hX hM405.2.1 hM405.2.2.1
  apply not_realizable_of_shift_compare_four hM402 hX hM405.2.1 _ (cmp X u hX hm hf 4 (by decide)) hx
  intro k hk
  by_cases h : 4 ≤ k
  · exact (cmp X u hX hm hf k h).le
  · interval_cases k
    · rw [shift_one, shift_one]; linarith
    · rw [shift_two, shift_two]; linarith
    · rw [shift_three, shift_three]; linarith

end Sphere.Proofs
