import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamLocal

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M154Work

private lemma codeQ_lt_one : codeQ < 1 := by
  have hs : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  dsimp only [codeQ]
  rw [div_lt_one (by linarith)]
  linarith

private lemma maxLe_symm {n : ℕ} {X : Points n} {t : ℝ} (hM : MaxEq X t)
    {i j : Fin n} (hij : i ≠ j) : ⟪X i, X j⟫ ≤ t := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hM.1 i j h
  · rw [real_inner_comm]; exact hM.1 j i h

private lemma finset_sorted_bij (T : Finset ℝ) :
    ∃ f : Fin T.card → ℝ, StrictMono f ∧ Set.range f = (T : Set ℝ) := by
  induction hcard : T.card generalizing T with
  | zero =>
    have hem : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hem
    refine ⟨fun i => False.elim (Fin.elim0 i), fun i => False.elim (Fin.elim0 i), ?_⟩
    ext x
    simp
  | succ m ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let x₀ := T.min' hne
    have hx₀_mem : x₀ ∈ T := Finset.min'_mem T hne
    let T' := T.erase x₀
    have hcard' : T'.card = m := by
      rw [Finset.card_erase_of_mem hx₀_mem, hcard, Nat.add_sub_cancel]
    obtain ⟨f', hf'_mono, hf'_range⟩ := ih T' hcard'
    let f : Fin (m + 1) → ℝ := fun k => match hk : k.val with
      | 0 => x₀
      | j + 1 => f' ⟨j, by omega⟩
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      rcases i with ⟨iv, hiv⟩
      rcases j with ⟨jv, hjv⟩
      rcases iv with _ | ia <;> rcases jv with _ | jb
      · exfalso; exact Nat.lt_irrefl 0 hij
      · dsimp only [f]
        have hmem : f' ⟨jb, by omega⟩ ∈ T' := by
          have : f' ⟨jb, by omega⟩ ∈ Set.range f' := ⟨_, rfl⟩
          rwa [hf'_range, Finset.mem_coe] at this
        exact lt_of_le_of_ne (Finset.min'_le T _ (Finset.mem_of_mem_erase hmem))
          (Finset.ne_of_mem_erase hmem).symm
      · exfalso; exact Nat.not_lt_zero _ hij
      · dsimp only [f]
        exact hf'_mono (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ_iff.mp hij))
    · ext y
      constructor
      · rintro ⟨⟨kv, hkv⟩, rfl⟩
        rcases kv with _ | k
        · exact hx₀_mem
        · dsimp only [f]
          have hmem : f' ⟨k, by omega⟩ ∈ T' := by
            have : f' ⟨k, by omega⟩ ∈ Set.range f' := ⟨_, rfl⟩
            rwa [hf'_range, Finset.mem_coe] at this
          exact Finset.mem_of_mem_erase hmem
      · intro hy
        by_cases hyx : y = x₀
        · exact ⟨⟨0, Nat.zero_lt_succ m⟩, hyx.symm⟩
        · have hy' : y ∈ T' := Finset.mem_erase.mpr ⟨hyx, hy⟩
          have hyr : y ∈ Set.range f' := by rwa [hf'_range, Finset.mem_coe]
          rcases hyr with ⟨⟨j, hj⟩, rfl⟩
          exact ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, rfl⟩

private lemma cos_nonpos_of_pi_div_two_le_le {x : ℝ}
    (h1 : Real.pi / 2 ≤ x) (h2 : x ≤ 3 * Real.pi / 2) : Real.cos x ≤ 0 := by
  have h : Real.cos (x - Real.pi) = -Real.cos x := by
    rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring
  have h0 : 0 ≤ Real.cos (x - Real.pi) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  linarith

private lemma sin_nonpos_of_neg_pi_le_le_zero {x : ℝ}
    (h1 : -Real.pi ≤ x) (h2 : x ≤ 0) : Real.sin x ≤ 0 := by
  have h : Real.sin (-x) = -Real.sin x := Real.sin_neg x
  have h0 : 0 ≤ Real.sin (-x) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  linarith

private lemma sin_neg_of_pi_lt_lt_two_pi {x : ℝ}
    (h1 : Real.pi < x) (h2 : x < 2 * Real.pi) : Real.sin x < 0 := by
  have h : Real.sin (x - Real.pi) = -Real.sin x := by
    rw [Real.sin_sub, Real.cos_pi, Real.sin_pi]; ring
  have h0 : 0 < Real.sin (x - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

private lemma cos_add_two_pi (x : ℝ) : Real.cos (x + 2 * Real.pi) = Real.cos x :=
  Real.cos_add_two_pi x

private lemma sin_add_two_pi (x : ℝ) : Real.sin (x + 2 * Real.pi) = Real.sin x :=
  Real.sin_add_two_pi x

private lemma cos_sub_two_pi (x : ℝ) : Real.cos (x - 2 * Real.pi) = Real.cos x := by
  have h := cos_add_two_pi (x - 2 * Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma sin_sub_two_pi (x : ℝ) : Real.sin (x - 2 * Real.pi) = Real.sin x := by
  have h := sin_add_two_pi (x - 2 * Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

end M154Work
open M154Work

open Classical in
theorem verifiedM154 (hM149 : M149) (hM170 : M170) : M154 := by
  intro n X t hSt v hv
  have ht0 : 0 < t := hSt.pos
  have htq : t ≤ codeQ := hSt.upper
  have ht1 : t < 1 := lt_of_le_of_lt htq codeQ_lt_one
  have hs2 : 0 < 1 - t ^ 2 := by nlinarith
  have hF : AngleFacts t := hM170 t ht0 htq
  obtain ⟨θ, hθ_range, hθ_pair, hθ_semi⟩ := hM149 X t hSt v hv
  let S : Finset (Fin n) := Finset.univ.filter (fun i => contact X t v i)
  have hS_mem : ∀ i, i ∈ S ↔ contact X t v i := fun i => by simp [S]
  have hS_ne : S.Nonempty := by
    rcases hv with ⟨a, ha⟩
    exact ⟨a, (hS_mem a).mpr ha⟩
  let d : ℕ := S.card
  have hd_pos : 0 < d := Finset.card_pos.mpr hS_ne
  let _ : NeZero d := ⟨hd_pos.ne'⟩
  let T : Finset ℝ := S.image θ
  have hθ_injOn : Set.InjOn θ (S : Set (Fin n)) := by
    intro i hi j hj hij
    exact (hθ_pair i j ((hS_mem i).mp (Finset.mem_coe.mp hi))
      ((hS_mem j).mp (Finset.mem_coe.mp hj))).1 hij
  have hT_card : T.card = d := Finset.card_image_of_injOn hθ_injOn
  obtain ⟨f_raw, hf_mono, hf_range⟩ := finset_sorted_bij T
  let f : Fin d → ℝ := fun k => f_raw ⟨k.val, hT_card.symm ▸ k.isLt⟩
  have hf_strict : StrictMono f := fun i j hij => hf_mono (Fin.mk_lt_mk.mpr hij)
  have hf_memT : ∀ k : Fin d, f k ∈ T := fun k => by
    have : f k ∈ Set.range f_raw := ⟨_, rfl⟩
    rwa [hf_range, Finset.mem_coe] at this
  have hu_ex : ∀ k : Fin d, ∃ i ∈ S, θ i = f k := fun k =>
    Finset.mem_image.mp (hf_memT k)
  choose u hu_memS hu_theta using hu_ex
  have hu_con : ∀ k : Fin d, contact X t v (u k) := fun k => (hS_mem (u k)).mp (hu_memS k)
  have hu_inj : Function.Injective u := by
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exfalso; exact (hf_strict h).ne (by rw [← hu_theta i, ← hu_theta j, hij])
    · rfl
    · exfalso; exact (hf_strict h).ne (by rw [← hu_theta i, ← hu_theta j, hij])
  have hu_mem : ∀ i : Fin n, contact X t v i ↔ ∃ k : Fin d, u k = i := by
    intro i
    constructor
    · intro hi
      have hθi : θ i ∈ Set.range f_raw := by
        rw [hf_range, Finset.mem_coe]
        exact Finset.mem_image.mpr ⟨i, (hS_mem i).mpr hi, rfl⟩
      rcases hθi with ⟨⟨kv, hkv⟩, hfk⟩
      have hkd : kv < d := hT_card ▸ hkv
      refine ⟨⟨kv, hkd⟩, ?_⟩
      exact (hθ_pair (u ⟨kv, hkd⟩) i (hu_con _) hi).1 (by rw [hu_theta]; exact hfk)
    · rintro ⟨k, rfl⟩; exact hu_con k
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    let k0 : Fin d := ⟨0, hd_pos⟩
    obtain ⟨j, hj_con, hj_cos⟩ := hθ_semi (f k0 + Real.pi)
    rcases (hu_mem j).mp hj_con with ⟨kj, rfl⟩
    have hkj : kj = k0 := Fin.ext (by have := kj.isLt; have := k0.isLt; omega)
    rw [hkj, hu_theta k0] at hj_cos
    have hneg : Real.cos (f k0 - (f k0 + Real.pi)) = -1 := by
      rw [show f k0 - (f k0 + Real.pi) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
    linarith
  let gap : Fin d → ℝ := fun k =>
    if k.val + 1 < d then θ (u (k + 1)) - θ (u k) else θ (u 0) + 2 * Real.pi - θ (u k)
  have hval_add1 : ∀ k : Fin d,
      (k.val + 1 < d → (k + 1).val = k.val + 1) ∧ (¬ k.val + 1 < d → k + 1 = 0) := by
    intro k
    have h1val : (1 : Fin d).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt hd2
    have hadd : (k + 1).val = (k.val + 1) % d := by rw [Fin.val_add, h1val]
    constructor
    · intro hlt; rw [hadd, Nat.mod_eq_of_lt hlt]
    · intro hge
      have hkd : k.val + 1 = d := by omega
      apply Fin.ext
      rw [hadd, hkd, Nat.mod_self, Fin.val_zero]
  have hgap_rel : ∀ k : Fin d,
      (k.val + 1 < d → gap k = θ (u (k + 1)) - θ (u k)) ∧
      (¬ k.val + 1 < d → gap k = θ (u (k + 1)) - θ (u k) + 2 * Real.pi) := by
    intro k
    constructor
    · intro hlt; dsimp only [gap]; simp only [hlt, ↓reduceIte]
    · intro hge
      dsimp only [gap]
      simp only [hge, ↓reduceIte, (hval_add1 k).2 hge]
      ring
  have hgap_pos : ∀ k : Fin d, 0 < gap k := by
    intro k
    by_cases hlt : k.val + 1 < d
    · rw [(hgap_rel k).1 hlt, hu_theta, hu_theta]
      refine sub_pos.mpr (hf_strict ?_)
      show k.val < (k + 1).val
      rw [(hval_add1 k).1 hlt]
      omega
    · rw [(hgap_rel k).2 hlt, (hval_add1 k).2 hlt]
      have h0 := (hθ_range (u 0) (hu_con 0)).1
      have hk := (hθ_range (u k) (hu_con k)).2
      linarith
  have hgap_lt_pi : ∀ k : Fin d, gap k < Real.pi := by
    intro k
    by_contra hle
    rw [not_lt] at hle
    by_cases hlt : k.val + 1 < d
    · rw [(hgap_rel k).1 hlt] at hle
      let r := (θ (u k) + θ (u (k + 1))) / 2
      obtain ⟨j, hj_con, hj_cos⟩ := hθ_semi r
      rcases (hu_mem j).mp hj_con with ⟨m, rfl⟩
      have hle_or_ge : m.val ≤ k.val ∨ (k + 1).val ≤ m.val := by
        rw [(hval_add1 k).1 hlt]; omega
      have hk_range := hθ_range (u k) (hu_con k)
      have hk1_range := hθ_range (u (k + 1)) (hu_con (k + 1))
      have hm_range := hθ_range (u m) (hu_con m)
      have hnonpos : Real.cos (θ (u m) - r) ≤ 0 := by
        rcases hle_or_ge with hmk | hkm
        · have hm_le_k : θ (u m) ≤ θ (u k) := by
            rw [hu_theta, hu_theta]
            exact hf_strict.monotone (Fin.mk_le_mk.mpr hmk)
          have hr_lt : r < 3 * Real.pi / 2 := by dsimp only [r]; linarith [hk1_range.2]
          have hcos := cos_nonpos_of_pi_div_two_le_le (x := r - θ (u m))
            (by dsimp only [r]; linarith) (by linarith [hm_range.1])
          rwa [← Real.cos_neg, neg_sub] at hcos
        · have hk1_le_m : θ (u (k + 1)) ≤ θ (u m) := by
            rw [hu_theta, hu_theta]
            exact hf_strict.monotone (Fin.mk_le_mk.mpr hkm)
          have hr_ge : Real.pi / 2 ≤ r := by dsimp only [r]; linarith [hk_range.1]
          exact cos_nonpos_of_pi_div_two_le_le (by dsimp only [r]; linarith)
            (by linarith [hm_range.2])
      linarith
    · rw [(hgap_rel k).2 hlt, (hval_add1 k).2 hlt] at hle
      let r := (θ (u 0) + θ (u k)) / 2 + Real.pi
      obtain ⟨j, hj_con, hj_cos⟩ := hθ_semi r
      rcases (hu_mem j).mp hj_con with ⟨m, rfl⟩
      have hkd : k.val = d - 1 := by omega
      have h0m : (0 : Fin d) ≤ m := Fin.mk_le_mk.mpr (Nat.zero_le m.val)
      have hmk : m ≤ k := Fin.mk_le_mk.mpr (by omega)
      have hθ_0m : θ (u 0) ≤ θ (u m) := by
        rw [hu_theta, hu_theta]; exact hf_strict.monotone h0m
      have hθ_mk : θ (u m) ≤ θ (u k) := by
        rw [hu_theta, hu_theta]; exact hf_strict.monotone hmk
      have hnonpos : Real.cos (θ (u m) - r) ≤ 0 := by
        have hcos := cos_nonpos_of_pi_div_two_le_le (x := r - θ (u m))
          (by dsimp only [r]; linarith) (by dsimp only [r]; linarith)
        rwa [← Real.cos_neg, neg_sub] at hcos
      linarith
  have hcos_gap : ∀ k : Fin d, Real.cos (θ (u (k + 1)) - θ (u k)) = Real.cos (gap k) := by
    intro k
    by_cases hlt : k.val + 1 < d
    · rw [(hgap_rel k).1 hlt]
    · rw [(hgap_rel k).2 hlt, cos_add_two_pi]
  have hsin_gap : ∀ k : Fin d, Real.sin (θ (u (k + 1)) - θ (u k)) = Real.sin (gap k) := by
    intro k
    by_cases hlt : k.val + 1 < d
    · rw [(hgap_rel k).1 hlt]
    · rw [(hgap_rel k).2 hlt, sin_add_two_pi]
  have hangle_eq : ∀ k : Fin d, angleAt X t (u k) (u (k + 1)) = gap k := by
    intro k
    have hdot := (hθ_pair (u k) (u (k + 1)) (hu_con k) (hu_con (k + 1))).2.1
    rw [hcos_gap] at hdot
    have hfrac : (⟪X (u k), X (u (k + 1))⟫ - t ^ 2) / (1 - t ^ 2) = Real.cos (gap k) := by
      rw [hdot]
      field_simp [hs2.ne']
      ring
    dsimp only [angleAt]
    rw [hfrac]
    exact Real.arccos_cos (hgap_pos k).le (hgap_lt_pi k).le
  have hgap_sum : ∑ k : Fin d, gap k = 2 * Real.pi := by
    have hsplit : ∀ k : Fin d,
        gap k = (θ (u (k + 1)) - θ (u k)) + (if ¬ k.val + 1 < d then 2 * Real.pi else 0) := by
      intro k
      by_cases hlt : k.val + 1 < d
      · simp only [hlt, not_true_eq_false, ↓reduceIte, add_zero]; exact (hgap_rel k).1 hlt
      · simp only [hlt, not_false_eq_true, ↓reduceIte]; exact (hgap_rel k).2 hlt
    have hre : ∑ k : Fin d, gap k =
        (∑ k : Fin d, (θ (u (k + 1)) - θ (u k))) +
        ∑ k : Fin d, (if ¬ k.val + 1 < d then 2 * Real.pi else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => hsplit k)
    have htele : ∑ k : Fin d, (θ (u (k + 1)) - θ (u k)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hshift : ∑ k : Fin d, θ (u (k + 1)) = ∑ k : Fin d, θ (u k) :=
        Fintype.sum_equiv (Equiv.addRight (1 : Fin d)) (fun k => θ (u (k + 1)))
          (fun k => θ (u k)) (fun _ => rfl)
      linarith
    have hlast_eq : ∑ k : Fin d, (if ¬ k.val + 1 < d then (2 * Real.pi : ℝ) else 0) =
        2 * Real.pi := by
      let klast : Fin d := ⟨d - 1, by omega⟩
      rw [Finset.sum_eq_single klast]
      · simp only [klast, ite_eq_left_iff, not_not]; intro h; omega
      · intro k _ hk
        have hklt : k.val + 1 < d := by
          have hne : k.val ≠ d - 1 := fun h => hk (Fin.ext h)
          omega
        simp [hklt]
      · intro hmem; exact absurd (Finset.mem_univ klast) hmem
    linarith
  have hbounds : ∀ k : Fin d,
      alpha t ≤ angleAt X t (u k) (u (k + 1)) ∧
      angleAt X t (u k) (u (k + 1)) < Real.pi ∧
      (angleAt X t (u k) (u (k + 1)) = alpha t ↔ contact X t (u k) (u (k + 1))) := by
    intro k
    rw [hangle_eq k]
    have hkne : k ≠ k + 1 := by
      intro h
      have hv := congrArg Fin.val h
      by_cases hlt : k.val + 1 < d
      · rw [(hval_add1 k).1 hlt] at hv; omega
      · rw [(hval_add1 k).2 hlt, Fin.val_zero] at hv; omega
    have hune : u k ≠ u (k + 1) := hu_inj.ne hkne
    have hdot_le : ⟪X (u k), X (u (k + 1))⟫ ≤ t := maxLe_symm hSt.attained hune
    have hcos_le : Real.cos (gap k) ≤ Real.cos (alpha t) := by
      have hdot := (hθ_pair (u k) (u (k + 1)) (hu_con k) (hu_con (k + 1))).2.1
      rw [hcos_gap] at hdot
      rw [hF.cosine]
      have hratio : Real.cos (gap k) = (⟪X (u k), X (u (k + 1))⟫ - t ^ 2) / (1 - t ^ 2) := by
        rw [hdot]; field_simp [hs2.ne']; ring
      have htratio : t / (1 + t) = (t - t ^ 2) / (1 - t ^ 2) := by
        have h1pt : 1 + t ≠ 0 := by linarith
        field_simp [hs2.ne', h1pt]; ring
      rw [hratio, htratio]
      exact div_le_div_of_nonneg_right (by linarith) hs2.le
    have ha_mem : alpha t ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.pi_pos, hF.range.1], by linarith [Real.pi_pos, hF.range.2]⟩
    have hg_mem : gap k ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨(hgap_pos k).le, (hgap_lt_pi k).le⟩
    have halpha_le : alpha t ≤ gap k := by
      by_contra hlt
      rw [not_le] at hlt
      have hgt := Real.strictAntiOn_cos hg_mem ha_mem hlt
      linarith
    refine ⟨halpha_le, hgap_lt_pi k, ?_⟩
    constructor
    · intro heq
      have hcos_eq : Real.cos (gap k) = t / (1 + t) := by rw [heq, hF.cosine]
      have hdot := (hθ_pair (u k) (u (k + 1)) (hu_con k) (hu_con (k + 1))).2.1
      rw [hcos_gap, hcos_eq] at hdot
      have h1pt : 1 + t ≠ 0 := by linarith
      have hid : t ^ 2 + (1 - t ^ 2) * (t / (1 + t)) = t := by
        field_simp [h1pt]; ring
      rw [hid] at hdot
      exact ⟨hune, hdot⟩
    · intro hcon
      have hcos_eq : Real.cos (gap k) = Real.cos (alpha t) := by
        have hdot := (hθ_pair (u k) (u (k + 1)) (hu_con k) (hu_con (k + 1))).2.1
        rw [hcos_gap, hcon.2] at hdot
        rw [hF.cosine]
        have h1pt : 1 + t ≠ 0 := by linarith
        have hcalc : (1 - t ^ 2) * Real.cos (gap k) = (1 - t ^ 2) * (t / (1 + t)) := by
          have hid : t - t ^ 2 = (1 - t ^ 2) * (t / (1 + t)) := by field_simp [h1pt]; ring
          linarith
        exact mul_left_cancel₀ hs2.ne' hcalc
      exact (Real.strictAntiOn_cos.injOn) hg_mem ha_mem hcos_eq
  have hd34 : d = 3 ∨ d = 4 := by
    have hlow_sum : (d : ℝ) * alpha t ≤ ∑ k : Fin d, gap k := by
      calc
        (d : ℝ) * alpha t = ∑ _k : Fin d, alpha t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ k : Fin d, gap k :=
          Finset.sum_le_sum (fun k _ => by rw [← hangle_eq k]; exact (hbounds k).1)
    have h5lt : (d : ℝ) * (2 * Real.pi / 5) < 2 * Real.pi := by
      have hmul : (d : ℝ) * (2 * Real.pi / 5) < (d : ℝ) * alpha t :=
        mul_lt_mul_of_pos_left hF.range.1 (Nat.cast_pos.mpr hd_pos)
      linarith
    have hd_lt5 : d < 5 := by
      by_contra hge5
      rw [not_lt] at hge5
      have h5r : (5 : ℝ) ≤ d := by exact_mod_cast hge5
      have hpi2 : (5 : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi := by ring
      nlinarith [Real.pi_pos, hpi2]
    have hd_gt2 : 2 < d := by
      by_contra hle2
      rw [not_lt] at hle2
      have hsum_lt : ∑ k : Fin d, gap k < (d : ℝ) * Real.pi := by
        calc
          ∑ k : Fin d, gap k < ∑ _k : Fin d, Real.pi :=
            Finset.sum_lt_sum (fun k _ => (hgap_lt_pi k).le) ⟨⟨0, hd_pos⟩, Finset.mem_univ _, hgap_lt_pi _⟩
          _ = (d : ℝ) * Real.pi := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2r : (d : ℝ) ≤ 2 := by exact_mod_cast hle2
      nlinarith [Real.pi_pos]
    omega
  have hnext : ∀ i j, NextRay X t i v j ↔ ∃ k : Fin d, u k = i ∧ u (k + 1) = j := by
    have hshift_ord : ∀ a b : Fin d, a ≠ b →
        let φ := fun m : Fin d =>
          if θ (u a) ≤ θ (u m) then θ (u m) - θ (u a) else θ (u m) + 2 * Real.pi - θ (u a)
        φ a = 0 ∧ 0 < φ b ∧ φ b < 2 * Real.pi ∧
        φ (a + 1) = gap a ∧
        (b ≠ a + 1 → φ (a + 1) < φ b) ∧
        Real.sin (θ (u b) - θ (u a)) = Real.sin (φ b) := by
      intro a b hab φ
      have ha_r := hθ_range (u a) (hu_con a)
      have hb_r := hθ_range (u b) (hu_con b)
      have hfa : φ a = 0 := by dsimp only [φ]; simp only [le_rfl, ↓reduceIte, sub_self]
      have hfb_pos : 0 < φ b := by
        dsimp only [φ]
        by_cases hle : θ (u a) ≤ θ (u b)
        · simp only [hle, ↓reduceIte]
          have hne : θ (u a) ≠ θ (u b) := by
            intro heq; exact hab (hu_inj ((hθ_pair (u a) (u b) (hu_con a) (hu_con b)).1 heq))
          exact sub_pos.mpr (lt_of_le_of_ne hle hne)
        · simp only [hle, ↓reduceIte]; linarith [hb_r.1, ha_r.2]
      have hfb_lt : φ b < 2 * Real.pi := by
        dsimp only [φ]
        by_cases hle : θ (u a) ≤ θ (u b)
        · simp only [hle, ↓reduceIte]; linarith [hb_r.2, ha_r.1]
        · simp only [hle, ↓reduceIte]; linarith
      have hfsin : Real.sin (θ (u b) - θ (u a)) = Real.sin (φ b) := by
        dsimp only [φ]
        by_cases hle : θ (u a) ≤ θ (u b)
        · simp only [hle, ↓reduceIte]
        · simp only [hle, ↓reduceIte, ← sin_add_two_pi (θ (u b) - θ (u a))]
          congr 1; ring
      have hfa1 : φ (a + 1) = gap a := by
        dsimp only [φ]
        by_cases hlt : a.val + 1 < d
        · have hle : θ (u a) ≤ θ (u (a + 1)) := by
            rw [hu_theta, hu_theta]
            exact (hf_strict (show a < a + 1 from
              Fin.lt_def.mpr (by rw [(hval_add1 a).1 hlt]; omega))).le
          simp only [hle, ↓reduceIte, (hgap_rel a).1 hlt]
        · rw [(hval_add1 a).2 hlt]
          have h0a : θ (u 0) ≤ θ (u a) := by
            rw [hu_theta, hu_theta]
            exact hf_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le a.val))
          have hne0a : θ (u 0) ≠ θ (u a) := by
            intro heq
            have h0eq : (0 : Fin d) = a :=
              hu_inj ((hθ_pair (u 0) (u a) (hu_con 0) (hu_con a)).1 heq)
            have hval0 := congrArg Fin.val h0eq
            rw [Fin.val_zero] at hval0
            omega
          have hnot : ¬ θ (u a) ≤ θ (u 0) := not_le_of_gt (lt_of_le_of_ne h0a hne0a)
          simp only [hnot, ↓reduceIte, (hgap_rel a).2 hlt, (hval_add1 a).2 hlt]
          ring
      have hcmp : b ≠ a + 1 → φ (a + 1) < φ b := by
        intro hb1
        dsimp only [φ]
        by_cases hlt : a.val + 1 < d
        · by_cases hba_lt : a < b
          · have ha1_lt_b : a + 1 < b := by
              refine lt_of_le_of_ne ?_ hb1.symm
              change (a + 1).val ≤ b.val
              rw [(hval_add1 a).1 hlt]
              exact Nat.succ_le_of_lt hba_lt
            have hle1 : θ (u a) ≤ θ (u (a + 1)) := by
              rw [hu_theta, hu_theta]
              exact (hf_strict (show a < a + 1 from
                Fin.lt_def.mpr (by rw [(hval_add1 a).1 hlt]; omega))).le
            have hle2 : θ (u a) ≤ θ (u b) := by
              rw [hu_theta, hu_theta]; exact (hf_strict hba_lt).le
            simp only [hle1, hle2, ↓reduceIte]
            have hlt12 : θ (u (a + 1)) < θ (u b) := by
              rw [hu_theta, hu_theta]; exact hf_strict ha1_lt_b
            linarith
          · have hba_le : b < a := lt_of_le_of_ne (not_lt.mp hba_lt) hab.symm
            have hle1 : θ (u a) ≤ θ (u (a + 1)) := by
              rw [hu_theta, hu_theta]
              exact (hf_strict (show a < a + 1 from
                Fin.lt_def.mpr (by rw [(hval_add1 a).1 hlt]; omega))).le
            have hnot2 : ¬ θ (u a) ≤ θ (u b) := by
              rw [not_le, hu_theta, hu_theta]; exact hf_strict hba_le
            simp only [hle1, hnot2, ↓reduceIte]
            have hk_r := hθ_range (u (a + 1)) (hu_con (a + 1))
            linarith [hk_r.1, hk_r.2, hb_r.1, hb_r.2]
        · have hbm : 0 < b.val ∧ b.val < a.val := by
            have hbne0 : b ≠ 0 := by rwa [← (hval_add1 a).2 hlt]
            have hbne0' : b.val ≠ 0 := fun h => hbne0 (Fin.ext h)
            have halast : a.val = d - 1 := by omega
            have hble : b.val ≤ d - 1 := by omega
            have hbne_a : b.val ≠ a.val := fun h => hab (Fin.ext h).symm
            exact ⟨by omega, by omega⟩
          have hnot1 : ¬ θ (u a) ≤ θ (u (a + 1)) := by
            rw [not_le, hu_theta, hu_theta]
            exact hf_strict (Fin.lt_def.mpr (by rw [(hval_add1 a).2 hlt, Fin.val_zero]; omega))
          have hnot2 : ¬ θ (u a) ≤ θ (u b) := by
            rw [not_le, hu_theta, hu_theta]
            exact hf_strict (Fin.mk_lt_mk.mpr hbm.2)
          rw [(hval_add1 a).2 hlt] at hnot1
          simp only [hnot1, hnot2, ↓reduceIte, (hval_add1 a).2 hlt]
          have h0b_lt : θ (u 0) < θ (u b) := by
            rw [hu_theta, hu_theta]; exact hf_strict (Fin.mk_lt_mk.mpr hbm.1)
          linarith
      exact ⟨hfa, hfb_pos, hfb_lt, hfa1, hcmp, hfsin⟩
    intro i j
    constructor
    · rintro ⟨hi_con, hj_con, hdet_pos, hno_mid⟩
      rcases (hu_mem i).mp hi_con with ⟨a, rfl⟩
      rcases (hu_mem j).mp hj_con with ⟨b, rfl⟩
      by_contra hne
      have hab : a ≠ b := by
        intro h
        subst h
        have h0 : turnDet (X (u a)) (X v) (X (u a)) = 0 := by simp only [turnDet]; ring
        linarith
      have hs_ab := hshift_ord a b hab
      set φ := fun m : Fin d =>
        if θ (u a) ≤ θ (u m) then θ (u m) - θ (u a) else θ (u m) + 2 * Real.pi - θ (u a)
      have hsin_ab_pos : 0 < Real.sin (φ b) := by
        have htd := (hθ_pair (u a) (u b) (hu_con a) (hu_con b)).2.2
        rw [hs_ab.2.2.2.2.2] at htd
        nlinarith [hs2]
      have hfb_lt_pi : φ b < Real.pi := by
        by_contra hge
        rw [not_lt] at hge
        rcases eq_or_lt_of_le hge with hEq | hgt
        · rw [← hEq] at hsin_ab_pos; simp at hsin_ab_pos
        · have hneg := sin_neg_of_pi_lt_lt_two_pi hgt hs_ab.2.2.1
          linarith
      have hba1 : b ≠ a + 1 := fun h => hne ⟨a, rfl, congrArg u h.symm⟩
      have hmid_lt : φ (a + 1) < φ b := hs_ab.2.2.2.2.1 hba1
      have hdet1 : 0 < turnDet (X (u a)) (X v) (X (u (a + 1))) := by
        have htd := (hθ_pair (u a) (u (a + 1)) (hu_con a) (hu_con (a + 1))).2.2
        rw [hsin_gap a] at htd
        have hs_pos := Real.sin_pos_of_pos_of_lt_pi (hgap_pos a) (hgap_lt_pi a)
        rw [htd]; exact mul_pos hs2 hs_pos
      have hdet2 : 0 < turnDet (X (u (a + 1))) (X v) (X (u b)) := by
        have htd := (hθ_pair (u (a + 1)) (u b) (hu_con (a + 1)) (hu_con b)).2.2
        have hdiff_sin : Real.sin (θ (u b) - θ (u (a + 1))) = Real.sin (φ b - φ (a + 1)) := by
          dsimp only [φ]
          by_cases h1 : θ (u a) ≤ θ (u b) <;> by_cases h2 : θ (u a) ≤ θ (u (a + 1))
          · simp only [h1, h2, ↓reduceIte]; ring_nf
          · simp only [h1, h2, ↓reduceIte, ← sin_sub_two_pi (θ (u b) - θ (u (a + 1)))]; congr 1; ring
          · simp only [h1, h2, ↓reduceIte, ← sin_add_two_pi (θ (u b) - θ (u (a + 1)))]; congr 1; ring
          · simp only [h1, h2, ↓reduceIte]; ring_nf
        rw [hdiff_sin] at htd
        have hpos_diff : 0 < φ b - φ (a + 1) := sub_pos.mpr hmid_lt
        have hlt_pi_diff : φ b - φ (a + 1) < Real.pi := by
          have := hs_ab.2.2.2.1
          have := hgap_pos a
          linarith
        rw [htd]
        exact mul_pos hs2 (Real.sin_pos_of_pos_of_lt_pi hpos_diff hlt_pi_diff)
      exact hno_mid ⟨u (a + 1), hu_con (a + 1), hdet1, hdet2⟩
    · rintro ⟨a, rfl, rfl⟩
      refine ⟨hu_con a, hu_con (a + 1), ?_, ?_⟩
      · have htd := (hθ_pair (u a) (u (a + 1)) (hu_con a) (hu_con (a + 1))).2.2
        rw [hsin_gap a] at htd
        rw [htd]
        exact mul_pos hs2 (Real.sin_pos_of_pos_of_lt_pi (hgap_pos a) (hgap_lt_pi a))
      · rintro ⟨c, hc_con, hdet1, hdet2⟩
        rcases (hu_mem c).mp hc_con with ⟨m, rfl⟩
        have hma : m ≠ a := by
          intro h; rw [h] at hdet1
          have h0 : turnDet (X (u a)) (X v) (X (u a)) = 0 := by simp only [turnDet]; ring
          linarith
        have hma1 : m ≠ a + 1 := by
          intro h; rw [h] at hdet2
          have h0 : turnDet (X (u (a + 1))) (X v) (X (u (a + 1))) = 0 := by simp only [turnDet]; ring
          linarith
        have hs_am := hshift_ord a m hma.symm
        set φ := fun k : Fin d =>
          if θ (u a) ≤ θ (u k) then θ (u k) - θ (u a) else θ (u k) + 2 * Real.pi - θ (u a)
        have hsin1 : 0 < Real.sin (φ m) := by
          have htd := (hθ_pair (u a) (u m) (hu_con a) (hu_con m)).2.2
          rw [hs_am.2.2.2.2.2] at htd
          nlinarith [hs2]
        have hfm_lt_pi : φ m < Real.pi := by
          by_contra hge
          rw [not_lt] at hge
          rcases eq_or_lt_of_le hge with hEq | hgt
          · rw [← hEq] at hsin1; simp at hsin1
          · exact absurd (sin_neg_of_pi_lt_lt_two_pi hgt hs_am.2.2.1) (not_lt.mpr hsin1.le)
        have hfm_gt_gap : gap a < φ m := by rw [← hs_am.2.2.2.1]; exact hs_am.2.2.2.2.1 hma1
        have hsin2 : 0 < Real.sin (θ (u (a + 1)) - θ (u m)) := by
          have htd := (hθ_pair (u m) (u (a + 1)) (hu_con m) (hu_con (a + 1))).2.2
          nlinarith [hs2]
        have hdiff_sin2 : Real.sin (θ (u (a + 1)) - θ (u m)) = Real.sin (gap a - φ m) := by
          rw [← hs_am.2.2.2.1]
          dsimp only [φ]
          by_cases h1 : θ (u a) ≤ θ (u (a + 1)) <;> by_cases h2 : θ (u a) ≤ θ (u m)
          · simp only [h1, h2, ↓reduceIte]; ring_nf
          · simp only [h1, h2, ↓reduceIte, ← sin_sub_two_pi (θ (u (a + 1)) - θ (u m))]; congr 1; ring
          · simp only [h1, h2, ↓reduceIte, ← sin_add_two_pi (θ (u (a + 1)) - θ (u m))]; congr 1; ring
          · simp only [h1, h2, ↓reduceIte]; ring_nf
        rw [hdiff_sin2] at hsin2
        have hnonpos := sin_nonpos_of_neg_pi_le_le_zero (x := gap a - φ m)
          (by have := hgap_pos a; linarith) (by linarith)
        linarith
  refine ⟨d, ⟨hd_pos.ne'⟩, u, hd34, hu_inj, hu_mem, hnext, ?_, hbounds⟩
  calc
    ∑ k : Fin d, angleAt X t (u k) (u (k + 1)) = ∑ k : Fin d, gap k :=
      Finset.sum_congr rfl (fun k _ => hangle_eq k)
    _ = 2 * Real.pi := hgap_sum

end Sphere.Proofs
