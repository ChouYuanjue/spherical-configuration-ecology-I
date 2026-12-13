import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M331Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x.ofLp a * y.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma halfTurn_z_apply (y : E) :
    halfTurn (xyz 0 0 1) y = xyz (-(y.ofLp 0)) (-(y.ofLp 1)) (y.ofLp 2) := by
  have hin : inner ℝ y (xyz 0 0 1) = y.ofLp 2 := by
    rw [inner_eq_sum_fin3, Fin.sum_univ_three]
    simp [xyz]
  ext a
  have hdef : halfTurn (xyz 0 0 1) y = (2 * inner ℝ y (xyz 0 0 1)) • xyz 0 0 1 - y := rfl
  rw [hdef, hin]
  rcases a with ⟨_ | _ | _ | _, ha⟩
  · simp [xyz]
  · simp [xyz]
  · simp [xyz]; ring
  · omega

private lemma halfTurn_z_involutive (y : E) :
    halfTurn (xyz 0 0 1) (halfTurn (xyz 0 0 1) y) = y := by
  rw [halfTurn_z_apply, halfTurn_z_apply]
  ext a
  rcases a with ⟨_ | _ | _ | _, ha⟩
  · simp [xyz]
  · simp [xyz]
  · simp [xyz]
  · omega

private lemma sum_fin8_pairs (τ : Equiv.Perm (Fin 8)) (hinv : ∀ i : Fin 8, τ (τ i) = i)
    (hne : ∀ i : Fin 8, τ i ≠ i) :
    ∃ r : Fin 4 → Fin 8,
      Function.Injective r ∧
      (∀ k1 k2 : Fin 4, τ (r k1) ≠ r k2) ∧
      (∀ F : Fin 8 → ℝ, ∑ i : Fin 8, F i = ∑ k : Fin 4, (F (r k) + F (τ (r k)))) := by
  let I : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => i < τ i)
  have hcover_or (i : Fin 8) : i ∈ I ∨ τ i ∈ I := by
    rcases lt_or_gt_of_ne (hne i).symm with hlt | hlt
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ (τ i), ?_⟩)
      simpa [hinv i] using hlt
  have hdisj : Disjoint I (I.image τ) := by
    rw [Finset.disjoint_left]
    intro x hxI hxIm
    obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp hxIm
    have hx : τ y < τ (τ y) := (Finset.mem_filter.mp hxI).2
    have hy : y < τ y := (Finset.mem_filter.mp hyI).2
    rw [hinv y] at hx
    exact lt_asymm hy hx
  have hunion : I ∪ I.image τ = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    rcases hcover_or i with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨τ i, h2, hinv i⟩
  have him_card : (I.image τ).card = I.card := Finset.card_image_of_injective I τ.injective
  have hI_card : I.card = 4 := by
    have hsum : I.card + (I.image τ).card = 8 := by
      calc I.card + (I.image τ).card = (I ∪ I.image τ).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ = (Finset.univ : Finset (Fin 8)).card := by rw [hunion]
        _ = 8 := Fintype.card_fin 8
    omega
  have hcard_ty : Fintype.card I = 4 := by simpa using hI_card
  let e : I ≃ Fin 4 := Fintype.equivFinOfCardEq hcard_ty
  let r : Fin 4 → Fin 8 := fun k => (e.symm k).1
  have hr_inj : Function.Injective r := Subtype.coe_injective.comp e.symm.injective
  have hr_disj (k1 k2 : Fin 4) : τ (r k1) ≠ r k2 := by
    intro heq
    have h1 : r k1 ∈ I := (e.symm k1).2
    have h2 : r k2 ∈ I := (e.symm k2).2
    have him : τ (r k1) ∈ I.image τ := Finset.mem_image_of_mem τ h1
    rw [heq] at him
    exact (Finset.disjoint_left.mp hdisj) h2 him
  refine ⟨r, hr_inj, hr_disj, fun F => ?_⟩
  have hsplit : ∑ i : Fin 8, F i = ∑ i ∈ I, F i + ∑ i ∈ I.image τ, F i := by
    rw [← Finset.sum_union hdisj, hunion]
  have him_sum : ∑ i ∈ I.image τ, F i = ∑ i ∈ I, F (τ i) :=
    Finset.sum_image (fun x _ y _ hxy => τ.injective hxy)
  rw [hsplit, him_sum, ← Finset.sum_add_distrib]
  have hattach : ∑ i ∈ I, (F i + F (τ i)) = ∑ x : I, (F x.1 + F (τ x.1)) :=
    (Finset.sum_coe_sort I (fun i => F i + F (τ i))).symm
  rw [hattach]
  exact (Equiv.sum_comp e.symm (fun x : I => F x.1 + F (τ x.1))).symm

private lemma sum_fin4_pair_split (h : Fin 4 → ℝ)
    (h1 : h 0 + h 1 + h 2 + h 3 = 0)
    (h3 : h 0 ^ 3 + h 1 ^ 3 + h 2 ^ 3 + h 3 ^ 3 = 0) :
    ∃ j0 j1 j2 j3 : Fin 4,
      j0 ≠ j1 ∧ j0 ≠ j2 ∧ j0 ≠ j3 ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 ∧
      h j1 = -h j0 ∧ h j3 = -h j2 := by
  have hid : h 0 ^ 3 + h 1 ^ 3 + h 2 ^ 3 + (-(h 0 + h 1 + h 2)) ^ 3 =
      -(3 * (h 0 + h 1) * (h 0 + h 2) * (h 1 + h 2)) := by ring
  have h3_eq : h 3 = -(h 0 + h 1 + h 2) := by linarith
  rw [h3_eq] at h3
  have hprod0 : (h 0 + h 1) * ((h 0 + h 2) * (h 1 + h 2)) = 0 := by
    linarith [hid]
  rcases mul_eq_zero.mp hprod0 with hab | hrest
  · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      by linarith, by linarith⟩
  · rcases mul_eq_zero.mp hrest with hac | hbc
    · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by linarith, by linarith⟩
    · exact ⟨1, 2, 0, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by linarith, by linarith⟩

private lemma univ_fin4_eq_quad (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
      | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had
      | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
      | decide

private lemma block_coord_sq_and_prod (Y : Points 8) (a b : ℝ) (z : Fin 8 → ℂ)
    (hunit : UnitPoints Y) (ha_pos : 0 < a) (hb_pos : 0 < b) (hab_ne : a ≠ b)
    (hinjZ : Function.Injective z)
    (hzprop : ∀ i : Fin 8, ‖z i‖ = 1 ∧ (Y i).ofLp 2 ≠ 0 ∧
      (Y i).ofLp 0 = a * (z i).re * (Y i).ofLp 2 ∧
      (Y i).ofLp 1 = b * (z i).im * (Y i).ofLp 2)
    (τ : Equiv.Perm (Fin 8)) (hz_tau : ∀ i : Fin 8, z (τ i) = -z i)
    (p q : Fin 8) (hpq : p ≠ q) (hpτ : p ≠ τ q) (hτp_q : τ p ≠ q)
    (hτp_eq : (Y (τ p)).ofLp 2 = (Y p).ofLp 2)
    (hτq_eq : (Y (τ q)).ofLp 2 = (Y q).ofLp 2)
    (hτp_x : (Y (τ p)).ofLp 0 = -(Y p).ofLp 0)
    (hτp_y : (Y (τ p)).ofLp 1 = -(Y p).ofLp 1)
    (hτq_x : (Y (τ q)).ofLp 0 = -(Y q).ofLp 0)
    (hτq_y : (Y (τ q)).ofLp 1 = -(Y q).ofLp 1)
    (hpq_z : (Y q).ofLp 2 = -(Y p).ofLp 2) :
    (∀ i ∈ ({p, τ p, q, τ q} : Finset (Fin 8)), ∀ k : Fin 3,
      (Y i).ofLp k ^ 2 = (Y p).ofLp k ^ 2) ∧
    (∀ i ∈ ({p, τ p, q, τ q} : Finset (Fin 8)),
      (Y i).ofLp 0 * (Y i).ofLp 1 * (Y i).ofLp 2 =
        (Y p).ofLp 0 * (Y p).ofLp 1 * (Y p).ofLp 2) := by
  have hz_normSq (i : Fin 8) : (z i).re ^ 2 + (z i).im ^ 2 = 1 := by
    have h1 := (hzprop i).1
    have h2 : Complex.normSq (z i) = 1 := by
      rw [← Complex.sq_norm, h1, one_pow]
    simpa [Complex.normSq_apply, sq] using h2
  have hrel (i : Fin 8) :
      (Y i).ofLp 2 ^ 2 * (a ^ 2 - b ^ 2) * (z i).re ^ 2 =
        1 - (1 + b ^ 2) * (Y i).ofLp 2 ^ 2 := by
    have hni : (Y i).ofLp 0 ^ 2 + (Y i).ofLp 1 ^ 2 + (Y i).ofLp 2 ^ 2 = 1 := by
      have h1 := hunit i
      have h2 : ‖Y i‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3, Fin.sum_univ_three] at h2
      linarith [show (Y i).ofLp 0 ^ 2 = (Y i).ofLp 0 * (Y i).ofLp 0 from sq _,
        show (Y i).ofLp 1 ^ 2 = (Y i).ofLp 1 * (Y i).ofLp 1 from sq _,
        show (Y i).ofLp 2 ^ 2 = (Y i).ofLp 2 * (Y i).ofLp 2 from sq _]
    have hx := (hzprop i).2.2.1
    have hy := (hzprop i).2.2.2
    have hzim : (z i).im ^ 2 = 1 - (z i).re ^ 2 := by linarith [hz_normSq i]
    rw [hx, hy] at hni
    linear_combination hni - (b ^ 2 * (Y i).ofLp 2 ^ 2) * hzim
  have hcoeff_ne : (Y p).ofLp 2 ^ 2 * (a ^ 2 - b ^ 2) ≠ 0 := by
    have htp : (Y p).ofLp 2 ≠ 0 := (hzprop p).2.1
    have ha2b2 : a ^ 2 - b ^ 2 ≠ 0 := by
      have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
      rw [hfac]
      exact mul_ne_zero (sub_ne_zero.mpr hab_ne) (by linarith)
    exact mul_ne_zero (pow_ne_zero 2 htp) ha2b2
  have hz_sq_eq : (z q).re ^ 2 = (z p).re ^ 2 ∧ (z q).im ^ 2 = (z p).im ^ 2 := by
    have hrp := hrel p
    have hrq := hrel q
    have htq : (Y q).ofLp 2 ^ 2 = (Y p).ofLp 2 ^ 2 := by rw [hpq_z]; ring
    rw [htq] at hrq
    have hdiff : ((Y p).ofLp 2 ^ 2 * (a ^ 2 - b ^ 2)) * ((z q).re ^ 2 - (z p).re ^ 2) = 0 := by
      linarith
    have hre_sq : (z q).re ^ 2 = (z p).re ^ 2 := by
      have := (mul_eq_zero.mp hdiff).resolve_left hcoeff_ne
      linarith
    have him_sq : (z q).im ^ 2 = (z p).im ^ 2 := by
      linarith [hz_normSq p, hz_normSq q, hre_sq]
    exact ⟨hre_sq, him_sq⟩
  have hre_eq_or : (z q).re = (z p).re ∨ (z q).re = -(z p).re := sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq_eq.1
  have him_eq_or : (z q).im = (z p).im ∨ (z q).im = -(z p).im := sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq_eq.2
  have hprod_re_im : (z q).re * (z q).im = -((z p).re * (z p).im) := by
    rcases hre_eq_or with hre_pos | hre_neg <;> rcases him_eq_or with him_pos | him_neg
    · exfalso
      have hzq : z q = z p := Complex.ext hre_pos him_pos
      exact hpq (hinjZ hzq).symm
    · rw [hre_pos, him_neg]; ring
    · rw [hre_neg, him_pos]; ring
    · exfalso
      have hzq : z q = z (τ p) := Complex.ext (by simp [hz_tau p, hre_neg]) (by simp [hz_tau p, him_neg])
      exact hτp_q (hinjZ hzq).symm
  have hx_q_sq : (Y q).ofLp 0 ^ 2 = (Y p).ofLp 0 ^ 2 := by
    rw [(hzprop q).2.2.1, (hzprop p).2.2.1]
    have htq : (Y q).ofLp 2 ^ 2 = (Y p).ofLp 2 ^ 2 := by rw [hpq_z]; ring
    linear_combination (a ^ 2 * (Y q).ofLp 2 ^ 2) * hz_sq_eq.1 +
      (a ^ 2 * (z p).re ^ 2) * htq
  have hy_q_sq : (Y q).ofLp 1 ^ 2 = (Y p).ofLp 1 ^ 2 := by
    rw [(hzprop q).2.2.2, (hzprop p).2.2.2]
    have htq : (Y q).ofLp 2 ^ 2 = (Y p).ofLp 2 ^ 2 := by rw [hpq_z]; ring
    linear_combination (b ^ 2 * (Y q).ofLp 2 ^ 2) * hz_sq_eq.2 +
      (b ^ 2 * (z p).im ^ 2) * htq
  have hz_q_sq : (Y q).ofLp 2 ^ 2 = (Y p).ofLp 2 ^ 2 := by rw [hpq_z]; ring
  have hprod_q : (Y q).ofLp 0 * (Y q).ofLp 1 * (Y q).ofLp 2 =
      (Y p).ofLp 0 * (Y p).ofLp 1 * (Y p).ofLp 2 := by
    rw [(hzprop q).2.2.1, (hzprop q).2.2.2, (hzprop p).2.2.1, (hzprop p).2.2.2, hpq_z]
    calc a * (z q).re * -((Y p).ofLp 2) * (b * (z q).im * -((Y p).ofLp 2)) * -((Y p).ofLp 2) =
          -(a * b * ((z q).re * (z q).im) * (Y p).ofLp 2 ^ 3) := by ring
      _ = -(a * b * (-((z p).re * (z p).im)) * (Y p).ofLp 2 ^ 3) := by rw [hprod_re_im]
      _ = a * (z p).re * (Y p).ofLp 2 * (b * (z p).im * (Y p).ofLp 2) * (Y p).ofLp 2 := by ring
  constructor
  · intro i hi k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rfl
    · rcases k with ⟨k, hk⟩; interval_cases k
      · change (Y (τ p)).ofLp 0 ^ 2 = (Y p).ofLp 0 ^ 2; rw [hτp_x]; ring
      · change (Y (τ p)).ofLp 1 ^ 2 = (Y p).ofLp 1 ^ 2; rw [hτp_y]; ring
      · change (Y (τ p)).ofLp 2 ^ 2 = (Y p).ofLp 2 ^ 2; rw [hτp_eq]
    · rcases k with ⟨k, hk⟩; interval_cases k
      · exact hx_q_sq
      · exact hy_q_sq
      · exact hz_q_sq
    · rcases k with ⟨k, hk⟩; interval_cases k
      · change (Y (τ q)).ofLp 0 ^ 2 = (Y p).ofLp 0 ^ 2; rw [hτq_x, neg_sq]; exact hx_q_sq
      · change (Y (τ q)).ofLp 1 ^ 2 = (Y p).ofLp 1 ^ 2; rw [hτq_y, neg_sq]; exact hy_q_sq
      · change (Y (τ q)).ofLp 2 ^ 2 = (Y p).ofLp 2 ^ 2; rw [hτq_eq]; exact hz_q_sq
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rfl
    · rw [hτp_x, hτp_y, hτp_eq]; ring
    · exact hprod_q
    · rw [hτq_x, hτq_y, hτq_eq]; ring_nf; exact hprod_q

end M331Work
open M331Work

theorem verifiedM331 : M331 := by
  intro Y a b z hconfig hdes hconic hpres
  rcases hconfig with ⟨hinjY, hunitY⟩
  rcases hdes with ⟨⟨hcentY, hdes2Y⟩, h3Y⟩
  rcases hconic with ⟨ha_pos, hb_pos, hab_ne, _, hinjZ, hzprop⟩
  let g := halfTurn (xyz 0 0 1)
  have hmem (i : Fin 8) : ∃ j : Fin 8, Y j = g (Y i) := by
    have hg : g (Y i) ∈ Set.range Y := by
      rw [← hpres]
      exact ⟨Y i, ⟨i, rfl⟩, rfl⟩
    rcases hg with ⟨j, hj⟩
    exact ⟨j, hj⟩
  let τFun : Fin 8 → Fin 8 := fun i => Classical.choose (hmem i)
  have hτ_spec (i : Fin 8) : Y (τFun i) = g (Y i) := Classical.choose_spec (hmem i)
  have hτ_inv (i : Fin 8) : τFun (τFun i) = i := by
    apply hinjY
    rw [hτ_spec (τFun i), hτ_spec i]
    exact halfTurn_z_involutive (Y i)
  let τ : Equiv.Perm (Fin 8) :=
    { toFun := τFun
      invFun := τFun
      left_inv := hτ_inv
      right_inv := hτ_inv }
  have hτ_g (i : Fin 8) : Y (τ i) = g (Y i) := hτ_spec i
  have hτ_xyz (i : Fin 8) : Y (τ i) = xyz (-(Y i).ofLp 0) (-(Y i).ofLp 1) ((Y i).ofLp 2) := by
    rw [hτ_g i]
    exact halfTurn_z_apply (Y i)
  have hτ_x (i : Fin 8) : (Y (τ i)).ofLp 0 = -(Y i).ofLp 0 := by
    simpa [xyz] using congrArg (fun v : E => v.ofLp 0) (hτ_xyz i)
  have hτ_y (i : Fin 8) : (Y (τ i)).ofLp 1 = -(Y i).ofLp 1 := by
    simpa [xyz] using congrArg (fun v : E => v.ofLp 1) (hτ_xyz i)
  have hτ_z (i : Fin 8) : (Y (τ i)).ofLp 2 = (Y i).ofLp 2 := by
    simpa [xyz] using congrArg (fun v : E => v.ofLp 2) (hτ_xyz i)
  have hτ_ne (i : Fin 8) : τ i ≠ i := by
    intro heq
    have hi_xyz : Y i = xyz (-(Y i).ofLp 0) (-(Y i).ofLp 1) ((Y i).ofLp 2) :=
      (congrArg Y heq.symm).trans (hτ_xyz i)
    have h0 : -(Y i).ofLp 0 = (Y i).ofLp 0 := by
      simpa [xyz] using (congrArg (fun v : E => v.ofLp 0) hi_xyz).symm
    have h1 : -(Y i).ofLp 1 = (Y i).ofLp 1 := by
      simpa [xyz] using (congrArg (fun v : E => v.ofLp 1) hi_xyz).symm
    have hx0 : (Y i).ofLp 0 = 0 := by linarith
    have hy0 : (Y i).ofLp 1 = 0 := by linarith
    have hax : a * (z i).re * (Y i).ofLp 2 = 0 := by rw [← (hzprop i).2.2.1, hx0]
    have hby : b * (z i).im * (Y i).ofLp 2 = 0 := by rw [← (hzprop i).2.2.2, hy0]
    have hre0 : (z i).re = 0 := by
      have h1 := (mul_eq_zero.mp hax).resolve_right (hzprop i).2.1
      exact (mul_eq_zero.mp h1).resolve_left ha_pos.ne'
    have him0 : (z i).im = 0 := by
      have h1 := (mul_eq_zero.mp hby).resolve_right (hzprop i).2.1
      exact (mul_eq_zero.mp h1).resolve_left hb_pos.ne'
    have hzi0 : z i = 0 := Complex.ext hre0 him0
    have hnorm1 := (hzprop i).1
    rw [hzi0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  have hz_tau (i : Fin 8) : z (τ i) = -z i := by
    have ht_ne : (Y i).ofLp 2 ≠ 0 := (hzprop i).2.1
    have hre : (z (τ i)).re = -(z i).re := by
      have h := (hzprop (τ i)).2.2.1
      rw [hτ_x i, hτ_z i, (hzprop i).2.2.1] at h
      have heq : a * (Y i).ofLp 2 * ((z (τ i)).re + (z i).re) = 0 := by linarith
      have hne : a * (Y i).ofLp 2 ≠ 0 := mul_ne_zero ha_pos.ne' ht_ne
      linarith [(mul_eq_zero.mp heq).resolve_left hne]
    have him : (z (τ i)).im = -(z i).im := by
      have h := (hzprop (τ i)).2.2.2
      rw [hτ_y i, hτ_z i, (hzprop i).2.2.2] at h
      have heq : b * (Y i).ofLp 2 * ((z (τ i)).im + (z i).im) = 0 := by linarith
      have hne : b * (Y i).ofLp 2 ≠ 0 := mul_ne_zero hb_pos.ne' ht_ne
      linarith [(mul_eq_zero.mp heq).resolve_left hne]
    exact Complex.ext hre (by simpa using him)
  obtain ⟨r, hr_inj, hr_disj, hsum_pairs⟩ := sum_fin8_pairs τ hτ_inv hτ_ne
  let h : Fin 4 → ℝ := fun k => (Y (r k)).ofLp 2
  have hh1 : h 0 + h 1 + h 2 + h 3 = 0 := by
    have hs : ∑ i : Fin 8, (Y i).ofLp 2 = 0 := by
      have := congrArg (fun v : E => v.ofLp 2) hcentY
      simpa using this
    rw [hsum_pairs (fun i => (Y i).ofLp 2)] at hs
    have hs2 : ∑ k : Fin 4, 2 * h k = 0 := by
      rw [← hs]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hτ_z (r k)]
      simp only [h]
      ring
    rw [← Finset.mul_sum, Fin.sum_univ_four] at hs2
    linarith
  have hh3 : h 0 ^ 3 + h 1 ^ 3 + h 2 ^ 3 + h 3 ^ 3 = 0 := by
    have hs := h3Y 2 2 2
    rw [hsum_pairs (fun i => (Y i).ofLp 2 * (Y i).ofLp 2 * (Y i).ofLp 2)] at hs
    have hs2 : ∑ k : Fin 4, 2 * h k ^ 3 = 0 := by
      rw [← hs]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hτ_z (r k)]
      simp only [h]
      ring
    rw [← Finset.mul_sum, Fin.sum_univ_four] at hs2
    linarith
  obtain ⟨j0, j1, j2, j3, h01, h02, h03, h12, h13, h23, hj01_neg, hj23_neg⟩ :=
    sum_fin4_pair_split h hh1 hh3
  have hsum_quad (F : Fin 8 → ℝ) :
      ∑ i : Fin 8, F i =
        (F (r j0) + F (τ (r j0)) + F (r j1) + F (τ (r j1))) +
        (F (r j2) + F (τ (r j2)) + F (r j3) + F (τ (r j3))) := by
    rw [hsum_pairs F, univ_fin4_eq_quad j0 j1 j2 j3 h01 h02 h03 h12 h13 h23]
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    ring
  have hU := block_coord_sq_and_prod Y a b z hunitY ha_pos hb_pos hab_ne hinjZ hzprop τ hz_tau
    (r j0) (r j1) (hr_inj.ne h01) (hr_disj j1 j0).symm (hr_disj j0 j1)
    (hτ_z (r j0)) (hτ_z (r j1)) (hτ_x (r j0)) (hτ_y (r j0)) (hτ_x (r j1)) (hτ_y (r j1))
    hj01_neg
  have hV := block_coord_sq_and_prod Y a b z hunitY ha_pos hb_pos hab_ne hinjZ hzprop τ hz_tau
    (r j2) (r j3) (hr_inj.ne h23) (hr_disj j3 j2).symm (hr_disj j2 j3)
    (hτ_z (r j2)) (hτ_z (r j3)) (hτ_x (r j2)) (hτ_y (r j2)) (hτ_x (r j3)) (hτ_y (r j3))
    hj23_neg
  let U : Fin 3 → ℝ := fun k => (Y (r j0)).ofLp k ^ 2
  let V : Fin 3 → ℝ := fun k => (Y (r j2)).ofLp k ^ 2
  let Cu : ℝ := (Y (r j0)).ofLp 0 * (Y (r j0)).ofLp 1 * (Y (r j0)).ofLp 2
  let Cv : ℝ := (Y (r j2)).ofLp 0 * (Y (r j2)).ofLp 1 * (Y (r j2)).ofLp 2
  have hU_mem (i : Fin 8) (hi : i ∈ ({r j0, τ (r j0), r j1, τ (r j1)} : Finset (Fin 8))) :
      (∀ k : Fin 3, (Y i).ofLp k ^ 2 = U k) ∧
      (Y i).ofLp 0 * (Y i).ofLp 1 * (Y i).ofLp 2 = Cu :=
    ⟨fun k => hU.1 i hi k, hU.2 i hi⟩
  have hV_mem (i : Fin 8) (hi : i ∈ ({r j2, τ (r j2), r j3, τ (r j3)} : Finset (Fin 8))) :
      (∀ k : Fin 3, (Y i).ofLp k ^ 2 = V k) ∧
      (Y i).ofLp 0 * (Y i).ofLp 1 * (Y i).ofLp 2 = Cv :=
    ⟨fun k => hV.1 i hi k, hV.2 i hi⟩
  have hCuCv : 4 * Cu + 4 * Cv = 0 := by
    have h0 := h3Y 0 1 2
    rw [hsum_quad] at h0
    have hU0 := hU.2 (r j0) (by simp)
    have hU1 := hU.2 (τ (r j0)) (by simp)
    have hU2 := hU.2 (r j1) (by simp)
    have hU3 := hU.2 (τ (r j1)) (by simp)
    have hV0 := hV.2 (r j2) (by simp)
    have hV1 := hV.2 (τ (r j2)) (by simp)
    have hV2 := hV.2 (r j3) (by simp)
    have hV3 := hV.2 (τ (r j3)) (by simp)
    linarith
  have hUV_sum (k : Fin 3) : U k + V k = 2 / 3 := by
    have h0 := hdes2Y k k
    simp only [↓reduceIte] at h0
    rw [hsum_quad] at h0
    have hU0 := hU.1 (r j0) (by simp) k
    have hU1 := hU.1 (τ (r j0)) (by simp) k
    have hU2 := hU.1 (r j1) (by simp) k
    have hU3 := hU.1 (τ (r j1)) (by simp) k
    have hV0 := hV.1 (r j2) (by simp) k
    have hV1 := hV.1 (τ (r j2)) (by simp) k
    have hV2 := hV.1 (r j3) (by simp) k
    have hV3 := hV.1 (τ (r j3)) (by simp) k
    simp_rw [sq] at hU0 hU1 hU2 hU3 hV0 hV1 hV2 hV3
    have hU_sq (x : ℝ) (hx : x * x = U k) : x * x = U k := hx
    change (_ + _ + _ + _) + (_ + _ + _ + _) = 8 / 3 at h0
    linarith
  have hU_sum1 : U 0 + U 1 + U 2 = 1 := by
    have h1 := hunitY (r j0)
    have h2 : ‖Y (r j0)‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3, Fin.sum_univ_three] at h2
    simp only [U]
    linarith [show (Y (r j0)).ofLp 0 ^ 2 = (Y (r j0)).ofLp 0 * (Y (r j0)).ofLp 0 from sq _,
      show (Y (r j0)).ofLp 1 ^ 2 = (Y (r j0)).ofLp 1 * (Y (r j0)).ofLp 1 from sq _,
      show (Y (r j0)).ofLp 2 ^ 2 = (Y (r j0)).ofLp 2 * (Y (r j0)).ofLp 2 from sq _]
  have hprod_eq : U 0 * U 1 * U 2 = V 0 * V 1 * V 2 := by
    have hCu_sq : Cu ^ 2 = U 0 * U 1 * U 2 := by simp only [Cu, U]; ring
    have hCv_sq : Cv ^ 2 = V 0 * V 1 * V 2 := by simp only [Cv, V]; ring
    have hCu_neg : Cv = -Cu := by linarith
    rw [← hCu_sq, ← hCv_sq, hCu_neg]
    ring
  have hfac_diff : (U 0 - 1 / 3) * (U 1 - 1 / 3) * (U 2 - 1 / 3) = 0 := by
    have hv0 : V 0 = 2 / 3 - U 0 := by linarith [hUV_sum 0]
    have hv1 : V 1 = 2 / 3 - U 1 := by linarith [hUV_sum 1]
    have hv2 : V 2 = 2 / 3 - U 2 := by linarith [hUV_sum 2]
    rw [hv0, hv1, hv2] at hprod_eq
    linear_combination (1 / 2) * hprod_eq - (1 / 9) * hU_sum1
  have haxis : ∃ k0 : Fin 3, U k0 = 1 / 3 ∧ V k0 = 1 / 3 := by
    rcases mul_eq_zero.mp hfac_diff with h01_z | h2_z
    · rcases mul_eq_zero.mp h01_z with h0_z | h1_z
      · have hu : U 0 = 1 / 3 := by linarith
        exact ⟨0, hu, by linarith [hUV_sum 0]⟩
      · have hu : U 1 = 1 / 3 := by linarith
        exact ⟨1, hu, by linarith [hUV_sum 1]⟩
    · have hu : U 2 = 1 / 3 := by linarith
      exact ⟨2, hu, by linarith [hUV_sum 2]⟩
  obtain ⟨k0, hUk0, hVk0⟩ := haxis
  let e0 : E := WithLp.toLp 2 (fun k : Fin 3 => if k = k0 then (1 : ℝ) else 0)
  refine ⟨e0, ?_, ?_⟩
  · have h2 : ‖e0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
      rw [Finset.sum_eq_single k0]
      · simp [e0]
      · intro k _ hkk0; simp [e0, hkk0]
      · simp
    exact (sq_eq_one_iff.mp h2).resolve_right (by linarith [norm_nonneg e0])
  · intro i
    have hin : inner ℝ (Y i) e0 = (Y i).ofLp k0 := by
      rw [inner_eq_sum_fin3]
      rw [Finset.sum_eq_single k0]
      · simp [e0]
      · intro k _ hkk0; simp [e0, hkk0]
      · simp
    rw [hin]
    have hmem_all :
        i ∈ ({r j0, τ (r j0), r j1, τ (r j1)} : Finset (Fin 8)) ∨
        i ∈ ({r j2, τ (r j2), r j3, τ (r j3)} : Finset (Fin 8)) := by
      by_cases hiI : i ∈ Finset.image r Finset.univ
      · obtain ⟨k, _, hkr⟩ := Finset.mem_image.mp hiI
        have hk : k ∈ ({j0, j1, j2, j3} : Finset (Fin 4)) := by
          rw [← univ_fin4_eq_quad j0 j1 j2 j3 h01 h02 h03 h12 h13 h23]
          exact Finset.mem_univ k
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> simp [hkr.symm]
      · have hnot : ∀ k : Fin 4, i ≠ r k := fun k hik => hiI (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hik.symm⟩)
        have hex : ∃ k : Fin 4, i = τ (r k) := by
          by_contra hnone
          push Not at hnone
          have hfalse : ∑ m : Fin 8, (if m = i then (1 : ℝ) else 0) = 0 := by
            rw [hsum_pairs]
            refine Finset.sum_eq_zero fun k _ => ?_
            simp [Ne.symm (hnot k), Ne.symm (hnone k)]
          have htrue : ∑ m : Fin 8, (if m = i then (1 : ℝ) else 0) = 1 := by simp
          linarith
        obtain ⟨k, hkr⟩ := hex
        have hk : k ∈ ({j0, j1, j2, j3} : Finset (Fin 4)) := by
          rw [← univ_fin4_eq_quad j0 j1 j2 j3 h01 h02 h03 h12 h13 h23]
          exact Finset.mem_univ k
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> simp [hkr]
    rcases hmem_all with hi1 | hi2
    · rw [(hU_mem i hi1).1 k0, hUk0]
    · rw [(hV_mem i hi2).1 k0, hVk0]

end Sphere.Proofs
