import SphereWork.M805.Frame
import SphereWork.M805.MirrorAlg

/-!
# M805：四固定点镜面情形

`mirrorCount X 4` 给出单位法向 `u` 与四个固定点，其余四个下标由反射配成两对。
取高度平方较小的一对为 `a`（高度为正的代表），`b` 为另一对中高度为正的代表；
`e` 为 `X a` 的水平方向，`e'` 与 `u, e` 正交并使 `X b` 的 `e'` 分量非负。
在标架 `(u, e, e')` 下所有内积化为坐标，`mirror_core` 给出全部坐标值，
它们与代表 `ref8` 在标架 `(u, e', e)` 下逐点相同。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M805
open Sphere Sphere.Tasks

theorem eq_of_inner_one {x u : E} (hx : ⟪x, x⟫ = 1) (hu : ⟪u, u⟫ = 1) (h : ⟪x, u⟫ = 1) :
    x = u := by
  have h0 : ⟪x - u, x - u⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x u, hx, hu, h]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- 在给定标架下读出全部坐标并与代表比较。 -/
theorem mirror_frame (hM101 : M101) {X : Points 8} (hX : Configuration X)
    (hmax : MaxLe X jointQ) {u e e' : E} (huu : ⟪u, u⟫ = 1) (hee : ⟪e, e⟫ = 1)
    (he'e' : ⟪e', e'⟫ = 1) (hue : ⟪u, e⟫ = 0) (hue' : ⟪u, e'⟫ = 0) (hee' : ⟪e, e'⟫ = 0)
    {τ : Fin 8 → Fin 8} (hτ : ∀ i, X (τ i) = reflection u (X i))
    {f : Fin 4 → Fin 8} (hfi : Function.Injective f) (hf0 : ∀ k, ⟪X (f k), u⟫ = 0)
    {a b : Fin 8} (hta : 0 < ⟪X a, u⟫) (htb : 0 < ⟪X b, u⟫) (hba : b ≠ a)
    (htt : ⟪X a, u⟫ ^ 2 ≤ ⟪X b, u⟫ ^ 2) (hra : 0 < ⟪X a, e⟫) (hae' : ⟪X a, e'⟫ = 0)
    (hR : 0 ≤ ⟪X b, e'⟫) : shape X = shape ref8 := by
  have hunit : ∀ i, ⟪X i, X i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hX.2 i]; norm_num
  have hpar : ∀ v w : E, ⟪v, w⟫ = ⟪v, e⟫ * ⟪w, e⟫ + ⟪v, e'⟫ * ⟪w, e'⟫ + ⟪v, u⟫ * ⟪w, u⟫ :=
    parseval e e' u hee he'e' huu hee' (by rw [real_inner_comm]; exact hue)
      (by rw [real_inner_comm]; exact hue')
  have hτu : ∀ i, ⟪X (τ i), u⟫ = -⟪X i, u⟫ := fun i => by
    rw [hτ]; exact refl_inner_u u _ huu
  have hτe : ∀ i, ⟪X (τ i), e⟫ = ⟪X i, e⟫ := fun i => by
    rw [hτ]; exact refl_inner_perp u _ _ hue
  have hτe' : ∀ i, ⟪X (τ i), e'⟫ = ⟪X i, e'⟫ := fun i => by
    rw [hτ]; exact refl_inner_perp u _ _ hue'
  have hle : ∀ i j, i ≠ j → ⟪X i, X j⟫ ≤ jointQ := fun i j h => maxLe_of_ne hmax h
  have hn : ∀ i, ⟪X i, e⟫ ^ 2 + ⟪X i, e'⟫ ^ 2 + ⟪X i, u⟫ ^ 2 = 1 := fun i => by
    have := hpar (X i) (X i); rw [hunit] at this; linarith
  have haτ : a ≠ τ a := fun h => by
    have := hτu a; rw [← h] at this; linarith
  have hfa : ∀ k, f k ≠ a := fun k h => by
    have := hf0 k; rw [h] at this; linarith
  have hfb : ∀ k, f k ≠ b := fun k h => by
    have := hf0 k; rw [h] at this; linarith
  -- 内积约束的坐标形式
  have pa := hle a (τ a) haτ
  rw [hpar, hτe, hτe', hτu, hae'] at pa
  have cab := hle a b (Ne.symm hba)
  rw [hpar, hae'] at cab
  have na := hn a
  rw [hae'] at na
  have nb := hn b
  have va : ∀ k, ⟪X a, e⟫ * ⟪X (f k), e⟫ ≤ jointQ := fun k => by
    have := hle (f k) a (hfa k); rw [hpar, hae', hf0 k] at this; linarith
  have vb : ∀ k, ⟪X b, e⟫ * ⟪X (f k), e⟫ + ⟪X b, e'⟫ * ⟪X (f k), e'⟫ ≤ jointQ := fun k => by
    have := hle (f k) b (hfb k); rw [hpar, hf0 k] at this; linarith
  have hff : ∀ k l, k ≠ l →
      ⟪X (f k), e⟫ * ⟪X (f l), e⟫ + ⟪X (f k), e'⟫ * ⟪X (f l), e'⟫ ≤ jointQ :=
    fun k l hkl => by
      have := hle (f k) (f l) (hfi.ne hkl); rw [hpar, hf0 k, hf0 l] at this; linarith
  have hnk : ∀ k, ⟪X (f k), e⟫ ^ 2 + ⟪X (f k), e'⟫ ^ 2 = 1 := fun k => by
    have := hn (f k); rw [hf0 k] at this; linarith
  obtain ⟨h1, h2, h3, h4, h5, k1, k2, k3, k4, c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
    mirror_core (ta := ⟪X a, u⟫) (ra := ⟪X a, e⟫) (tb := ⟪X b, u⟫) (P := ⟪X b, e⟫)
      (R := ⟪X b, e'⟫) (x := fun k => ⟪X (f k), e⟫) (y := fun k => ⟪X (f k), e'⟫)
      hta hra htb hR (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hnk va vb hff
  -- 与代表逐点比较
  refine congr_of_coords' hM101 X ![a, f k2, τ a, f k4, f k1, τ b, f k3, b] u e' e huu he'e'
    hee hue' hue (by rw [real_inner_comm]; exact hee') ?_
  intro j
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show ⟪X a, u⟫ = pp ∧ ⟪X a, e'⟫ = 0 ∧ ⟪X a, e⟫ = qq
    exact ⟨h2, hae', h1⟩
  · show ⟪X (f k2), u⟫ = 0 ∧ ⟪X (f k2), e'⟫ = pp ∧ ⟪X (f k2), e⟫ = -qq
    exact ⟨hf0 k2, c4, c3⟩
  · show ⟪X (τ a), u⟫ = -pp ∧ ⟪X (τ a), e'⟫ = 0 ∧ ⟪X (τ a), e⟫ = qq
    rw [hτu, hτe', hτe, h2, hae', h1]
    exact ⟨rfl, rfl, rfl⟩
  · show ⟪X (f k4), u⟫ = 0 ∧ ⟪X (f k4), e'⟫ = -pp ∧ ⟪X (f k4), e⟫ = -qq
    exact ⟨hf0 k4, c8, c7⟩
  · show ⟪X (f k1), u⟫ = 0 ∧ ⟪X (f k1), e'⟫ = rr ∧ ⟪X (f k1), e⟫ = ww
    exact ⟨hf0 k1, c2, c1⟩
  · show ⟪X (τ b), u⟫ = -rr ∧ ⟪X (τ b), e'⟫ = 0 ∧ ⟪X (τ b), e⟫ = -ww
    rw [hτu, hτe', hτe, h5, h4, h3]
    exact ⟨rfl, rfl, rfl⟩
  · show ⟪X (f k3), u⟫ = 0 ∧ ⟪X (f k3), e'⟫ = -rr ∧ ⟪X (f k3), e⟫ = ww
    exact ⟨hf0 k3, c6, c5⟩
  · show ⟪X b, u⟫ = rr ∧ ⟪X b, e'⟫ = 0 ∧ ⟪X b, e⟫ = -ww
    exact ⟨h5, h4, h3⟩

/-- 两对交换点已选定（高度为正、`a` 的高度平方较小）时构造标架。 -/
theorem mirror_pairs (hM101 : M101) {X : Points 8} (hX : Configuration X)
    (hmax : MaxLe X jointQ) {u : E} (hu1 : ‖u‖ = 1)
    {τ : Fin 8 → Fin 8} (hτ : ∀ i, X (τ i) = reflection u (X i))
    {f : Fin 4 → Fin 8} (hfi : Function.Injective f) (hf0 : ∀ k, ⟪X (f k), u⟫ = 0)
    {a b : Fin 8} (hta : 0 < ⟪X a, u⟫) (htb : 0 < ⟪X b, u⟫) (hba : b ≠ a)
    (htt : ⟪X a, u⟫ ^ 2 ≤ ⟪X b, u⟫ ^ 2) : shape X = shape ref8 := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  have hunit : ∀ i, ⟪X i, X i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hX.2 i]; norm_num
  have hle1 : ∀ i, ⟪X i, u⟫ ≤ 1 := fun i => by
    have h := abs_real_inner_le_norm (X i) u
    rw [hX.2 i, hu1, one_mul] at h
    exact (abs_le.mp h).2
  -- `X a` 不在法线上
  have hta1 : ⟪X a, u⟫ ^ 2 < 1 := by
    by_contra hc
    push Not at hc
    have h1 : ⟪X a, u⟫ = 1 := by nlinarith [hle1 a]
    have h2 : ⟪X b, u⟫ = 1 := by nlinarith [hle1 b]
    exact hba (hX.1 ((eq_of_inner_one (hunit b) huu h2).trans
      (eq_of_inner_one (hunit a) huu h1).symm))
  obtain ⟨ta, hta_def⟩ : ∃ t, ⟪X a, u⟫ = t := ⟨_, rfl⟩
  rw [hta_def] at hta1
  obtain ⟨ra, hra_def⟩ : ∃ r, Real.sqrt (1 - ta ^ 2) = r := ⟨_, rfl⟩
  have hra0 : 0 < ra := by rw [← hra_def]; exact Real.sqrt_pos.mpr (by linarith)
  have hra' : ra ≠ 0 := hra0.ne'
  have hra2 : ra ^ 2 = 1 - ta ^ 2 := by rw [← hra_def]; exact Real.sq_sqrt (by linarith)
  have hww : ⟪X a - ta • u, X a - ta • u⟫ = ra ^ 2 := by
    rw [hra2]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (X a) u, hta_def, hunit a, huu]
    ring
  have hwu : ⟪X a - ta • u, u⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hta_def, huu]; ring
  have hwa : ⟪X a, X a - ta • u⟫ = ra ^ 2 := by
    rw [inner_sub_right, real_inner_smul_right, hta_def, hunit a, hra2]; ring
  -- 水平方向 `e`
  obtain ⟨e, he_def⟩ : ∃ e : E, ra⁻¹ • (X a - ta • u) = e := ⟨_, rfl⟩
  have hee : ⟪e, e⟫ = 1 := by
    rw [← he_def, real_inner_smul_left, real_inner_smul_right, hww]; field_simp
  have hue : ⟪u, e⟫ = 0 := by
    rw [← he_def, real_inner_smul_right, real_inner_comm (X a - ta • u) u, hwu, mul_zero]
  have hae : ⟪X a, e⟫ = ra := by
    rw [← he_def, real_inner_smul_right, hwa]; field_simp
  have hXa : X a = ta • u + ra • e := by
    rw [← he_def, smul_smul, mul_inv_cancel₀ hra', one_smul]; abel
  -- 第三个方向
  have he0 : ⟪cross u e, cross u e⟫ = 1 := cross_self u e huu hee hue
  have hue0 : ⟪u, cross u e⟫ = 0 := by rw [real_inner_comm]; exact cross_u u e
  have hee0 : ⟪e, cross u e⟫ = 0 := by rw [real_inner_comm]; exact cross_f u e
  have hae0 : ⟪X a, cross u e⟫ = 0 := by
    rw [hXa, inner_add_left, real_inner_smul_left, real_inner_smul_left, hue0, hee0]; ring
  have hra1 : 0 < ⟪X a, e⟫ := by rw [hae]; exact hra0
  rcases le_total 0 ⟪X b, cross u e⟫ with hR | hR
  · exact mirror_frame hM101 hX hmax huu hee he0 hue hue0 hee0 hτ hfi hf0 hta htb hba htt
      hra1 hae0 hR
  · refine mirror_frame hM101 hX hmax (e' := -cross u e) huu hee
      (by rw [inner_neg_neg]; exact he0) hue (by rw [inner_neg_right, hue0, neg_zero])
      (by rw [inner_neg_right, hee0, neg_zero]) hτ hfi hf0 hta htb hba htt hra1
      (by rw [inner_neg_right, hae0, neg_zero]) (by rw [inner_neg_right]; linarith)

/-- 四固定点镜面情形：最大内积不超过 `q` 的构型与代表全等。 -/
theorem mirror_case (hM101 : M101) {X : Points 8} (hX : Configuration X)
    (hM : mirrorCount X 4) (hmax : MaxLe X jointQ) : shape X = shape ref8 := by
  classical
  obtain ⟨u, ⟨hu1, hpres⟩, hcard⟩ := hM
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  obtain ⟨τ, hτ⟩ := index_of_preserves X _ hpres
  have hinv : Function.Involutive τ := invol_of hX.1 (refl_invol u huu) hτ
  have hτu : ∀ i, ⟪X (τ i), u⟫ = -⟪X i, u⟫ := fun i => by
    rw [hτ]; exact refl_inner_u u _ huu
  -- 四个固定下标
  have hfixed : fixed X u = X '' ↑(Finset.univ.filter (fun i => ⟪X i, u⟫ = 0)) := by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, by simpa using (refl_fix_iff u _ huu).mp h, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, (refl_fix_iff u _ huu).mpr (by simpa using hi)⟩
  have hFI : (Finset.univ.filter (fun i => ⟪X i, u⟫ = 0)).card = 4 := by
    rw [hfixed, Set.ncard_image_of_injective _ hX.1, Set.ncard_coe_finset] at hcard
    exact hcard
  have hf0 : ∀ k, ⟪X ((Finset.univ.filter (fun i => ⟪X i, u⟫ = 0)).orderEmbOfFin hFI k), u⟫
      = 0 := fun k => by
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hFI k)).2
  have hfi := (Finset.orderEmbOfFin (Finset.univ.filter (fun i => ⟪X i, u⟫ = 0)) hFI).injective
  -- 两个非固定下标
  obtain ⟨a0, -, ha0⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Finset.univ.filter (fun i => ⟪X i, u⟫ = 0)) (t := Finset.univ)
    (by rw [hFI, Finset.card_univ, Fintype.card_fin]; norm_num)
  have ha0u : ⟪X a0, u⟫ ≠ 0 := by simpa using ha0
  obtain ⟨b0, -, hb0⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Finset.univ.filter (fun i => ⟪X i, u⟫ = 0) ∪ {a0, τ a0}) (t := Finset.univ) (by
      calc _ ≤ (Finset.univ.filter (fun i => ⟪X i, u⟫ = 0)).card +
            ({a0, τ a0} : Finset (Fin 8)).card := Finset.card_union_le _ _
        _ ≤ 4 + 2 := by rw [hFI]; exact Nat.add_le_add_left Finset.card_le_two 4
        _ < _ := by rw [Finset.card_univ, Fintype.card_fin]; norm_num)
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, not_or] at hb0
  obtain ⟨hb0u, hb0a, hb0τ⟩ := hb0
  -- 取高度为正的代表
  have pos_rep : ∀ i, ⟪X i, u⟫ ≠ 0 → ∃ j, (j = i ∨ j = τ i) ∧ 0 < ⟪X j, u⟫ := by
    intro i hi
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨τ i, Or.inr rfl, by rw [hτu]; linarith⟩
    · exact ⟨i, Or.inl rfl, h⟩
  obtain ⟨a1, ha1, hta1⟩ := pos_rep a0 ha0u
  obtain ⟨b1, hb1, htb1⟩ := pos_rep b0 hb0u
  have hne : b1 ≠ a1 ∧ b1 ≠ τ a1 := by
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
    · exact ⟨hb0a, hb0τ⟩
    · exact ⟨fun h => hb0τ (by rw [← h, hinv]), fun h => hb0a (hinv.injective h)⟩
    · exact ⟨hb0τ, fun h => hb0a (by rw [h, hinv])⟩
    · exact ⟨fun h => hb0a (hinv.injective h), fun h => hb0τ (hinv.injective h)⟩
  rcases le_total (⟪X a1, u⟫ ^ 2) (⟪X b1, u⟫ ^ 2) with h | h
  · exact mirror_pairs hM101 hX hmax hu1 hτ hfi hf0 hta1 htb1 hne.1 h
  · exact mirror_pairs hM101 hX hmax hu1 hτ hfi hf0 htb1 hta1 (Ne.symm hne.1) h

end Sphere.Work.M805
