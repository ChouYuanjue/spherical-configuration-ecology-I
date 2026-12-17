import SphereWork.M804.Half

/-!
# M804：恰固定一点的镜面

镜面法向为 `u`，唯一固定点 `f` 在镜面内，取 `q = u × f`，得正交标架 `(f, q, u)`。
其余六点组成三对镜像点，各对的代表取法向坐标 `t > 0`，镜面内坐标记为 `(α, β)`。
同对内积给出 `t ≥ h`，与固定点的内积给出 `α ≤ m`，两对同侧内积给出
`α₁α₂ + β₁β₂ ≤ m - t₁t₂ ≤ -mR`，其中 `h² = m + mR`。三对中必有两对的 `β` 同号：
若它们的 `α` 也同号，左边非负，矛盾；否则 `α₁α₂ ≥ mα₂ ≥ -mR`，各处取等，
于是一对在 `(-R, 0)`、另一对 `α = m`，`t` 都等于 `h`。第三对与前者比较得 `α = m`、
`t = h`，与后者比较得 `β` 反号。这正是代表在标架 `(q, u, f)` 下的坐标。
论文用镜面内的角距相加证明同一结论，这里改写为上述代数比较。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M804
open Sphere Sphere.Tasks

/-! ## 镜面内的代数 -/

theorem m_sub_hh : tau7 - hh ^ 2 = -(tau7 * (1 - tau7)) := by
  linarith [hh_sq_eq]

theorem one_sub_hh : 1 - hh ^ 2 = (1 - tau7) ^ 2 := by linarith [one_sub_R_sq]

/-- 同侧的两对：一对在 `(-R, 0)`，另一对 `α = m`，且 `t` 都等于 `h`。 -/
theorem two_same_side {α1 β1 t1 α2 β2 t2 : ℝ} (hb1 : 0 ≤ β1) (hb2 : 0 ≤ β2)
    (ht1 : hh ≤ t1) (ht2 : hh ≤ t2) (hn1 : α1 ^ 2 + β1 ^ 2 + t1 ^ 2 = 1)
    (hn2 : α2 ^ 2 + β2 ^ 2 + t2 ^ 2 = 1) (ha1 : α1 ≤ tau7) (ha2 : α2 ≤ tau7)
    (h12 : α1 * α2 + β1 * β2 + t1 * t2 ≤ tau7) :
    t1 = hh ∧ t2 = hh ∧ ((α1 = -(1 - tau7) ∧ β1 = 0 ∧ α2 = tau7) ∨
      (α2 = -(1 - tau7) ∧ β2 = 0 ∧ α1 = tau7)) := by
  have hb7 := tau7_bounds
  have hh0 := hh_pos
  have e1 := m_sub_hh
  have e2 := one_sub_hh
  have hR : 0 < 1 - tau7 := by linarith only [hb7.2]
  have hm : 0 < tau7 := by linarith only [hb7.1]
  have htt : hh ^ 2 ≤ t1 * t2 := by nlinarith only [ht1, ht2, hh0]
  have hup : α1 * α2 + β1 * β2 ≤ -(tau7 * (1 - tau7)) := by linarith only [h12, htt, e1]
  have hρ1 : α1 ^ 2 + β1 ^ 2 ≤ (1 - tau7) ^ 2 := by nlinarith only [hn1, ht1, hh0, e2]
  have hρ2 : α2 ^ 2 + β2 ^ 2 ≤ (1 - tau7) ^ 2 := by nlinarith only [hn2, ht2, hh0, e2]
  have hbb : 0 ≤ β1 * β2 := mul_nonneg hb1 hb2
  -- 一个固定的情形：`α₁ ≥ 0 > α₂`
  have key (a1 b1 s1 a2 b2 s2 : ℝ) (hb2' : 0 ≤ b2) (hs1 : hh ≤ s1) (hs2 : hh ≤ s2)
      (hn2' : a2 ^ 2 + b2 ^ 2 + s2 ^ 2 = 1) (ha1' : a1 ≤ tau7) (h0 : 0 ≤ a1) (hneg : a2 < 0)
      (hbb' : 0 ≤ b1 * b2) (hss : hh ^ 2 ≤ s1 * s2)
      (h' : a1 * a2 + b1 * b2 + s1 * s2 ≤ tau7) (hρ : a2 ^ 2 + b2 ^ 2 ≤ (1 - tau7) ^ 2) :
      s1 = hh ∧ s2 = hh ∧ a2 = -(1 - tau7) ∧ b2 = 0 ∧ a1 = tau7 := by
    have l1 : tau7 * a2 ≤ a1 * a2 := by nlinarith only [ha1', hneg]
    have l2 : -(1 - tau7) ≤ a2 := by nlinarith only [hρ, hR, sq_nonneg b2]
    have l3 : -(tau7 * (1 - tau7)) ≤ tau7 * a2 := by nlinarith only [l2, hm]
    have eq1 : s1 * s2 = hh ^ 2 := by linarith only [h', l1, l3, hbb', e1, hss]
    have eq2 : tau7 * a2 = a1 * a2 := by linarith only [h', l1, l3, hbb', e1, hss]
    have eq3 : a2 = -(1 - tau7) := by nlinarith only [h', l1, l3, hbb', e1, hss, hm]
    have eq4 : a1 = tau7 := by
      have : (a1 - tau7) * a2 = 0 := by linarith only [eq2]
      rcases mul_eq_zero.mp this with h | h
      · linarith only [h]
      · exact absurd h hneg.ne
    have eq5 : s1 = hh := by nlinarith only [eq1, hs1, hs2, hh0]
    have eq6 : s2 = hh := by nlinarith only [eq1, hs1, hs2, hh0]
    have eq7 : b2 = 0 := by
      rw [eq3, eq6] at hn2'
      nlinarith only [hn2', e2]
    exact ⟨eq5, eq6, eq3, eq7, eq4⟩
  rcases le_or_gt 0 α1 with h1 | h1 <;> rcases le_or_gt 0 α2 with h2 | h2
  · exfalso
    nlinarith only [mul_nonneg h1 h2, hbb, hup, hm, hR]
  · obtain ⟨s1, s2, a2, b2, a1⟩ := key α1 β1 t1 α2 β2 t2 hb2 ht1 ht2 hn2 ha1 h1 h2 hbb htt h12 hρ2
    exact ⟨s1, s2, Or.inr ⟨a2, b2, a1⟩⟩
  · obtain ⟨s2, s1, a1, b1, a2⟩ := key α2 β2 t2 α1 β1 t1 hb1 ht2 ht1 hn1 ha2 h2 h1
      (by linarith only [hbb, mul_comm β1 β2]) (by linarith only [htt, mul_comm t1 t2])
      (by linarith only [h12, mul_comm α1 α2, mul_comm β1 β2, mul_comm t1 t2]) hρ1
    exact ⟨s1, s2, Or.inl ⟨a1, b1, a2⟩⟩
  · exfalso
    nlinarith only [mul_pos_of_neg_of_neg h1 h2, hbb, hup, hm, hR]

/-- 与 `(-R, 0)` 处的一对比较，第三对的 `α = m`、`t = h`。 -/
theorem third_pair {α β t : ℝ} (ht : hh ≤ t) (hn : α ^ 2 + β ^ 2 + t ^ 2 = 1)
    (ha : α ≤ tau7) (h : -(1 - tau7) * α + 0 * β + hh * t ≤ tau7) :
    α = tau7 ∧ t = hh ∧ β ^ 2 = ss ^ 2 := by
  have hb7 := tau7_bounds
  have hh0 := hh_pos
  have e1 := m_sub_hh
  have hR : 0 < 1 - tau7 := by linarith only [hb7.2]
  have hht : hh ^ 2 ≤ hh * t := by nlinarith only [ht, hh0]
  have hα : α = tau7 := by nlinarith only [h, hht, e1, ha, hR]
  have ht' : t = hh := by
    rw [hα] at h
    nlinarith only [h, ht, hh0, e1]
  refine ⟨hα, ht', ?_⟩
  rw [hα, ht'] at hn
  linarith only [hn, ss_sq_eq1]

/-- 两对 `α = m`、`t = h` 的点比较，`β` 反号。 -/
theorem opposite {β1 β2 : ℝ} (h1 : β1 ^ 2 = ss ^ 2) (h2 : β2 ^ 2 = ss ^ 2)
    (h : tau7 * tau7 + β1 * β2 + hh * hh ≤ tau7) :
    (β1 = ss ∧ β2 = -ss) ∨ (β1 = -ss ∧ β2 = ss) := by
  have hb7 := tau7_bounds
  have hs := ss_pos
  have e : tau7 - tau7 ^ 2 - hh ^ 2 = -tau7 := by
    rw [hh_sq]; linear_combination (-1 / 2 : ℝ) * tau7_quad
  have hneg : β1 * β2 < 0 := by nlinarith only [h, e, hb7.1]
  have s1 : (β1 - ss) * (β1 + ss) = 0 := by linear_combination h1
  have s2 : (β2 - ss) * (β2 + ss) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp s1 with a | a <;> rcases mul_eq_zero.mp s2 with b | b
  · exfalso
    have : β1 = ss := by linarith only [a]
    have : β2 = ss := by linarith only [b]
    nlinarith only [hneg, hs, ‹β1 = ss›, ‹β2 = ss›]
  · left; constructor <;> linarith only [a, b]
  · right; constructor <;> linarith only [a, b]
  · exfalso
    have : β1 = -ss := by linarith only [a]
    have : β2 = -ss := by linarith only [b]
    nlinarith only [hneg, hs, ‹β1 = -ss›, ‹β2 = -ss›]

/-! ## 反射 -/

theorem refl_inner_u (u x : E) (hu : ⟪u, u⟫ = 1) : ⟪reflection u x, u⟫ = -⟪x, u⟫ := by
  rw [reflection, inner_sub_left, real_inner_smul_left, hu]; ring

theorem refl_inner_perp (u x y : E) (hy : ⟪u, y⟫ = 0) : ⟪reflection u x, y⟫ = ⟪x, y⟫ := by
  rw [reflection, inner_sub_left, real_inner_smul_left, hy]; ring

theorem refl_invol (u : E) (hu : ⟪u, u⟫ = 1) (x : E) : reflection u (reflection u x) = x := by
  have h := refl_inner_u u x hu
  conv_lhs => rw [reflection, h]
  rw [reflection]
  simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem refl_fix_iff (u x : E) (hu : ⟪u, u⟫ = 1) : reflection u x = x ↔ ⟪x, u⟫ = 0 := by
  constructor
  · intro h
    have := refl_inner_u u x hu
    rw [h] at this
    linarith
  · intro h
    rw [reflection, h, mul_zero, zero_smul, sub_zero]

/-! ## 恰固定一点的镜面 -/

/-- 三对点的坐标已定时的全等；代表在标架 `(q, u, f)` 下的坐标。 -/
theorem mirror_coords (hM101 : M101) {X : Points 7} {f q u : E} (hff : ⟪f, f⟫ = 1)
    (hqq : ⟪q, q⟫ = 1) (huu : ⟪u, u⟫ = 1) (hfq : ⟪f, q⟫ = 0) (hfu : ⟪f, u⟫ = 0)
    (hqu : ⟪q, u⟫ = 0) {τ : Fin 7 → Fin 7} (hτ : Function.Involutive τ) {i0 : Fin 7}
    (hfix : ∀ i, τ i = i ↔ i = i0) (hXf : X i0 = f)
    (cf : ∀ k, ⟪X (τ k), f⟫ = ⟪X k, f⟫) (cq : ∀ k, ⟪X (τ k), q⟫ = ⟪X k, q⟫)
    (cu : ∀ k, ⟪X (τ k), u⟫ = -⟪X k, u⟫) {P B T : Fin 7} (hP : P ≠ i0) (hB : B ≠ i0)
    (hT : T ≠ i0) (hPB : Sep τ P B) (hPT : Sep τ P T) (hBT : Sep τ B T)
    (pf : ⟪X P, f⟫ = -(1 - tau7)) (pq : ⟪X P, q⟫ = 0) (pu : ⟪X P, u⟫ = hh)
    (bf : ⟪X B, f⟫ = tau7) (bq : ⟪X B, q⟫ = ss) (bu : ⟪X B, u⟫ = hh)
    (tf : ⟪X T, f⟫ = tau7) (tq : ⟪X T, q⟫ = -ss) (tu : ⟪X T, u⟫ = hh) :
    shape X = shape ref := by
  have hG' := G_inj τ hτ i0 hfix hP hB hT hPB hPT hBT
  have hperm : Function.Injective (![0, 1, 2, 3, 6, 4, 5] : Fin 7 → Fin 7) := by decide
  have hG := hG'.comp hperm
  have hqf : ⟪q, f⟫ = 0 := by rw [real_inner_comm]; exact hfq
  have huf : ⟪u, f⟫ = 0 := by rw [real_inner_comm]; exact hfu
  refine congr_of_coords hM101 X _ hG q u f hqq huu hff hqu hqf huf ?_
  intro j
  fin_cases j
  · refine ⟨?_, ?_, ?_⟩ <;> change ⟪X i0, _⟫ = _ <;> rw [hXf]
    · rw [real_inner_comm, hqf]; rfl
    · rw [hfu]; rfl
    · rw [hff]; rfl
  · refine ⟨?_, ?_, ?_⟩ <;> change ⟪X P, _⟫ = _ <;> simp [pq, pu, pf, ref1, xyz]
  · refine ⟨?_, ?_, ?_⟩ <;> change ⟪X (τ P), _⟫ = _ <;>
      simp [cq, cu, cf, pq, pu, pf, ref2, xyz]
  · refine ⟨?_, ?_, ?_⟩ <;> change ⟪X B, _⟫ = _ <;> simp [bq, bu, bf, ref3, xyz]
  · refine ⟨?_, ?_, ?_⟩ <;> change ⟪X (τ T), _⟫ = _ <;>
      simp [cq, cu, cf, tq, tu, tf, ref4, xyz]
  · refine ⟨?_, ?_, ?_⟩ <;> change ⟪X (τ B), _⟫ = _ <;>
      simp [cq, cu, cf, bq, bu, bf, ref5, xyz]
  · refine ⟨?_, ?_, ?_⟩ <;> change ⟪X T, _⟫ = _ <;> simp [tq, tu, tf, ref6, xyz]

/-- 同侧的两对为 `k₁, k₂` 时的结论。 -/
theorem mirror_final (hM101 : M101) {X : Points 7} (hX : Configuration X)
    (hmax : MaxLe X tau7) {f q u : E} (hff : ⟪f, f⟫ = 1) (hqq : ⟪q, q⟫ = 1) (huu : ⟪u, u⟫ = 1)
    (hfq : ⟪f, q⟫ = 0) (hfu : ⟪f, u⟫ = 0) (hqu : ⟪q, u⟫ = 0) {τ : Fin 7 → Fin 7}
    (hτ : Function.Involutive τ) (hτX : ∀ i, X (τ i) = reflection u (X i)) {i0 : Fin 7}
    (hfix : ∀ i, τ i = i ↔ i = i0) (hXf : X i0 = f) {k1 k2 k3 : Fin 7} (h1 : k1 ≠ i0)
    (h2 : k2 ≠ i0) (h3 : k3 ≠ i0) (s12 : Sep τ k1 k2) (s13 : Sep τ k1 k3) (s23 : Sep τ k2 k3)
    (t1 : 0 < ⟪X k1, u⟫) (t2 : 0 < ⟪X k2, u⟫) (t3 : 0 < ⟪X k3, u⟫)
    (b1 : 0 ≤ ⟪X k1, q⟫) (b2 : 0 ≤ ⟪X k2, q⟫) : shape X = shape ref := by
  have hunit : ∀ i, ⟪X i, X i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hX.2 i]; norm_num
  have P (x y : E) : ⟪x, y⟫ = ⟪x, f⟫ * ⟪y, f⟫ + ⟪x, q⟫ * ⟪y, q⟫ + ⟪x, u⟫ * ⟪y, u⟫ :=
    parseval f q u hff hqq huu hfq hfu hqu x y
  have huf : ⟪u, f⟫ = 0 := by rw [real_inner_comm]; exact hfu
  have huq : ⟪u, q⟫ = 0 := by rw [real_inner_comm]; exact hqu
  have cf (k : Fin 7) : ⟪X (τ k), f⟫ = ⟪X k, f⟫ := by rw [hτX, refl_inner_perp u _ _ huf]
  have cq (k : Fin 7) : ⟪X (τ k), q⟫ = ⟪X k, q⟫ := by rw [hτX, refl_inner_perp u _ _ huq]
  have cu (k : Fin 7) : ⟪X (τ k), u⟫ = -⟪X k, u⟫ := by rw [hτX, refl_inner_u u _ huu]
  have nrm (k : Fin 7) : ⟪X k, f⟫ ^ 2 + ⟪X k, q⟫ ^ 2 + ⟪X k, u⟫ ^ 2 = 1 := by
    have := P (X k) (X k); rw [hunit] at this; linarith
  have tge (k : Fin 7) (hk : k ≠ i0) (ht : 0 < ⟪X k, u⟫) : hh ≤ ⟪X k, u⟫ := by
    have hne : k ≠ τ k := fun e => hk ((hfix k).mp e.symm)
    have h := maxLe_of_ne hmax hne
    rw [P, cf, cq, cu] at h
    have hn := nrm k
    have hs := hh_sq
    have hh0 := hh_pos
    nlinarith only [h, hn, hs, hh0, ht]
  have ale (k : Fin 7) (hk : k ≠ i0) : ⟪X k, f⟫ ≤ tau7 := by
    have := maxLe_of_ne hmax (Ne.symm hk)
    rwa [hXf, real_inner_comm] at this
  have crs (k l : Fin 7) (hkl : Sep τ k l) :
      ⟪X k, f⟫ * ⟪X l, f⟫ + ⟪X k, q⟫ * ⟪X l, q⟫ + ⟪X k, u⟫ * ⟪X l, u⟫ ≤ tau7 := by
    have := maxLe_of_ne hmax hkl.1
    rwa [P] at this
  obtain ⟨e1, e2, hcase⟩ := two_same_side b1 b2 (tge k1 h1 t1) (tge k2 h2 t2) (nrm k1) (nrm k2)
    (ale k1 h1) (ale k2 h2) (crs k1 k2 s12)
  have rest (Pi K L : Fin 7) (hPi : Pi ≠ i0) (hK : K ≠ i0) (hL : L ≠ i0) (sPK : Sep τ Pi K)
      (sPL : Sep τ Pi L) (sKL : Sep τ K L) (pf : ⟪X Pi, f⟫ = -(1 - tau7)) (pq : ⟪X Pi, q⟫ = 0)
      (pu : ⟪X Pi, u⟫ = hh) (kf : ⟪X K, f⟫ = tau7) (ku : ⟪X K, u⟫ = hh)
      (tL : 0 < ⟪X L, u⟫) : shape X = shape ref := by
    have c3 := crs Pi L sPL
    rw [pf, pq, pu] at c3
    obtain ⟨lf, lu, lq⟩ := third_pair (tge L hL tL) (nrm L) (ale L hL) c3
    have kq : ⟪X K, q⟫ ^ 2 = ss ^ 2 := by
      have := nrm K; rw [kf, ku] at this; linarith [ss_sq_eq1]
    have c4 := crs K L sKL
    rw [kf, ku, lf, lu] at c4
    rcases opposite kq lq c4 with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · exact mirror_coords hM101 hff hqq huu hfq hfu hqu hτ hfix hXf cf cq cu hPi hK hL sPK sPL
        sKL pf pq pu kf x1 ku lf x2 lu
    · exact mirror_coords hM101 hff hqq huu hfq hfu hqu hτ hfix hXf cf cq cu hPi hL hK sPL sPK
        (sKL.symm hτ) pf pq pu lf x2 lu kf x1 ku
  rcases hcase with ⟨a1, c1, a2⟩ | ⟨a2, c2, a1⟩
  · exact rest k1 k2 k3 h1 h2 h3 s12 s13 s23 a1 c1 e1 a2 e2 t3
  · exact rest k2 k1 k3 h2 h1 h3 (s12.symm hτ) s23 s13 a2 c2 e2 a1 e1 t3

theorem sep_rep {τ : Fin 7 → Fin 7} (hτ : Function.Involutive τ) {k l k' l' : Fin 7}
    (hk : k' = k ∨ k' = τ k) (hl : l' = l ∨ l' = τ l) (h : Sep τ k l) : Sep τ k' l' := by
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
  · exact h
  · exact h.swap_right hτ
  · exact h.swap_left hτ
  · exact (h.swap_left hτ).swap_right hτ

theorem mirror_case (hM101 : M101) {X : Points 7} (hX : Configuration X)
    (hM : mirrorCount X 1) (hmax : MaxLe X tau7) : shape X = shape ref := by
  obtain ⟨u, ⟨hu1, hp⟩, hcard⟩ := hM
  have hu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  have hunit : ∀ i, ⟪X i, X i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hX.2 i]; norm_num
  obtain ⟨τ, hτX⟩ := index_of_preserves X _ hp
  have hinv : Function.Involutive τ := invol_of hX.1 (refl_invol u hu) hτX
  obtain ⟨x0, hx0⟩ := Set.ncard_eq_one.mp hcard
  have hmem0 : x0 ∈ fixed X u := by rw [hx0]; exact Set.mem_singleton _
  obtain ⟨i0, hi0⟩ := hmem0.1
  have hfix : ∀ i, τ i = i ↔ i = i0 := by
    intro i
    constructor
    · intro h
      have hm : X i ∈ fixed X u := ⟨⟨i, rfl⟩, by rw [← hτX, h]⟩
      rw [hx0] at hm
      exact hX.1 (hm.trans hi0.symm)
    · rintro rfl
      apply hX.1
      rw [hτX, hi0]
      exact hmem0.2
  have hfu : ⟪X i0, u⟫ = 0 := (refl_fix_iff u _ hu).mp (by rw [← hτX, (hfix i0).mpr rfl])
  have huf : ⟪u, X i0⟫ = 0 := by rw [real_inner_comm]; exact hfu
  have hff := hunit i0
  obtain ⟨f, hXf⟩ : ∃ f, X i0 = f := ⟨_, rfl⟩
  rw [hXf] at hfu huf hff
  have hqq := cross_self u f hu hff huf
  have hqu : ⟪cross u f, u⟫ = 0 := cross_u u f
  have hfq : ⟪f, cross u f⟫ = 0 := by rw [real_inner_comm]; exact cross_f u f
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := exists_pairs τ hinv i0
  have tne (k : Fin 7) (hk : k ≠ i0) : ⟪X k, u⟫ ≠ 0 := fun h0 =>
    hk ((hfix k).mp (hX.1 (by rw [hτX]; exact (refl_fix_iff u _ hu).mpr h0)))
  have rep (k : Fin 7) (hk : k ≠ i0) :
      ∃ k', (k' = k ∨ k' = τ k) ∧ k' ≠ i0 ∧ 0 < ⟪X k', u⟫ := by
    rcases lt_or_gt_of_ne (tne k hk) with h | h
    · refine ⟨τ k, Or.inr rfl, fun e => hk (by rw [← hinv k, e, (hfix i0).mpr rfl]), ?_⟩
      rw [hτX, refl_inner_u u _ hu]; linarith
    · exact ⟨k, Or.inl rfl, hk, h⟩
  obtain ⟨a', ha', ha0, ta⟩ := rep a ha
  obtain ⟨b', hb', hb0, tb⟩ := rep b hb
  obtain ⟨c', hc', hc0, tc⟩ := rep c hc
  have sab := sep_rep hinv ha' hb' hab
  have sac := sep_rep hinv ha' hc' hac
  have sbc := sep_rep hinv hb' hc' hbc
  have hnq : ⟪-cross u f, -cross u f⟫ = 1 := by rw [inner_neg_neg]; exact hqq
  have hfnq : ⟪f, -cross u f⟫ = 0 := by rw [inner_neg_right, hfq, neg_zero]
  have hnqu : ⟪-cross u f, u⟫ = 0 := by rw [inner_neg_left, hqu, neg_zero]
  have neg (k : Fin 7) (h : ⟪X k, cross u f⟫ ≤ 0) : 0 ≤ ⟪X k, -cross u f⟫ := by
    rw [inner_neg_right]; linarith
  rcases le_total 0 ⟪X a', cross u f⟫ with pa | pa <;>
    rcases le_total 0 ⟪X b', cross u f⟫ with pb | pb <;>
    rcases le_total 0 ⟪X c', cross u f⟫ with pc | pc
  · exact mirror_final hM101 hX hmax hff hqq hu hfq hfu hqu hinv hτX hfix hXf ha0 hb0 hc0
      sab sac sbc ta tb tc pa pb
  · exact mirror_final hM101 hX hmax hff hqq hu hfq hfu hqu hinv hτX hfix hXf ha0 hb0 hc0
      sab sac sbc ta tb tc pa pb
  · exact mirror_final hM101 hX hmax hff hqq hu hfq hfu hqu hinv hτX hfix hXf ha0 hc0 hb0
      sac sab (sbc.symm hinv) ta tc tb pa pc
  · exact mirror_final hM101 hX hmax hff hnq hu hfnq hfu hnqu hinv hτX hfix hXf hb0 hc0 ha0
      sbc (sab.symm hinv) (sac.symm hinv) tb tc ta (neg b' pb) (neg c' pc)
  · exact mirror_final hM101 hX hmax hff hqq hu hfq hfu hqu hinv hτX hfix hXf hb0 hc0 ha0
      sbc (sab.symm hinv) (sac.symm hinv) tb tc ta pb pc
  · exact mirror_final hM101 hX hmax hff hnq hu hfnq hfu hnqu hinv hτX hfix hXf ha0 hc0 hb0
      sac sab (sbc.symm hinv) ta tc tb (neg a' pa) (neg c' pc)
  · exact mirror_final hM101 hX hmax hff hnq hu hfnq hfu hnqu hinv hτX hfix hXf ha0 hb0 hc0
      sab sac sbc ta tb tc (neg a' pa) (neg b' pb)
  · exact mirror_final hM101 hX hmax hff hnq hu hfnq hfu hnqu hinv hτX hfix hXf ha0 hb0 hc0
      sab sac sbc ta tb tc (neg a' pa) (neg b' pb)

end Sphere.Work.M804
