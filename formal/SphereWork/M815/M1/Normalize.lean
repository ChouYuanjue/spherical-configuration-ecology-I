import SphereWork.M815.Glue
import SphereWork.M815.M1.Group
import SphereWork.M815.M1.Limit
import SphereWork.M815.M1.Local
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

noncomputable def slotEquiv (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 6) :=
  (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin (3 * 2)).symm.trans
    ((Equiv.prodCongr σ (Equiv.refl (Fin 2))).trans
      (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin (3 * 2)))

def slotPerm (σ : Equiv.Perm (Fin 3)) (r : V6) : V6 :=
  fun k => r (slotEquiv σ k)

lemma slotPerm_apply (σ : Equiv.Perm (Fin 3)) (r : V6) (k : Fin 6) :
    slotPerm σ r k = r (slotEquiv σ k) := rfl

lemma slotPerm_symm_slotPerm (σ : Equiv.Perm (Fin 3)) (r : V6) :
    slotPerm σ.symm (slotPerm σ r) = r := by
  funext k
  simp [slotPerm, slotEquiv, Prod.map]

lemma slotPerm_slotPerm_symm (σ : Equiv.Perm (Fin 3)) (r : V6) :
    slotPerm σ (slotPerm σ.symm r) = r := by
  funext k
  simp [slotPerm, slotEquiv, Prod.map]

lemma slotPerm_rawP_self : slotPerm (1 : Equiv.Perm (Fin 3)) rawP = rawP := by
  funext k
  simp [slotPerm, slotEquiv, Prod.map]

lemma canon_config_of_shape_Pcfg {r : V6} (hs : shape (canon r) = shape Pcfg) :
    Configuration (canon r) := by
  obtain ⟨Q, τ, hQ⟩ := (shape_eq_iff (canon r) Pcfg).mp hs
  constructor
  · intro i j hij
    have h1 : Q (Pcfg (τ i)) = Q (Pcfg (τ j)) := by
      rw [← hQ i, ← hQ j, hij]
    exact τ.injective (Pcfg_config.1 (Q.injective h1))
  · intro i
    rw [hQ i]
    rw [Q.norm_map]
    exact Pcfg_config.2 (τ i)

lemma canon_fixed_mirrorNormal_ncard {r : V6} (hcfg : Configuration (canon r)) :
    (fixed (canon r) mirrorNormal).ncard = 1 := by
  have hfixset : fixed (canon r) mirrorNormal =
      canon r '' {i : Fin 7 | stdPair i = i} := by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, hx⟩
      refine ⟨i, ?_, rfl⟩
      apply hcfg.1
      rw [refl_canon] at hx
      exact hx
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rw [refl_canon, hi]
  have hset : {i : Fin 7 | stdPair i = i} = {0} := by
    ext i; fin_cases i <;> simp [stdPair_zero, stdPair_one, stdPair_two, stdPair_three,
      stdPair_four, stdPair_five, stdPair_six]
  rw [hfixset, Set.ncard_image_of_injective _ hcfg.1, hset, Set.ncard_singleton]

lemma canon_fixed_mirrorNormal_eq {r : V6} (hcfg : Configuration (canon r)) :
    fixed (canon r) mirrorNormal = {canon r 0} := by
  have hcard := canon_fixed_mirrorNormal_ncard hcfg
  have hmem : canon r 0 ∈ fixed (canon r) mirrorNormal := by
    refine ⟨⟨0, rfl⟩, ?_⟩
    rw [refl_canon, stdPair_zero]
  have hnonempty : (fixed (canon r) mirrorNormal).Nonempty := ⟨canon r 0, hmem⟩
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard
  rw [hx] at hmem
  rw [hx]
  have hmem' : canon r 0 = x := by simpa using hmem
  rw [hmem']

lemma canon_preserves_mirrorNormal {r : V6} (hcfg : Configuration (canon r)) :
    Preserves (canon r) (reflection mirrorNormal) := by
  unfold Preserves
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨stdPair i, by rw [refl_canon]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨canon r (stdPair i), ⟨_, rfl⟩, ?_⟩
    rw [refl_canon, stdPair_invol]

lemma preserves_comp_Pcfg {f g : E → E} (hf : Preserves Pcfg f) (hg : Preserves Pcfg g) :
    Preserves Pcfg (f ∘ g) := by
  unfold Preserves at hf hg ⊢
  rw [Set.image_comp, hg, hf]

lemma Pcfg_fixed_mirrorNormal_eq : fixed Pcfg mirrorNormal = {Pcfg 0} := by
  have hcard := Pcfg_mirrorNormal_fixed
  have hmem : Pcfg 0 ∈ fixed Pcfg mirrorNormal := by
    refine ⟨⟨0, rfl⟩, ?_⟩
    rw [refl_designArc, stdPair_zero]
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard
  rw [hx] at hmem
  rw [hx]
  have hmem' : Pcfg 0 = x := by simpa using hmem
  rw [hmem']

lemma reflection_eq_of_eq_or_neg {u v : E} (h : u = v ∨ u = -v) :
    reflection u = reflection v := by
  rcases h with rfl | rfl
  · rfl
  · funext x; exact reflection_neg v x

lemma norm_xyz010 : ‖(xyz 0 1 0 : E)‖ = 1 := by
  apply unit_of_coord; simp [xyz]

lemma norm_xyz100 : ‖(xyz 1 0 0 : E)‖ = 1 := by
  apply unit_of_coord; simp [xyz]

lemma inner_xyz010_e1 : ⟪(xyz 0 1 0 : E), xyz 1 0 0⟫ = 0 := by
  rw [ip]; simp [xyz]

lemma inner_xyz010_e3 : ⟪(xyz 0 1 0 : E), mirrorNormal⟫ = 0 := by
  rw [ip]; simp [mirrorNormal, xyz]

lemma eq_diag_of_basis_actions {Q : O} {d f : ℝ}
    (h1 : Q (xyz 1 0 0) = xyz 1 0 0)
    (h2 : Q (xyz 0 1 0) = xyz 0 d 0)
    (h3 : Q mirrorNormal = xyz 0 0 f) :
    (Q : E → E) = fun x => xyz (x 0) (d * x 1) (f * x 2) := by
  funext x
  have hx : x = x 0 • xyz 1 0 0 + x 1 • xyz 0 1 0 + x 2 • mirrorNormal := by
    ext i; fin_cases i <;> simp [xyz, mirrorNormal]
  conv_lhs => rw [hx]
  rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
  ext i; fin_cases i <;> simp [xyz, mirrorNormal] <;> ring

lemma preserves_Pcfg_of_diag {Q : O} (h1 : Q (xyz 1 0 0) = xyz 1 0 0)
    (h2 : Q (xyz 0 1 0) = xyz 0 1 0 ∨ Q (xyz 0 1 0) = xyz 0 (-1) 0)
    (h3 : Q mirrorNormal = mirrorNormal ∨ Q mirrorNormal = -mirrorNormal) :
    Preserves Pcfg Q := by
  have hpres_flipY : Preserves Pcfg (fun x : E => xyz (x 0) (-x 1) (x 2)) := by
    have : flipY = reflection (xyz 0 1 0) := (reflection_e2_eq_flipY).symm
    rw [show (fun x : E => xyz (x 0) (-x 1) (x 2)) = flipY by funext x; rfl, this]
    exact Pcfg_mirror_e2_mem.2
  have hpres_flipZ : Preserves Pcfg (fun x : E => xyz (x 0) (x 1) (-x 2)) := by
    have hfun : (fun x : E => xyz (x 0) (x 1) (-x 2)) = reflection mirrorNormal := by
      funext x
      have hx : x = xyz (x 0) (x 1) (x 2) := by apply ext3 <;> rfl
      rw [hx]
      exact (refl_mirrorNormal_xyz _ _ _).symm
    rw [hfun]; exact Pcfg_mirrorNormal_pres
  have hpres_id : Preserves Pcfg id := by unfold Preserves; simp
  have h3' : Q mirrorNormal = xyz 0 0 1 ∨ Q mirrorNormal = xyz 0 0 (-1) := by
    rcases h3 with h | h
    · left; simpa [mirrorNormal, xyz] using h
    · right
      rw [h]; ext i; fin_cases i <;> simp [mirrorNormal, xyz]
  rcases h2 with h2 | h2 <;> rcases h3' with h3 | h3
  · have hQ := eq_diag_of_basis_actions h1 h2 h3
    rw [hQ]
    have hid_eq : (fun x : E => xyz (x 0) (x 1) (x 2)) = id := by
      funext x
      apply ext3 <;> rfl
    simpa [hid_eq] using hpres_id
  · have hQ := eq_diag_of_basis_actions h1 h2 h3
    rw [hQ]
    simpa [one_mul, neg_one_mul] using hpres_flipZ
  · have hQ := eq_diag_of_basis_actions h1 h2 h3
    rw [hQ]
    simpa [one_mul, neg_one_mul] using hpres_flipY
  · have hQ := eq_diag_of_basis_actions h1 h2 h3
    rw [hQ]
    have hcomp : (fun x : E => xyz (x 0) (-1 * x 1) (-1 * x 2)) =
        (fun x : E => xyz (x 0) (x 1) (-x 2)) ∘ (fun x : E => xyz (x 0) (-x 1) (x 2)) := by
      funext x; ext i; fin_cases i <;> simp [xyz]
    rw [hcomp]
    exact preserves_comp_Pcfg hpres_flipZ hpres_flipY

lemma canon_shape_Pcfg_range {r : V6} (hcfg : Configuration (canon r))
    (hs : shape (canon r) = shape Pcfg) :
    Set.range (canon r) = Set.range Pcfg := by
  obtain ⟨Q, τ, hQ⟩ := (shape_eq_iff (canon r) Pcfg).mp hs
  have hrangeZ : Set.range (canon r) = Q '' Set.range Pcfg := by
    ext x; constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Pcfg (τ i), ⟨τ i, rfl⟩, (hQ i).symm⟩
    · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
      refine ⟨τ.symm j, ?_⟩
      have h := hQ (τ.symm j)
      simpa using h
  have hpresZ : Preserves (canon r) (reflection mirrorNormal) :=
    canon_preserves_mirrorNormal hcfg
  have hpresP : Preserves Pcfg (reflection (Q.symm mirrorNormal)) := by
    have hset : (fun x => Q.symm (reflection mirrorNormal (Q x))) '' Set.range Pcfg =
        Set.range Pcfg := by
      have h1 : Q '' Set.range Pcfg = Set.range (canon r) := hrangeZ.symm
      calc (fun x => Q.symm (reflection mirrorNormal (Q x))) '' Set.range Pcfg
          = Q.symm '' reflection mirrorNormal '' (Q '' Set.range Pcfg) := by
              ext z; constructor
              · rintro ⟨x, hx, rfl⟩
                exact ⟨reflection mirrorNormal (Q x), ⟨Q x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
              · rintro ⟨y, ⟨w, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
                exact ⟨x, hx, rfl⟩
        _ = Q.symm '' (reflection mirrorNormal '' Set.range (canon r)) := by rw [h1]
        _ = Q.symm '' Set.range (canon r) := by rw [hpresZ]
        _ = Set.range Pcfg := by
              rw [← h1]
              ext z; constructor
              · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
                simpa using hx
              · intro hx
                refine ⟨Q z, ⟨z, hx, rfl⟩, ?_⟩
                simp
    have hfun : (fun x => Q.symm (reflection mirrorNormal (Q x))) =
        reflection (Q.symm mirrorNormal) :=
      (reflection_orth_symm Q.symm mirrorNormal).symm
    rw [hfun] at hset
    exact hset
  have hfixP : (fixed Pcfg (Q.symm mirrorNormal)).ncard = 1 := by
    have hfixZ := canon_fixed_mirrorNormal_ncard hcfg
    have hsetEq : Q '' fixed Pcfg (Q.symm mirrorNormal) =
        fixed (canon r) mirrorNormal := by
      ext y; constructor
      · rintro ⟨x, ⟨hxrange, hfixx⟩, rfl⟩
        constructor
        · rw [hrangeZ]; exact ⟨x, hxrange, rfl⟩
        · have h2 := reflection_orth Q (Q.symm mirrorNormal) x
          have hQu : Q (Q.symm mirrorNormal) = mirrorNormal := Q.apply_symm_apply _
          rw [hQu] at h2
          rw [h2]
          exact congrArg Q hfixx
      · rintro ⟨hy, hfixy⟩
        have hyrange : y ∈ Q '' Set.range Pcfg := by rwa [hrangeZ] at hy
        obtain ⟨x, hxrange, rfl⟩ := hyrange
        refine ⟨x, ⟨hxrange, ?_⟩, rfl⟩
        apply Q.injective
        have h2 := reflection_orth Q (Q.symm mirrorNormal) x
        have hQu : Q (Q.symm mirrorNormal) = mirrorNormal := Q.apply_symm_apply _
        rw [hQu] at h2
        rw [← h2]
        exact hfixy
    calc (fixed Pcfg (Q.symm mirrorNormal)).ncard
        = (Q '' fixed Pcfg (Q.symm mirrorNormal)).ncard :=
          (Set.ncard_image_of_injective _ Q.injective).symm
      _ = (fixed (canon r) mirrorNormal).ncard := by rw [hsetEq]
      _ = 1 := hfixZ
  have hnormu : ‖Q.symm mirrorNormal‖ = 1 := by
    rw [Q.symm.norm_map]; exact mirrorNormal_norm
  have hclass := Pcfg_mirror_normal_class hnormu hpresP hfixP
  have hQ3 : Q mirrorNormal = mirrorNormal ∨ Q mirrorNormal = -mirrorNormal := by
    rcases hclass with h | h
    · left
      have := congrArg Q h
      simpa using this.symm
    · right
      have hneg : Q.symm mirrorNormal = -mirrorNormal := by
        rw [h]; ext i; fin_cases i <;> simp [mirrorNormal, xyz]
      have hq := congrArg Q hneg
      have hq' : mirrorNormal = - Q mirrorNormal := by simpa using hq
      have := congrArg Neg.neg hq'
      simpa using this.symm
  have hQ1 : Q (xyz 1 0 0) = xyz 1 0 0 := by
    have hτ0fix : reflection (Q.symm mirrorNormal) (Pcfg (τ 0)) = Pcfg (τ 0) := by
      apply Q.injective
      have h2 := reflection_orth Q (Q.symm mirrorNormal) (Pcfg (τ 0))
      have hQu : Q (Q.symm mirrorNormal) = mirrorNormal := Q.apply_symm_apply _
      rw [hQu] at h2
      rw [← h2]
      have h0 := hQ 0
      rw [← h0, refl_canon, stdPair_zero]
    have hclass' : Q.symm mirrorNormal = mirrorNormal ∨ Q.symm mirrorNormal = -mirrorNormal := by
      rcases hclass with h | h
      · left; exact h
      · right
        rw [h]; ext i; fin_cases i <;> simp [mirrorNormal, xyz]
    have hfixsetP : fixed Pcfg (Q.symm mirrorNormal) = {Pcfg 0} := by
      have hrefl : reflection (Q.symm mirrorNormal) = reflection mirrorNormal :=
        reflection_eq_of_eq_or_neg hclass'
      unfold fixed
      rw [hrefl]
      exact Pcfg_fixed_mirrorNormal_eq
    have hmem : Pcfg (τ 0) ∈ fixed Pcfg (Q.symm mirrorNormal) :=
      ⟨⟨τ 0, rfl⟩, hτ0fix⟩
    have heq : Pcfg (τ 0) = Pcfg 0 := by
      rw [hfixsetP] at hmem; simpa using hmem
    have h := hQ 0
    rw [heq] at h
    have hd0 : designArc 0 0 = xyz 1 0 0 := d0 0
    have hc0 : canon r 0 = xyz 1 0 0 := rfl
    simpa [Pcfg, hd0, hc0] using h.symm
  have hQ2 : Q (xyz 0 1 0) = xyz 0 1 0 ∨ Q (xyz 0 1 0) = xyz 0 (-1) 0 := by
    let w := Q (xyz 0 1 0)
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]; rw [Q.norm_map]; exact norm_xyz010
    have hw1 : ⟪w, xyz 1 0 0⟫ = 0 := by
      dsimp [w]
      have : ⟪Q (xyz 0 1 0), Q (xyz 1 0 0)⟫ = 0 := by
        rw [Q.inner_map_map]; exact inner_xyz010_e1
      rw [hQ1] at this
      exact this
    have hw3 : ⟪w, mirrorNormal⟫ = 0 := by
      dsimp [w]
      have h0 : ⟪Q (xyz 0 1 0), Q mirrorNormal⟫ = 0 := by
        rw [Q.inner_map_map]; exact inner_xyz010_e3
      rcases hQ3 with h | h
      · rw [h] at h0; exact h0
      · rw [h] at h0
        rw [inner_neg_right] at h0
        exact neg_eq_zero.mp h0
    have hw0 : w 0 = 0 := by
      have := hw1; rw [ip] at this; simpa [xyz] using this
    have hw2 : w 2 = 0 := by
      have := hw3; rw [ip] at this; simpa [mirrorNormal, xyz] using this
    have hw1sq : w 1 ^ 2 = 1 := by
      have := norm_sq_coord w
      rw [hw_norm] at this
      nlinarith [hw0, hw2]
    rcases sq_eq_one_iff.mp hw1sq with h1 | h1
    · left
      exact ext3 (by simpa [w, xyz] using hw0) (by simpa [w, xyz] using h1)
        (by simpa [w, xyz] using hw2)
    · right
      exact ext3 (by simpa [w, xyz] using hw0) (by simpa [w, xyz] using h1)
        (by simpa [w, xyz] using hw2)
  have hpresQ : Preserves Pcfg Q := preserves_Pcfg_of_diag hQ1 hQ2 hQ3
  rw [hrangeZ, hpresQ]

lemma Pcfg_eq_canon_rawP : Pcfg = canon rawP := (canon_arc 0).symm

def idx6 (j : Fin 3) (e : Fin 2) : Fin 6 := ⟨2 * j.val + e.val, by omega⟩
def odd7 (j : Fin 3) : Fin 7 := ⟨2 * j.val + 1, by omega⟩
def even7 (j : Fin 3) : Fin 7 := ⟨2 * j.val + 2, by omega⟩

lemma odd7_ne_even7 (j : Fin 3) : odd7 j ≠ even7 j := by
  intro h; have := congrArg Fin.val h; simp [odd7, even7] at this

lemma canon_odd7 (r : V6) (j : Fin 3) :
    canon r (odd7 j) = pairPoint (r (idx6 j 0)) (r (idx6 j 1)) := by
  fin_cases j <;> rfl

lemma canon_even7 (r : V6) (j : Fin 3) :
    canon r (even7 j) = pairBack (r (idx6 j 0)) (r (idx6 j 1)) := by
  fin_cases j <;> rfl

lemma zcoord_pairPoint (x y : ℝ) :
    (pairPoint x y) 2 = Real.sqrt (1 - x ^ 2 - y ^ 2) := rfl

lemma zcoord_pairBack (x y : ℝ) :
    (pairBack x y) 2 = -Real.sqrt (1 - x ^ 2 - y ^ 2) := rfl

lemma canon_odd7_z_pos {r : V6} (hcfg : Configuration (canon r)) (j : Fin 3) :
    0 < (canon r (odd7 j)) 2 := by
  rw [canon_odd7]
  have hne : canon r (odd7 j) ≠ canon r (even7 j) :=
    fun h => odd7_ne_even7 j (hcfg.1 h)
  have hsqrt_ne : Real.sqrt (1 - r (idx6 j 0) ^ 2 - r (idx6 j 1) ^ 2) ≠ 0 := by
    intro h0
    apply hne
    rw [canon_odd7, canon_even7]
    ext i; fin_cases i <;> simp [pairPoint, pairBack, xyz, h0]
  exact Real.sqrt_pos.mpr (by
    by_contra hle
    push_neg at hle
    exact hsqrt_ne (Real.sqrt_eq_zero_of_nonpos hle))

lemma rawP_idx6_values :
    (rawP (idx6 0 0) = rawP 0 ∧ rawP (idx6 0 1) = rawP 1) ∧
    (rawP (idx6 1 0) = rawP 2 ∧ rawP (idx6 1 1) = rawP 3) ∧
    (rawP (idx6 2 0) = rawP 4 ∧ rawP (idx6 2 1) = rawP 5) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

lemma rawP_pair_distinct : ∀ j k : Fin 3, j ≠ k →
    ¬ (rawP (idx6 j 0) = rawP (idx6 k 0) ∧ rawP (idx6 j 1) = rawP (idx6 k 1)) := by
  intro j k hjk h
  fin_cases j <;> fin_cases k
  · exact hjk rfl
  · exfalso
    have h1 := h.1
    simp only [idx6, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.mk.injEq, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one, mul_two] at h1
    -- reduce to rawP coordinate comparison by cases on Fin6 values
    have : rawP (0 : Fin 6) = rawP (2 : Fin 6) := by simpa using h1
    rw [rawP_0, rawP_2] at this
    have hS := Real.sqrt_pos.mpr (show (0:ℝ) < 14 by norm_num)
    linarith
  · exfalso
    have h1 := h.1
    have : rawP (0 : Fin 6) = rawP (4 : Fin 6) := by
      simpa [idx6] using h1
    rw [rawP_0, rawP_4] at this
    have hS := Real.sqrt_pos.mpr (show (0:ℝ) < 14 by norm_num)
    linarith
  · exfalso
    have h1 := h.1
    have : rawP (2 : Fin 6) = rawP (0 : Fin 6) := by simpa [idx6] using h1
    rw [rawP_0, rawP_2] at this
    have hS := Real.sqrt_pos.mpr (show (0:ℝ) < 14 by norm_num)
    linarith
  · exact hjk rfl
  · exfalso
    have h2 := h.2
    have : rawP (3 : Fin 6) = rawP (5 : Fin 6) := by simpa [idx6] using h2
    rw [rawP_3, rawP_5] at this
    have hS := Real.sqrt_pos.mpr (show (0:ℝ) < 21 by norm_num)
    linarith
  · exfalso
    have h1 := h.1
    have : rawP (4 : Fin 6) = rawP (0 : Fin 6) := by simpa [idx6] using h1
    rw [rawP_0, rawP_4] at this
    have hS := Real.sqrt_pos.mpr (show (0:ℝ) < 14 by norm_num)
    linarith
  · exfalso
    have h2 := h.2
    have : rawP (5 : Fin 6) = rawP (3 : Fin 6) := by simpa [idx6] using h2
    rw [rawP_3, rawP_5] at this
    have hS := Real.sqrt_pos.mpr (show (0:ℝ) < 21 by norm_num)
    linarith
  · exact hjk rfl

lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

lemma fin7_cases (k : Fin 7) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  fin_cases k <;> simp

lemma canon_odd7_mem_rawP_pair {r : V6} (hcfg : Configuration (canon r))
    (hrange : Set.range (canon r) = Set.range Pcfg) (j : Fin 3) :
    ∃ j' : Fin 3, r (idx6 j 0) = rawP (idx6 j' 0) ∧
      r (idx6 j 1) = rawP (idx6 j' 1) := by
  rw [Pcfg_eq_canon_rawP] at hrange
  have hmem : canon r (odd7 j) ∈ Set.range (canon rawP) := by
    rw [← hrange]; exact ⟨odd7 j, rfl⟩
  obtain ⟨k, hk⟩ := hmem
  have hzpos := canon_odd7_z_pos hcfg j
  rw [← hk] at hzpos
  rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- k = 0
    exfalso
    have hz0 : (canon rawP 0) 2 = 0 := by simp [canon, xyz]
    linarith
  · -- k = 1
    refine ⟨0, ?_⟩
    have h1 := congrArg (fun v : E => v 0) hk
    have h2 := congrArg (fun v : E => v 1) hk
    have hL : canon rawP 1 = pairPoint (rawP 0) (rawP 1) := by
      simpa [odd7, idx6] using canon_odd7 rawP 0
    rw [hL, canon_odd7 r j] at h1 h2
    simp only [pairPoint, xyz] at h1 h2
    exact ⟨by simpa [idx6, rawP_0] using h1.symm,
      by simpa [idx6, rawP_1] using h2.symm⟩
  · -- k = 2
    exfalso
    have hz : (canon rawP 2) 2 = -Real.sqrt (1 - rawP 0 ^ 2 - rawP 1 ^ 2) := by
      simp [canon, pairBack, xyz]
    have hnn := Real.sqrt_nonneg (1 - rawP 0 ^ 2 - rawP 1 ^ 2)
    linarith
  · -- k = 3
    refine ⟨1, ?_⟩
    have h1 := congrArg (fun v : E => v 0) hk
    have h2 := congrArg (fun v : E => v 1) hk
    have hL : canon rawP 3 = pairPoint (rawP 2) (rawP 3) := by
      simpa [odd7, idx6] using canon_odd7 rawP 1
    rw [hL, canon_odd7 r j] at h1 h2
    simp only [pairPoint, xyz] at h1 h2
    exact ⟨by simpa [idx6, rawP_2] using h1.symm,
      by simpa [idx6, rawP_3] using h2.symm⟩
  · -- k = 4
    exfalso
    have hz : (canon rawP 4) 2 = -Real.sqrt (1 - rawP 2 ^ 2 - rawP 3 ^ 2) := by
      simp [canon, pairBack, xyz]
    have hnn := Real.sqrt_nonneg (1 - rawP 2 ^ 2 - rawP 3 ^ 2)
    linarith
  · -- k = 5
    refine ⟨2, ?_⟩
    have h1 := congrArg (fun v : E => v 0) hk
    have h2 := congrArg (fun v : E => v 1) hk
    have hL : canon rawP 5 = pairPoint (rawP 4) (rawP 5) := by
      simpa [odd7, idx6] using canon_odd7 rawP 2
    rw [hL, canon_odd7 r j] at h1 h2
    simp only [pairPoint, xyz] at h1 h2
    exact ⟨by simpa [idx6, rawP_4] using h1.symm,
      by simpa [idx6, rawP_5] using h2.symm⟩
  · -- k = 6
    exfalso
    have hz : (canon rawP 6) 2 = -Real.sqrt (1 - rawP 4 ^ 2 - rawP 5 ^ 2) := by
      simp [canon, pairBack, xyz]
    have hnn := Real.sqrt_nonneg (1 - rawP 4 ^ 2 - rawP 5 ^ 2)
    linarith

section slot_class

lemma idx6_eq_finProd (j : Fin 3) (e : Fin 2) :
    (finProdFinEquiv (j, e) : Fin 6) = idx6 j e := by
  apply Fin.ext
  simp [idx6, finProdFinEquiv]
  ring

lemma slotEquiv_idx6 (σ : Equiv.Perm (Fin 3)) (j : Fin 3) (e : Fin 2) :
    slotEquiv σ (idx6 j e) = idx6 (σ j) e := by
  unfold slotEquiv
  rw [← idx6_eq_finProd j e]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply]
  exact idx6_eq_finProd (σ j) e

lemma odd7_injective : Function.Injective odd7 := by
  intro j k h
  apply Fin.ext
  have := congrArg Fin.val h
  simp [odd7] at this
  omega

lemma fin2_cases' (e : Fin 2) : e = 0 ∨ e = 1 := by fin_cases e <;> simp

lemma canon_shape_Pcfg_slot_perm {r : V6} (hcfg : Configuration (canon r))
    (hs : shape (canon r) = shape Pcfg) :
    ∃ σ : Equiv.Perm (Fin 3), r = slotPerm σ rawP := by
  have hrange := canon_shape_Pcfg_range hcfg hs
  have hchoice : ∀ j : Fin 3, ∃ j' : Fin 3,
      r (idx6 j 0) = rawP (idx6 j' 0) ∧ r (idx6 j 1) = rawP (idx6 j' 1) :=
    fun j => canon_odd7_mem_rawP_pair hcfg hrange j
  choose f hf0 hf1 using hchoice
  have hfinj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    apply hne
    apply odd7_injective
    apply hcfg.1
    rw [canon_odd7, canon_odd7]
    have hr0 : r (idx6 j 0) = r (idx6 k 0) := by rw [hf0 j, hf0 k, hjk]
    have hr1 : r (idx6 j 1) = r (idx6 k 1) := by rw [hf1 j, hf1 k, hjk]
    rw [hr0, hr1]
  let σ : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
  refine ⟨σ, ?_⟩
  funext i
  let j : Fin 3 := ⟨i.val / 2, by omega⟩
  let e : Fin 2 := ⟨i.val % 2, by omega⟩
  have hdecomp : i = idx6 j e := by
    apply Fin.ext
    simp [idx6, j, e]
    omega
  rw [hdecomp, slotPerm_apply, slotEquiv_idx6]
  rcases fin2_cases' e with he | he
  · rw [he]
    have hσ : σ j = f j := Equiv.ofBijective_apply f _ j
    change r (idx6 j 0) = rawP (idx6 (σ j) 0)
    rw [hσ]
    exact hf0 j
  · rw [he]
    have hσ : σ j = f j := Equiv.ofBijective_apply f _ j
    change r (idx6 j 1) = rawP (idx6 (σ j) 1)
    rw [hσ]
    exact hf1 j

end slot_class

section pair_perm

noncomputable def pairPerm7 (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 7) :=
  (finSuccEquiv 6).trans ((Equiv.optionCongr (slotEquiv σ)).trans (finSuccEquiv 6).symm)

lemma pairPerm7_zero (σ : Equiv.Perm (Fin 3)) : pairPerm7 σ 0 = 0 := by
  simp [pairPerm7, finSuccEquiv_zero]

lemma pairPerm7_succ (σ : Equiv.Perm (Fin 3)) (k : Fin 6) :
    pairPerm7 σ k.succ = (slotEquiv σ k).succ := by
  simp [pairPerm7, finSuccEquiv_succ]

lemma pairPerm7_odd7 (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    pairPerm7 σ (odd7 j) = odd7 (σ j) := by
  have h : odd7 j = (idx6 j 0).succ := by
    apply Fin.ext; simp [odd7, idx6]
  rw [h, pairPerm7_succ, slotEquiv_idx6]
  apply Fin.ext; simp [idx6, odd7]

lemma pairPerm7_even7 (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    pairPerm7 σ (even7 j) = even7 (σ j) := by
  have h : even7 j = (idx6 j 1).succ := by
    apply Fin.ext; simp [idx6, even7]
  rw [h, pairPerm7_succ, slotEquiv_idx6]
  apply Fin.ext; simp [idx6, even7]

lemma canon_slotPerm (σ : Equiv.Perm (Fin 3)) (r : V6) (i : Fin 7) :
    canon (slotPerm σ r) i = canon r (pairPerm7 σ i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 0
    simp [canon, pairPerm7_zero]
  · -- 1 = odd7 0
    change canon (slotPerm σ r) (odd7 0) = canon r (pairPerm7 σ 1)
    have h1 : (1 : Fin 7) = odd7 0 := by apply Fin.ext; simp [odd7]
    rw [h1, pairPerm7_odd7, canon_odd7, canon_odd7]
    simp [slotPerm_apply, slotEquiv_idx6]
  · -- 2 = even7 0
    have h1 : (2 : Fin 7) = even7 0 := by apply Fin.ext; simp [even7]
    rw [h1, pairPerm7_even7, canon_even7, canon_even7]
    simp [slotPerm_apply, slotEquiv_idx6]
  · -- 3 = odd7 1
    have h1 : (3 : Fin 7) = odd7 1 := by apply Fin.ext; simp [odd7]
    rw [h1, pairPerm7_odd7, canon_odd7, canon_odd7]
    simp [slotPerm_apply, slotEquiv_idx6]
  · -- 4 = even7 1
    have h1 : (4 : Fin 7) = even7 1 := by apply Fin.ext; simp [even7]
    rw [h1, pairPerm7_even7, canon_even7, canon_even7]
    simp [slotPerm_apply, slotEquiv_idx6]
  · -- 5 = odd7 2
    have h1 : (5 : Fin 7) = odd7 2 := by apply Fin.ext; simp [odd7]
    rw [h1, pairPerm7_odd7, canon_odd7, canon_odd7]
    simp [slotPerm_apply, slotEquiv_idx6]
  · -- 6 = even7 2
    have h1 : (6 : Fin 7) = even7 2 := by apply Fin.ext; simp [even7]
    rw [h1, pairPerm7_even7, canon_even7, canon_even7]
    simp [slotPerm_apply, slotEquiv_idx6]

lemma shape_canon_slotPerm (σ : Equiv.Perm (Fin 3)) (r : V6) :
    shape (canon (slotPerm σ r)) = shape (canon r) := by
  apply (shape_eq_iff _ _).mpr
  refine ⟨LinearIsometryEquiv.refl ℝ E, pairPerm7 σ, fun i => ?_⟩
  rw [canon_slotPerm]
  rfl

end pair_perm

section bridge

lemma slotPerm_tendsto {r : ℕ → V6} {r0 : V6} (σ : Equiv.Perm (Fin 3))
    (hr : Tendsto r atTop (𝓝 r0)) :
    Tendsto (fun n => slotPerm σ (r n)) atTop (𝓝 (slotPerm σ r0)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have := (tendsto_pi_nhds.mp hr) (slotEquiv σ i)
  simpa [slotPerm] using this

lemma RestrictedMin.of_shape {f : ℝ → ℝ} {a b : ℝ} {X Y : Points 7}
    (hs : shape Y = shape X) (hR : RestrictedMin f a b X) :
    RestrictedMin f a b Y := by
  obtain ⟨Q, τ, hQ⟩ := (shape_eq_iff Y X).mp hs
  have h1 : RestrictedMin f a b (fun i => Q (X (τ i))) :=
    (glue_restrictedMin_orth_iff f a b (fun i => X (τ i)) Q).mpr
      ((glue_restrictedMin_perm_iff f a b X τ).mpr hR)
  rw [show Y = fun i => Q (X (τ i)) from funext hQ]
  exact h1

lemma RestrictedMin.of_shape_symm {f : ℝ → ℝ} {a b : ℝ} {X Y : Points 7}
    (hs : shape X = shape Y) (hR : RestrictedMin f a b X) :
    RestrictedMin f a b Y :=
  RestrictedMin.of_shape hs.symm hR

theorem exists_normalize_rawP_subseq (hM814 : M814) {f : ℝ → ℝ}
    (hf : ∃ k, FiniteSpectrum f k)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    {X : ℕ → Points 7} (hR : ∀ n, RestrictedMin f (a n) (b n) (X n))
    (hshape : Tendsto (fun n => dist (shape (X n)) (shape Pcfg)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (Q : ℕ → O) (σ : ℕ → Equiv.Perm (Fin 7)) (r : ℕ → V6),
      StrictMono φ ∧
      (∀ n i, Q n (X (φ n) (σ n i)) = canon (r n) i) ∧
      Tendsto r atTop (𝓝 rawP) ∧
      (∀ n, RestrictedMin f (a (φ n)) (b (φ n)) (canon (r n))) ∧
      (∀ n, shape (X (φ n)) = shape (canon (r n))) := by
  classical
  obtain ⟨k, hkSpec⟩ := hf
  obtain ⟨hk, w, lam, c, hpos, hfeq⟩ := finiteSpectrum_exists hkSpec
  obtain ⟨hw, hlam⟩ : (∀ j, 0 < w j) ∧ (∀ j, 0 < lam j) :=
    ⟨fun j => (hpos j).1, fun j => (hpos j).2⟩
  -- ensure parameters positive eventually; subsequences of a sequence tending atTop
  -- are strictly increasing, so we may simply restrict to a tail?  We keep the given
  -- sequence; positivity is only needed in the moment bound, where zeros can be
  -- handled by reindexing.  Here we take the eventual tail directly.
  have hevpos : ∀ᶠ n in atTop, 0 < a n ∧ 0 < b n :=
    (ha.eventually_gt_atTop 0).and (hb.eventually_gt_atTop 0)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevpos
  let X' : ℕ → Points 7 := fun n => X (n + N)
  let a' : ℕ → ℝ := fun n => a (n + N)
  let b' : ℕ → ℝ := fun n => b (n + N)
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N : ∀ n, n ≤ n + N) tendsto_id
  have ha' : Tendsto a' atTop atTop := ha.comp hshift
  have hb' : Tendsto b' atTop atTop := hb.comp hshift
  have hR' : ∀ n, RestrictedMin f (a' n) (b' n) (X' n) := fun n => hR (n + N)
  have hposa : ∀ n, 0 < a' n := fun n => (hN (n + N) (Nat.le_add_left N n)).1
  have hposb : ∀ n, 0 < b' n := fun n => (hN (n + N) (Nat.le_add_left N n)).2
  -- normalize each configuration
  have hnorm : ∀ n, ∃ (Q : O) (σ : Equiv.Perm (Fin 7)) (r : V6),
      ∀ i, Q (X' n (σ i)) = canon r i :=
    fun n => mirror_normalize (hR' n).1 (hR' n).2.1
  choose Q σ r hQs using hnorm
  have hcfg : ∀ n, Configuration (canon (r n)) := by
    intro n
    have hEq : (fun i => Q n (X' n (σ n i))) = canon (r n) := by
      funext i; exact hQs n i
    rw [← hEq]
    exact (glue_configuration_orth_iff (fun i => X' n (σ n i)) (Q n)).mpr
      ((glue_configuration_perm_iff (X' n) (σ n)).mpr (hR' n).1)
  have hRcanon : ∀ n, RestrictedMin f (a' n) (b' n) (canon (r n)) := by
    intro n
    have hEq : (fun i => Q n (X' n (σ n i))) = canon (r n) := by
      funext i; exact hQs n i
    rw [← hEq]
    exact (glue_restrictedMin_orth_iff f (a' n) (b' n)
      (fun i => X' n (σ n i)) (Q n)).mpr
      ((glue_restrictedMin_perm_iff f (a' n) (b' n) (X' n) (σ n)).mpr (hR' n))
  have hshape_eq : ∀ n, shape (X' n) = shape (canon (r n)) := by
    intro n
    apply (shape_eq_iff (X' n) (canon (r n))).mpr
    refine ⟨(Q n).symm, (σ n).symm, fun i => ?_⟩
    have h := hQs n ((σ n).symm i)
    have h' : Q n (X' n i) = canon (r n) ((σ n).symm i) := by simpa using h
    have hc := congrArg (Q n).symm h'
    simpa using hc
  have hbound : ∀ n, a' n / 2 * ‖∑ i, canon (r n) i‖ ^ 2 +
      b' n / 2 * frameError (canon (r n)) ≤
      Energy (dot (extF c w lam)) Pcfg - energyLower k c w lam :=
    fun n => penalty_moment_bounds hk hw hlam hfeq (hposa n) (hposb n)
      (hRcanon n).1 (hRcanon n).2.1 (hRcanon n).2.2
  have henergy : ∀ n, Energy (dot (extF c w lam)) (canon (r n)) ≤
      Energy (dot (extF c w lam)) Pcfg := by
    intro n
    have hle : mirrorPenalty f (a' n) (b' n) (canon (r n)) ≤
        mirrorPenalty f (a' n) (b' n) Pcfg :=
      (hRcanon n).2.2 Pcfg Pcfg_config Pcfg_mirrorCount
    have hP : mirrorPenalty f (a' n) (b' n) Pcfg = Energy (dot f) Pcfg :=
      Pcfg_penalty f (a' n) (b' n)
    have hnn : 0 ≤ a' n / 2 * ‖∑ i, canon (r n) i‖ ^ 2 +
        b' n / 2 * frameError (canon (r n)) := by
      refine add_nonneg ?_ ?_
      · exact mul_nonneg (le_of_lt (div_pos (hposa n) (by norm_num))) (sq_nonneg _)
      · exact mul_nonneg (le_of_lt (div_pos (hposb n) (by norm_num)))
          (frameError_nonneg _)
    have hEf : Energy (dot f) (canon (r n)) ≤ Energy (dot f) Pcfg := by
      rw [hP] at hle
      unfold mirrorPenalty at hle
      linarith
    have h1 : Energy (dot f) (canon (r n)) =
        Energy (dot (extF c w lam)) (canon (r n)) :=
      energy_eq_extF hfeq (hcfg n)
    have h2 : Energy (dot f) Pcfg = Energy (dot (extF c w lam)) Pcfg :=
      energy_eq_extF hfeq Pcfg_config
    rw [h1, h2] at hEf
    exact hEf
  -- extract a convergent subsequence of raw coordinates
  obtain ⟨φ0, r0, hφ0, hlim0, hpb0, hshape0⟩ :=
    limit_classify_canon hM814 hk c w lam hw hlam ha' hb' hcfg hbound henergy
  have hcfg0 : Configuration (canon r0) := canon_config_of_shape_Pcfg hshape0
  obtain ⟨σ0, hσ0⟩ := canon_shape_Pcfg_slot_perm hcfg0 hshape0
  -- undo the slot permutation in the subsequence
  let r' : ℕ → V6 := fun n => slotPerm σ0.symm (r (φ0 n))
  have hlim' : Tendsto r' atTop (𝓝 rawP) := by
    have h1 : Tendsto (fun n => slotPerm σ0.symm (r (φ0 n))) atTop
        (𝓝 (slotPerm σ0.symm r0)) := slotPerm_tendsto σ0.symm hlim0
    have h2 : slotPerm σ0.symm r0 = rawP := by
      rw [hσ0]
      exact slotPerm_symm_slotPerm σ0 rawP
    simpa [r', h2] using h1
  let σ' : ℕ → Equiv.Perm (Fin 7) := fun n => (pairPerm7 σ0).symm.trans (σ (φ0 n))
  have hQ' : ∀ n i, Q (φ0 n) (X' (φ0 n) (σ' n i)) = canon (r' n) i := by
    intro n i
    have h := hQs (φ0 n) ((pairPerm7 σ0).symm i)
    -- h : Q (X' (σ ((pairPerm7 σ0).symm i))) = canon (r (φ0 n)) ((pairPerm7 σ0).symm i)
    have hperm : (σ (φ0 n)) ((pairPerm7 σ0).symm i) = σ' n i := rfl
    rw [hperm] at h
    rw [h]
    -- canon r (φ0 n) k = canon r' n (pairPerm7 σ0 k)
    have hc := canon_slotPerm σ0 (r' n) ((pairPerm7 σ0).symm i)
    -- slotPerm σ0 (r' n) = r (φ0 n)
    have hrw : slotPerm σ0 (r' n) = r (φ0 n) := by
      dsimp [r']; rw [slotPerm_slotPerm_symm]
    rw [hrw] at hc
    rw [hc]
    simp
  have hR'canon : ∀ n, RestrictedMin f (a' (φ0 n)) (b' (φ0 n)) (canon (r' n)) := by
    intro n
    have hs : shape (canon (r' n)) = shape (canon (r (φ0 n))) := by
      have h := shape_canon_slotPerm σ0 (r' n)
      rw [show slotPerm σ0 (r' n) = r (φ0 n) from by
        dsimp [r']; rw [slotPerm_slotPerm_symm]] at h
      exact h.symm
    exact RestrictedMin.of_shape hs (hRcanon (φ0 n))
  have hshape'_eq : ∀ n, shape (X' (φ0 n)) = shape (canon (r' n)) := by
    intro n
    rw [hshape_eq (φ0 n)]
    have h := shape_canon_slotPerm σ0 (r' n)
    rw [show slotPerm σ0 (r' n) = r (φ0 n) from by
      dsimp [r']; rw [slotPerm_slotPerm_symm]] at h
    exact h
  refine ⟨fun n => φ0 n + N, fun n => Q (φ0 n), σ', r', hφ0.add_const N, ?_, hlim', ?_, ?_⟩
  · intro n i
    exact hQ' n i
  · intro n
    simpa [a', b', X'] using hR'canon n
  · intro n
    simpa [X'] using hshape'_eq n

end bridge

end Sphere.Work.M815
