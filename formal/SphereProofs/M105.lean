import SphereTasks.Part1A

namespace Sphere.Proofs
open Sphere
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M105Work

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma ext_fin3 {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext ⟨d, hd⟩
  match d with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private def e3 : E := xyz 0 0 1

private lemma e3_norm : ‖e3‖ = 1 := by
  have hinner : ⟪e3, e3⟫ = 1 := by
    simp only [e3, xyz, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  rw [real_inner_self_eq_norm_sq] at hinner
  nlinarith [norm_nonneg e3]

private lemma turn_pi_eq_halfTurn : (turn Real.pi 1 1 : E → E) = halfTurn e3 := by
  funext p
  ext k
  fin_cases k
  · simp [turn, halfTurn, xyz, e3, inner_fin3, Real.cos_pi, Real.sin_pi]
  · simp [turn, halfTurn, xyz, e3, inner_fin3, Real.cos_pi, Real.sin_pi]
  · simp [turn, halfTurn, xyz, e3, inner_fin3, Real.cos_pi, Real.sin_pi]; ring

private lemma halfTurn_conj (Q : O) (v x : E) :
    Q.symm (halfTurn v (Q x)) = halfTurn (Q.symm v) x := by
  have hinner : ⟪Q x, v⟫ = ⟪x, Q.symm v⟫ := by
    conv_lhs => rw [← Q.apply_symm_apply v]
    rw [Q.inner_map_map]
  simp only [halfTurn, map_sub, map_smul, hinner]
  simp

private lemma turn_zero_id : (turn 0 1 1 : E → E) = id := by
  funext p
  ext k
  fin_cases k <;> simp [turn, xyz]

private lemma halfTurn_inner_self (u x : E) :
    ⟪halfTurn u x, u⟫ = 2 * ⟪x, u⟫ * ⟪u, u⟫ - ⟪x, u⟫ := by
  simp [halfTurn, inner_sub_left, inner_smul_left]

private lemma halfTurn_sq (u : E) (hu : ‖u‖ = 1) (x : E) :
    halfTurn u (halfTurn u x) = x := by
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hinner : ⟪halfTurn u x, u⟫ = ⟪x, u⟫ := by
    rw [halfTurn_inner_self, huu]; ring
  rw [halfTurn]
  rw [hinner]
  rw [halfTurn]
  module

private lemma halfTurn_norm (u : E) (hu : ‖u‖ = 1) (x : E) : ‖halfTurn u x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [halfTurn, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, huu]
  rw [real_inner_comm x u]
  ring

private noncomputable def halfTurnEquiv (u : E) (hu : ‖u‖ = 1) : O :=
  let L : E →ₗ[ℝ] E :=
    { toFun := halfTurn u
      map_add' := by
        intro x y
        have hi : ⟪x + y, u⟫ = ⟪x, u⟫ + ⟪y, u⟫ := by rw [inner_add_left]
        simp only [halfTurn, hi]
        module
      map_smul' := by
        intro c x
        have hi : ⟪c • x, u⟫ = c * ⟪x, u⟫ := by
          rw [inner_smul_left, conj_trivial]
        simp only [halfTurn, hi, RingHom.id_apply]
        have h : 2 * (c * ⟪x, u⟫) = c * (2 * ⟪x, u⟫) := by ring
        rw [h]
        module }
  { toLinearEquiv := LinearEquiv.ofInvolutive L (halfTurn_sq u hu)
    norm_map' := halfTurn_norm u hu }

private lemma halfTurn_equiv_apply (u : E) (hu : ‖u‖ = 1) :
    ((halfTurnEquiv u hu : O) : E → E) = halfTurn u := rfl

private lemma halfTurn_ne_id (u : E) : (halfTurn u : E → E) ≠ id := by
  let w : E := if u 0 = 0 then xyz 1 0 0 else xyz (-(u 1)) (u 0) 0
  have hw_inner : ⟪w, u⟫ = 0 := by
    by_cases h0 : u 0 = 0
    · simp [w, h0, xyz, inner_fin3]
    · simp [w, h0, xyz, inner_fin3]
      ring
  have hw_ne : w ≠ 0 := by
    by_cases h0 : u 0 = 0
    · intro hzero
      have hcoord := congrArg (fun v : E => v 0) hzero
      simp [w, h0, xyz] at hcoord
    · intro hzero
      have hcoord := congrArg (fun v : E => v 1) hzero
      simp [w, h0, xyz] at hcoord
  intro h
  have hw : halfTurn u w = w := by rw [h]; rfl
  have hneg : halfTurn u w = -w := by
    simp [halfTurn, hw_inner]
  have hw_eq : -w = w := hneg.symm.trans hw
  have hpos : 0 < ⟪w, w⟫ := real_inner_self_pos.mpr hw_ne
  have hinner := congrArg (fun v : E => ⟪v, w⟫) hw_eq
  rw [inner_neg_left] at hinner
  linarith


private noncomputable def conjFun (P : O) (g : E → E) : E → E := fun y => P (g (P.symm y))

private lemma conjFun_conjFun_symm (P : O) (g : E → E) :
    conjFun P (conjFun P.symm g) = g := by
  funext x
  simp [conjFun]

private lemma conjFun_symm_conjFun (P : O) (g : E → E) :
    conjFun P.symm (conjFun P g) = g := by
  funext x
  simp [conjFun]

private lemma conjFun_injective (P : O) : Function.Injective (conjFun P) := by
  intro g1 g2 h
  have h' := congrArg (conjFun P.symm) h
  simpa [conjFun_symm_conjFun] using h' 

private lemma conjFun_involution {P : O} {g : E → E} (hg : ∀ x, g (g x) = x) :
    ∀ x, conjFun P g (conjFun P g x) = x := by
  intro x
  simp only [conjFun]
  rw [P.symm_apply_apply, hg, P.apply_symm_apply]

private lemma conjFun_comp (Q Q' : O) (g : E → E) :
    conjFun Q' g = conjFun (Q.symm.trans Q') (conjFun Q g) := by
  funext y
  simp [conjFun]

private lemma range_comp (Q : O) (X : Points n) :
    Set.range (fun i => Q (X i)) = Q '' Set.range X := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨X i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

private lemma preserves_conj_down {n : ℕ} (Q : O) {X : Points n} (g : E → E)
    (hg : Preserves (fun i => Q (X i)) g) :
    Preserves X (fun x => Q.symm (g (Q x))) := by
  have hY : Set.range (fun i => Q (X i)) = Q '' Set.range X := range_comp Q X
  have hR' : g '' (Q '' Set.range X) = Q '' Set.range X := by
    simpa [Preserves, hY] using hg
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change Q.symm (g (Q x)) ∈ Set.range X
    have hmem : g (Q x) ∈ Q '' Set.range X := by
      rw [← hR']
      exact ⟨Q x, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, hy, hgy⟩ := hmem
    have heq : Q.symm (g (Q x)) = y := by
      rw [← hgy, Q.symm_apply_apply]
    rw [heq]
    exact hy
  · intro hz
    have hmem : Q z ∈ Q '' Set.range X := ⟨z, hz, rfl⟩
    rw [← hR'] at hmem
    obtain ⟨w, hw, hgw⟩ := hmem
    obtain ⟨y, hy, rfl⟩ := hw
    refine ⟨y, hy, ?_⟩
    change Q.symm (g (Q y)) = z
    rw [hgw, Q.symm_apply_apply]

private lemma preserves_conj_up {n : ℕ} (Q : O) {X : Points n} (U : O)
    (hU : Preserves X (U : E → E)) :
    Preserves (fun i => Q (X i)) (fun y => Q (U (Q.symm y))) := by
  have hY : Set.range (fun i => Q (X i)) = Q '' Set.range X := range_comp Q X
  have hX : (U : E → E) '' Set.range X = Set.range X := by simpa [Preserves] using hU
  rw [Preserves, hY]
  ext z
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    simp only [Q.symm_apply_apply]
    refine ⟨U x, ?_, rfl⟩
    rw [← hX]
    exact ⟨x, hx, rfl⟩
  · intro hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hxpre : U.symm x ∈ Set.range X := by
      have hmem : x ∈ (U : E → E) '' Set.range X := by
        rw [hX]
        exact hx
      obtain ⟨a, ha, hUa⟩ := hmem
      have : a = U.symm x := by
        rw [← hUa, U.symm_apply_apply]
      rwa [this] at ha
    refine ⟨Q (U.symm x), ⟨U.symm x, hxpre, rfl⟩, ?_⟩
    simp only [Q.symm_apply_apply, U.apply_symm_apply]

private lemma conjFun_mem_fullGroup_down {n : ℕ} (Q : O) {X : Points n} {g : E → E}
    (hg : g ∈ FullGroup (fun i => Q (X i))) :
    conjFun Q.symm g ∈ FullGroup X := by
  obtain ⟨⟨R, hR⟩, hRpres⟩ := hg
  have hRpres' : Preserves (fun i => Q (X i)) (R : E → E) := by
    simpa [hR] using hRpres
  let V : O := Q.trans (R.trans Q.symm)
  have hVfun : (V : E → E) = conjFun Q.symm g := by
    funext x
    change Q.symm (R (Q x)) = Q.symm (g (Q x))
    rw [hR]
  have hVpres : Preserves X (V : E → E) := by
    have hVeq : (V : E → E) = fun x => Q.symm (R (Q x)) := by
      funext x
      rfl
    rw [hVeq]
    exact preserves_conj_down (X := X) Q (R : E → E) hRpres'
  refine ⟨⟨V, hVfun⟩, ?_⟩
  rw [← hVfun]
  exact hVpres

private lemma conjFun_mem_fullGroup_up {n : ℕ} (Q : O) {X : Points n} {g : E → E}
    (hg : g ∈ FullGroup X) :
    conjFun Q g ∈ FullGroup (fun i => Q (X i)) := by
  obtain ⟨⟨R, hR⟩, hRpres⟩ := hg
  have hRpres' : Preserves X (R : E → E) := by
    simpa [hR] using hRpres
  let H : O := Q.symm.trans (R.trans Q)
  have hHfun : (H : E → E) = conjFun Q g := by
    funext y
    change Q (R (Q.symm y)) = Q (g (Q.symm y))
    rw [hR]
  have hHpres : Preserves (fun i => Q (X i)) (H : E → E) := by
    have hHeq : (H : E → E) = fun y => Q (R (Q.symm y)) := by
      funext y
      rfl
    rw [hHeq]
    exact preserves_conj_up (X := X) Q R hRpres'
  refine ⟨⟨H, hHfun⟩, ?_⟩
  rw [← hHfun]
  exact hHpres

private lemma fullGroup_conj_eq {n : ℕ} (Q : O) (X : Points n) :
    FullGroup (fun i => Q (X i)) = conjFun Q '' FullGroup X := by
  ext g
  constructor
  · intro hg
    refine ⟨conjFun Q.symm g, ?_, ?_⟩
    · exact conjFun_mem_fullGroup_down Q hg
    · exact conjFun_conjFun_symm Q g
  · rintro ⟨h, hh, rfl⟩
    exact conjFun_mem_fullGroup_up Q hh

private lemma conjFun_image_eq {n : ℕ} (Q Q' : O) (X : Points n) :
    FullGroup (fun i => Q' (X i)) =
      conjFun (Q.symm.trans Q') '' FullGroup (fun i => Q (X i)) := by
  rw [fullGroup_conj_eq Q' X, fullGroup_conj_eq Q X]
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨conjFun Q h, ⟨h, hh, rfl⟩, ?_⟩
    rw [conjFun_comp Q Q' h]
  · rintro ⟨c, ⟨h, hh, rfl⟩, rfl⟩
    refine ⟨h, hh, ?_⟩
    rw [← conjFun_comp Q Q' h]


private def e1 : E := xyz 1 0 0
private def e2 : E := xyz 0 1 0

private lemma e1_ne_neg : e1 ≠ -e1 := by
  intro h
  have hcoord := congrArg (fun v : E => v 0) h
  simp [e1, xyz] at hcoord
  norm_num at hcoord

private lemma e2_ne_neg : e2 ≠ -e2 := by
  intro h
  have hcoord := congrArg (fun v : E => v 1) h
  simp [e2, xyz] at hcoord
  norm_num at hcoord

private lemma T_apply_e1 : turn Real.pi 1 1 e1 = -e1 := by
  ext k
  fin_cases k <;> simp [turn, xyz, e1, Real.cos_pi, Real.sin_pi]

private lemma T_ne_id : (turn Real.pi 1 1 : E → E) ≠ id := by
  intro h
  have h1 : turn Real.pi 1 1 e1 = e1 := by rw [h]; rfl
  have h2 : turn Real.pi 1 1 e1 = -e1 := T_apply_e1
  exact e1_ne_neg (h1.symm.trans h2)

private lemma turn90_apply_e1 : turn (Real.pi / 2) 1 (-1) e1 = e2 := by
  ext k
  fin_cases k <;> simp [turn, xyz, e1, e2, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma turn90_apply_e2 : turn (Real.pi / 2) 1 (-1) e2 = -e1 := by
  ext k
  fin_cases k <;> simp [turn, xyz, e1, e2, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma turn90p_apply_e1 : turn (Real.pi / 2) 1 1 e1 = e2 := by
  ext k
  fin_cases k <;> simp [turn, xyz, e1, e2, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma turn90p_apply_e2 : turn (Real.pi / 2) 1 1 e2 = -e1 := by
  ext k
  fin_cases k <;> simp [turn, xyz, e1, e2, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma T_mem_D4d : (turn Real.pi 1 1 : E → E) ∈ D4d := by
  refine ⟨(4 : Fin 8), 1, Or.inl rfl, ?_⟩
  have hang : ((4 : Fin 8).val : ℝ) * (Real.pi / 4) = Real.pi := by norm_num; ring
  have hpow : (-1 : ℝ) ^ (4 : Fin 8).val = 1 := by norm_num
  rw [hang, hpow]

private lemma T_mem_D2d : (turn Real.pi 1 1 : E → E) ∈ D2d := by
  refine ⟨(2 : Fin 4), 1, Or.inl rfl, ?_⟩
  have hang : ((2 : Fin 4).val : ℝ) * (Real.pi / 2) = Real.pi := by norm_num; ring
  have hpow : (-1 : ℝ) ^ (2 : Fin 4).val = 1 := by norm_num
  rw [hang, hpow]

private lemma T_mem_C2v : (turn Real.pi 1 1 : E → E) ∈ C2v := by
  refine ⟨(1 : Fin 2), 1, Or.inl rfl, ?_⟩
  have hang : ((1 : Fin 2).val : ℝ) * Real.pi = Real.pi := by norm_num
  rw [hang]

private lemma T_mem_C2 : (turn Real.pi 1 1 : E → E) ∈ C2 := by
  refine ⟨(1 : Fin 2), ?_⟩
  have hang : ((1 : Fin 2).val : ℝ) * Real.pi = Real.pi := by norm_num
  rw [hang]

private lemma T_mem_D2 : (turn Real.pi 1 1 : E → E) ∈ D2 := by
  refine ⟨(1 : Fin 2), 1, Or.inl rfl, ?_⟩
  have hang : ((1 : Fin 2).val : ℝ) * Real.pi = Real.pi := by norm_num
  rw [hang]

private lemma C2v_involution {g : E → E} (hg : g ∈ C2v) : ∀ x, g (g x) = x := by
  rcases hg with ⟨j, s, hs, rfl⟩
  fin_cases j <;> rcases hs with rfl | rfl <;>
    intro x <;> ext k <;> fin_cases k <;>
    simp [turn, xyz, Real.cos_pi, Real.sin_pi]

private lemma C2v_fixes_e3 {g : E → E} (hg : g ∈ C2v) : g e3 = e3 := by
  rcases hg with ⟨j, s, hs, rfl⟩
  ext k
  fin_cases k <;> simp [turn, xyz, e3]

private lemma D2_common_fixed_zero : ∀ x : E, (∀ g ∈ D2, g x = x) → x = 0 := by
  intro x hx
  have h1 : turn Real.pi 1 1 x = x := by
    apply hx
    refine ⟨(1 : Fin 2), 1, Or.inl rfl, ?_⟩
    norm_num
  have h2 : turn Real.pi (-1) (-1) x = x := by
    apply hx
    refine ⟨(1 : Fin 2), -1, Or.inr rfl, ?_⟩
    norm_num
  have hx0 : x 0 = 0 := by
    have hc := congrArg (fun v : E => v 0) h1
    simp [turn, xyz, Real.cos_pi, Real.sin_pi] at hc
    linarith
  have hx1 : x 1 = 0 := by
    have hc := congrArg (fun v : E => v 1) h1
    simp [turn, xyz, Real.cos_pi, Real.sin_pi] at hc
    linarith
  have hx2 : x 2 = 0 := by
    have hc := congrArg (fun v : E => v 2) h2
    simp [turn, xyz, Real.cos_pi, Real.sin_pi] at hc
    linarith
  ext k
  fin_cases k <;> simp [hx0, hx1, hx2]

private lemma C2_subset : C2 ⊆ ({id, (turn Real.pi 1 1 : E → E)} : Set (E → E)) := by
  rintro g ⟨j, rfl⟩
  fin_cases j
  · left
    simpa using turn_zero_id
  · right
    rw [Set.mem_singleton_iff]
    congr 1
    norm_num


private noncomputable def r0 : E → E := turn 0 (-1) 1
private noncomputable def r1 : E → E := turn Real.pi (-1) 1

private lemma turn0m_apply_e1 : r0 e1 = e1 := by
  ext k
  fin_cases k <;> simp [r0, turn, xyz, e1]

private lemma turn0m_apply_e2 : r0 e2 = -e2 := by
  ext k
  fin_cases k <;> simp [r0, turn, xyz, e2]

private lemma id_mem_C2v : (id : E → E) ∈ C2v := by
  refine ⟨(0 : Fin 2), 1, Or.inl rfl, ?_⟩
  simpa using turn_zero_id.symm

private lemma r0_mem_C2v : r0 ∈ C2v := by
  refine ⟨(0 : Fin 2), -1, Or.inr rfl, ?_⟩
  norm_num [r0]

private lemma C2v_subset_four : C2v ⊆ ({id, r0, (turn Real.pi 1 1 : E → E), r1} : Set (E → E)) := by
  rintro g ⟨j, s, hs, rfl⟩
  fin_cases j <;> rcases hs with rfl | rfl
  · left
    simpa using turn_zero_id
  · right; left
    norm_num [r0]
  · right; right; left
    congr 1
    norm_num
  · right; right; right
    rw [Set.mem_singleton_iff]
    congr 1
    norm_num

private lemma id_ne_r0 : (id : E → E) ≠ r0 := by
  intro h
  have h1 : r0 e2 = e2 := by rw [← h]; rfl
  have h2 : r0 e2 = -e2 := turn0m_apply_e2
  exact e2_ne_neg (h1.symm.trans h2)

private lemma r0_ne_T : r0 ≠ (turn Real.pi 1 1 : E → E) := by
  intro h
  have h1 : r0 e1 = e1 := turn0m_apply_e1
  have h2 : r0 e1 = -e1 := by rw [h]; exact T_apply_e1
  exact e1_ne_neg (h1.symm.trans h2)

private lemma C2v_ge_three : 3 ≤ C2v.ncard := by
  have hfin : C2v.Finite := (Set.toFinite _).subset C2v_subset_four
  have hsub : ({id, r0, (turn Real.pi 1 1 : E → E)} : Set (E → E)) ⊆ C2v := by
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact id_mem_C2v
    · exact r0_mem_C2v
    · exact T_mem_C2v
  have hnot : (id : E → E) ∉ ({r0, (turn Real.pi 1 1 : E → E)} : Set (E → E)) := by
    simp [id_ne_r0, Ne.symm T_ne_id]
  have h3 : ({id, r0, (turn Real.pi 1 1 : E → E)} : Set (E → E)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hnot, Set.ncard_pair r0_ne_T]
  have hle := Set.ncard_le_ncard hsub (t := C2v) hfin
  rwa [h3] at hle

private lemma C2_ncard_le_two : C2.ncard ≤ 2 := by
  have hsub : C2 ⊆ ({id, (turn Real.pi 1 1 : E → E)} : Set (E → E)) := C2_subset
  have hfin : C2.Finite := (Set.toFinite _).subset hsub
  have hle := Set.ncard_le_ncard hsub (t := ({id, (turn Real.pi 1 1 : E → E)} : Set (E → E))) (Set.toFinite _)
  rwa [Set.ncard_pair (Ne.symm T_ne_id)] at hle

private lemma D4d_witness_mem : turn (Real.pi / 2) 1 1 ∈ D4d := by
  refine ⟨(2 : Fin 8), 1, Or.inl rfl, ?_⟩
  have hval : ((2 : Fin 8).val : ℝ) = 2 := by norm_num
  have hang : ((2 : Fin 8).val : ℝ) * (Real.pi / 4) = Real.pi / 2 := by rw [hval]; ring
  have hpow : (-1 : ℝ) ^ (2 : Fin 8).val = 1 := by norm_num
  rw [hang, hpow]

private lemma D2d_witness_mem : turn (Real.pi / 2) 1 (-1) ∈ D2d := by
  refine ⟨(1 : Fin 4), 1, Or.inl rfl, ?_⟩
  have hval : ((1 : Fin 4).val : ℝ) = 1 := by norm_num
  have hang : ((1 : Fin 4).val : ℝ) * (Real.pi / 2) = Real.pi / 2 := by rw [hval]; ring
  have hpow : (-1 : ℝ) ^ (1 : Fin 4).val = -1 := by norm_num
  rw [hang, hpow]

private lemma D4d_witness_not_involution :
    ∃ g ∈ D4d, ¬ (∀ x, g (g x) = x) := by
  refine ⟨turn (Real.pi / 2) 1 1, D4d_witness_mem, ?_⟩
  intro h
  have hcalc : turn (Real.pi / 2) 1 1 (turn (Real.pi / 2) 1 1 e1) = -e1 := by
    rw [turn90p_apply_e1, turn90p_apply_e2]
  have h1 := h e1
  rw [hcalc] at h1
  exact e1_ne_neg h1.symm

private lemma D2d_witness_not_involution :
    ∃ g ∈ D2d, ¬ (∀ x, g (g x) = x) := by
  refine ⟨turn (Real.pi / 2) 1 (-1), D2d_witness_mem, ?_⟩
  intro h
  have hcalc : turn (Real.pi / 2) 1 (-1) (turn (Real.pi / 2) 1 (-1) e1) = -e1 := by
    rw [turn90_apply_e1, turn90_apply_e2]
  have h1 := h e1
  rw [hcalc] at h1
  exact e1_ne_neg h1.symm


private lemma conjFun_id (P : O) : conjFun P (id : E → E) = id := by
  funext x
  simp [conjFun]

private lemma hasHalfTurn_of_group {X : Points 8} {Q : O} {G : Set (E → E)}
    (hQ : FullGroup (fun i => Q (X i)) = G)
    (hT : (turn Real.pi 1 1 : E → E) ∈ G) : HasHalfTurn X := by
  have hmem : (turn Real.pi 1 1 : E → E) ∈ FullGroup (fun i => Q (X i)) := by
    rw [hQ]
    exact hT
  let u : E := Q.symm e3
  refine ⟨u, ?_, ?_⟩
  · change ‖Q.symm e3‖ = 1
    rw [Q.symm.norm_map]
    exact e3_norm
  · have hconj : conjFun Q.symm (turn Real.pi 1 1) ∈ FullGroup X :=
      conjFun_mem_fullGroup_down Q hmem
    have hfun : conjFun Q.symm (turn Real.pi 1 1) = halfTurn u := by
      funext x
      change Q.symm (turn Real.pi 1 1 (Q x)) = halfTurn u x
      rw [turn_pi_eq_halfTurn, halfTurn_conj]
    rw [← hfun]
    exact hconj.2

private lemma no_involution_branch {n : ℕ} {X : Points n} {Q Q' : O} {G : Set (E → E)}
    (hQ : FullGroup (fun i => Q (X i)) = C2v)
    (hQ' : FullGroup (fun i => Q' (X i)) = G)
    (hwit : ∃ g ∈ G, ¬ (∀ x, g (g x) = x)) : False := by
  let P : O := Q.symm.trans Q'
  have hG_eq : G = conjFun P '' C2v := by
    rw [← hQ']
    have h := conjFun_image_eq Q Q' X
    rw [hQ] at h
    exact h
  obtain ⟨h, hhG, hnot⟩ := hwit
  have hh : h ∈ conjFun P '' C2v := by rwa [← hG_eq]
  obtain ⟨c, hc, rfl⟩ := hh
  exact hnot (conjFun_involution (C2v_involution hc))

private lemma no_common_fixed_branch {n : ℕ} {X : Points n} {Q Q' : O} {G : Set (E → E)}
    (hQ : FullGroup (fun i => Q (X i)) = C2v)
    (hQ' : FullGroup (fun i => Q' (X i)) = G)
    (hGno : ∀ x, (∀ g ∈ G, g x = x) → x = 0) : False := by
  let P : O := Q.symm.trans Q'
  have hG_eq : G = conjFun P '' C2v := by
    rw [← hQ']
    have h := conjFun_image_eq Q Q' X
    rw [hQ] at h
    exact h
  have hPe3_ne : P e3 ≠ 0 := by
    intro hzero
    have hnorm : ‖P e3‖ = 1 := by
      rw [P.norm_map]
      exact e3_norm
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hfix : ∀ g ∈ G, g (P e3) = P e3 := by
    intro g hg
    have hg' : g ∈ conjFun P '' C2v := by rwa [← hG_eq]
    obtain ⟨c, hc, rfl⟩ := hg'
    change conjFun P c (P e3) = P e3
    simp only [conjFun]
    rw [P.symm_apply_apply, C2v_fixes_e3 hc]
  have hzero : P e3 = 0 := hGno (P e3) hfix
  exact hPe3_ne hzero

private lemma no_card_branch {n : ℕ} {X : Points n} {Q Q' : O} {G : Set (E → E)}
    (hQ : FullGroup (fun i => Q (X i)) = C2v)
    (hQ' : FullGroup (fun i => Q' (X i)) = G)
    (hG : G = C2) : False := by
  let P : O := Q.symm.trans Q'
  have hG_eq : G = conjFun P '' C2v := by
    rw [← hQ']
    have h := conjFun_image_eq Q Q' X
    rw [hQ] at h
    exact h
  have hcard : C2.ncard = C2v.ncard := by
    rw [← hG, hG_eq]
    exact Set.ncard_image_of_injective _ (conjFun_injective P)
  have hle := C2_ncard_le_two
  have hge := C2v_ge_three
  omega


end M105Work

open M105Work

theorem verifiedM105 (hM102 : M102) : M105 := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _hconf hEight
    rcases hEight with h | h | h | h | h
    · rcases h with ⟨⟨Q, hQ⟩, _⟩
      exact hasHalfTurn_of_group hQ T_mem_D4d
    · rcases h with ⟨⟨Q, hQ⟩, _⟩
      exact hasHalfTurn_of_group hQ T_mem_D2
    · rcases h with ⟨⟨Q, hQ⟩, _⟩
      exact hasHalfTurn_of_group hQ T_mem_C2v
    · rcases h with ⟨⟨Q, hQ⟩, _⟩
      exact hasHalfTurn_of_group hQ T_mem_C2
    · rcases h with ⟨⟨Q, hQ⟩, _⟩
      exact hasHalfTurn_of_group hQ T_mem_D2d
  · intro X _hconf hHalf
    rcases hHalf with ⟨u, hu, hpres⟩
    have hmem : halfTurn u ∈ FullGroup X := by
      refine ⟨⟨halfTurnEquiv u hu, ?_⟩, hpres⟩
      exact halfTurn_equiv_apply u hu
    intro htriv
    change FullGroup X = {id} at htriv
    rw [htriv] at hmem
    have hEq : (halfTurn u : E → E) = id := by simpa using hmem
    exact halfTurn_ne_id u hEq
  · intro X _hconf hFull
    rcases hFull with ⟨Q, hQ⟩
    constructor
    · intro htriv
      change FullGroup X = {id} at htriv
      have hTmem : (turn Real.pi 1 1 : E → E) ∈ FullGroup (fun i => Q (X i)) := by
        rw [hQ]
        exact T_mem_C2v
      have hconj : conjFun Q.symm (turn Real.pi 1 1) ∈ FullGroup X :=
        conjFun_mem_fullGroup_down Q hTmem
      rw [htriv] at hconj
      have hid : conjFun Q.symm (turn Real.pi 1 1) = id := by simpa using hconj
      have hTid : (turn Real.pi 1 1 : E → E) = id := by
        have := congrArg (conjFun Q) hid
        simpa [conjFun_conjFun_symm, conjFun_id] using this
      exact T_ne_id hTid
    · intro hEight
      have hRow : HasType X C2v [4,2,2] := by
        rcases hEight with hD4d | hD2 | hC2v | hC2 | hD2d
        · rcases hD4d with ⟨⟨Q', hQ'⟩, _⟩
          exact (no_involution_branch hQ hQ' D4d_witness_not_involution).elim
        · rcases hD2 with ⟨⟨Q', hQ'⟩, _⟩
          exact (no_common_fixed_branch hQ hQ' D2_common_fixed_zero).elim
        · exact hC2v
        · rcases hC2 with ⟨⟨Q', hQ'⟩, _⟩
          exact (no_card_branch hQ hQ' rfl).elim
        · rcases hD2d with ⟨⟨Q', hQ'⟩, _⟩
          exact (no_involution_branch hQ hQ' D2d_witness_not_involution).elim
      exact hRow.2

end Sphere.Proofs
