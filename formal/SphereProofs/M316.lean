import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M316Work

private noncomputable def sphRefl (u : E) : O := ((ℝ ∙ u)ᗮ).reflection

private lemma sphRefl_apply (u : E) (hu : ‖u‖ = 1) (x : E) :
    (sphRefl u : E → E) x = reflection u x := by
  unfold sphRefl
  rw [Submodule.reflection_apply, Submodule.starProjection_orthogonal]
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    Submodule.starProjection_singleton, reflection]
  have hnorm : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
  have hcomm : ⟪u, x⟫ = ⟪x, u⟫ := real_inner_comm x u
  simp only [hnorm, hcomm]
  module

private lemma sphRefl_det (u : E) (hu : u ≠ 0) :
    LinearMap.det (sphRefl u).toLinearEquiv.toLinearMap = -1 := by
  unfold sphRefl
  rw [Submodule.det_reflection]
  have hfin : Module.finrank ℝ (((ℝ ∙ u)ᗮ)ᗮ) = 1 := by
    rw [Submodule.orthogonal_orthogonal]
    exact finrank_span_singleton hu
  rw [hfin, pow_one]

private lemma sphRefl_self (u : E) (x : E) :
    (sphRefl u : E → E) ((sphRefl u : E → E) x) = x := by
  unfold sphRefl
  exact Submodule.reflection_reflection ((ℝ ∙ u)ᗮ) x

private lemma exists_reflection_of_det_neg_one (R : O)
    (hRdet : LinearMap.det R.toLinearEquiv.toLinearMap = -1)
    (x : E) (hxnorm : ‖x‖ = 1) (hRx : R x = x) :
    ∃ u : E, ‖u‖ = 1 ∧ R = sphRefl u := by
  have hnot : ¬ ∀ y : E, ⟪y, x⟫ = 0 → R y = y := by
    intro hfix
    have hRid : R = 1 := by
      apply LinearIsometryEquiv.ext
      intro v
      have hvc : ⟪v - ⟪v, x⟫ • x, x⟫ = 0 := by
        simp [inner_sub_left, inner_smul_left, hxnorm]
      have hw := hfix (v - ⟪v, x⟫ • x) hvc
      have hdecomp : v = ⟪v, x⟫ • x + (v - ⟪v, x⟫ • x) := by module
      calc R v = R (⟪v, x⟫ • x + (v - ⟪v, x⟫ • x)) := congrArg R hdecomp
        _ = ⟪v, x⟫ • R x + R (v - ⟪v, x⟫ • x) := by rw [map_add, map_smul]
        _ = ⟪v, x⟫ • x + (v - ⟪v, x⟫ • x) := by rw [hRx, hw]
        _ = v := by module
    have hdetid : LinearMap.det R.toLinearEquiv.toLinearMap = 1 := by
      rw [hRid, LinearIsometryEquiv.one_def]
      exact LinearMap.det_id
    rw [hRdet] at hdetid
    norm_num at hdetid
  push Not at hnot
  obtain ⟨y, hyx, hRy⟩ := hnot
  let z : E := R y
  let w : E := z - y
  have hw_ne : w ≠ 0 := by
    intro h
    apply hRy
    exact sub_eq_zero.mp h
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : E := (1 / ‖w‖) • w
  have hu : ‖u‖ = 1 := by
    rw [show u = (1 / ‖w‖) • w from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hw_pos)]
    field_simp [hw_pos.ne']
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  have hz_norm : ‖z‖ = ‖y‖ := by
    simp [z]
  have hzx : ⟪z, x⟫ = 0 := by
    calc ⟪z, x⟫ = ⟪R y, R x⟫ := by rw [hRx]
      _ = ⟪y, x⟫ := R.inner_map_map y x
      _ = 0 := hyx
  have hwx : ⟪w, x⟫ = 0 := by
    simp [w, inner_sub_left, hzx, hyx]
  have hux : ⟪u, x⟫ = 0 := by
    simp [u, inner_smul_left, hwx]
  have hx_u : ⟪x, u⟫ = 0 := by
    rw [real_inner_comm]; exact hux
  let S : O := sphRefl u
  have hSx : S x = x := by
    change (sphRefl u : E → E) x = x
    rw [sphRefl_apply u hu x, reflection]
    simp [hx_u]
  have hSy : S y = z := by
    change (sphRefl u : E → E) y = z
    rw [sphRefl_apply u hu y, reflection]
    -- direct scalar calculation
    have hw_sq : ‖w‖ ^ 2 = 2 * (‖y‖ ^ 2 - ⟪y, z⟫) := by
      have hsym : ⟪z, y⟫ = ⟪y, z⟫ := real_inner_comm y z
      simp only [w, norm_sub_sq_real, hz_norm, hsym]
      ring
    have hyw : ⟪y, w⟫ = ⟪y, z⟫ - ‖y‖ ^ 2 := by
      simp [w, inner_sub_right]
    have hinner : ⟪y, u⟫ = (1 / ‖w‖) * (⟪y, z⟫ - ‖y‖ ^ 2) := by
      simp [u, inner_smul_right, hyw]
    have hd : ⟪y, z⟫ - ‖y‖ ^ 2 = -(‖w‖ ^ 2) / 2 := by linarith [hw_sq]
    have hinner' : ⟪y, u⟫ = -‖w‖ / 2 := by
      rw [hinner, hd]
      field_simp [hw_pos.ne']
    have hcoef : 2 * ⟪y, u⟫ = -‖w‖ := by
      rw [hinner']
      field_simp [hw_pos.ne']
    have hscalar : (2 * ⟪y, u⟫) • u = -w := by
      rw [hcoef]
      change (-‖w‖) • ((1 / ‖w‖) • w) = -w
      rw [smul_smul]
      field_simp [hw_pos.ne']
      simp
    rw [hscalar]
    simp [w]
  -- T = R.trans S = S ∘ R
  let T : O := R.trans S
  have hTx : T x = x := by simp [T, hRx, hSx]
  have hTy : T y = y := by
    change S z = y
    rw [← hSy]
    exact sphRefl_self u y
  have hTdet : LinearMap.det T.toLinearEquiv.toLinearMap = 1 := by
    have hcomp : T.toLinearEquiv.toLinearMap =
        (S.toLinearEquiv.toLinearMap).comp (R.toLinearEquiv.toLinearMap) := by
      ext v
      rfl
    rw [hcomp, LinearMap.det_comp, sphRefl_det u hu_ne, hRdet]
    norm_num
  -- show T = 1 via reflections_generate_dim_aux
  have hxy_orth : ⟪x, y⟫ = 0 := by
    rw [real_inner_comm]; exact hyx
  have hli : LinearIndependent ℝ ![x, y] := by
    rw [linearIndependent_fin2]
    constructor
    · intro hy0
      apply hRy
      have hy0' : y = 0 := by simpa using hy0
      rw [hy0']
      simp
    · intro a ha
      have ha' : a • y = x := by simpa using ha
      have hinner := congrArg (fun v => ⟪v, x⟫) ha'
      rw [inner_smul_left, conj_trivial, hyx, mul_zero] at hinner
      rw [real_inner_self_eq_norm_sq, hxnorm] at hinner
      norm_num at hinner
  let W := (ContinuousLinearMap.id ℝ E - (T : E →L[ℝ] E)).ker
  have hxW : x ∈ W := by
    change (ContinuousLinearMap.id ℝ E - (T : E →L[ℝ] E)) x = 0
    simp [hTx]
  have hyW : y ∈ W := by
    change (ContinuousLinearMap.id ℝ E - (T : E →L[ℝ] E)) y = 0
    simp [hTy]
  have hspan_le : Submodule.span ℝ (Set.range ![x, y]) ≤ W := by
    rw [Submodule.span_le]
    rintro v ⟨i, rfl⟩
    fin_cases i
    · exact hxW
    · exact hyW
  have hfinP : Module.finrank ℝ (Submodule.span ℝ (Set.range ![x, y])) = 2 := by
    rw [finrank_span_eq_card hli]
    simp
  have hfinW : 2 ≤ Module.finrank ℝ W := by
    calc 2 = Module.finrank ℝ (Submodule.span ℝ (Set.range ![x, y])) := hfinP.symm
      _ ≤ Module.finrank ℝ W := Submodule.finrank_mono hspan_le
  have hcodim : Module.finrank ℝ Wᗮ ≤ 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    have hE : Module.finrank ℝ E = 3 := by
      simp [E]
    omega
  obtain ⟨l, hl, hTprod⟩ := LinearIsometryEquiv.reflections_generate_dim_aux T hcodim
  have hTone : T = 1 := by
    have hl0 : l = [] ∨ ∃ v, l = [v] := by
      cases l with
      | nil => exact Or.inl rfl
      | cons v t =>
        cases t with
        | nil => exact Or.inr ⟨v, rfl⟩
        | cons w t => simp at hl
    rcases hl0 with rfl | ⟨v, rfl⟩
    · simpa using hTprod
    · -- singleton list
      have hTv : T = ((ℝ ∙ v)ᗮ).reflection := by simpa using hTprod
      by_cases hv : v = 0
      · subst hv
        have hzero_refl : ((ℝ ∙ (0 : E))ᗮ).reflection = 1 := by
          apply LinearIsometryEquiv.ext
          intro x
          rw [Submodule.reflection_apply]
          change (2 : ℕ) • (((ℝ ∙ (0 : E))ᗮ).starProjection x) - x = x
          have h0 : (ℝ ∙ (0 : E)).starProjection x = 0 := by
            rw [Submodule.starProjection_singleton]
            simp
          have hstar : ((ℝ ∙ (0 : E))ᗮ).starProjection x = x := by
            rw [Submodule.starProjection_orthogonal]
            simp
          rw [hstar, two_nsmul]
          module
        rw [hTv, hzero_refl]
      · exfalso
        have hdetrefl : LinearMap.det (((ℝ ∙ v)ᗮ).reflection.toLinearEquiv.toLinearMap) = -1 := by
          rw [Submodule.det_reflection]
          have hfin : Module.finrank ℝ (((ℝ ∙ v)ᗮ)ᗮ) = 1 := by
            rw [Submodule.orthogonal_orthogonal]
            exact finrank_span_singleton hv
          rw [hfin, pow_one]
        have : LinearMap.det T.toLinearEquiv.toLinearMap = -1 := by
          rw [hTv]
          exact hdetrefl
        linarith
  have hRS : R = S := by
    apply LinearIsometryEquiv.ext
    intro v
    have hTv : T v = v := by
      rw [hTone]; rfl
    change (sphRefl u : E → E) (R v) = v at hTv
    calc R v = (sphRefl u : E → E) ((sphRefl u : E → E) (R v)) := by
          rw [sphRefl_self]
      _ = (sphRefl u : E → E) v := by rw [hTv]
  exact ⟨u, hu, by simpa [S] using hRS⟩


private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x.ofLp a * y.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma reflection_inner_self (u x : E) :
    ⟪reflection u x, u⟫ = ⟪x, u⟫ - 2 * ⟪x, u⟫ * ⟪u, u⟫ := by
  simp [reflection, inner_sub_left, inner_smul_left]

private lemma reflection_sq (u : E) (hu : ‖u‖ = 1) (x : E) :
    reflection u (reflection u x) = x := by
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hinner : ⟪reflection u x, u⟫ = -⟪x, u⟫ := by
    rw [reflection_inner_self, huu]; ring
  rw [reflection, hinner, reflection]
  module

private lemma reflection_fixed_iff (u x : E) (hu : ‖u‖ = 1) :
    reflection u x = x ↔ ⟪x, u⟫ = 0 := by
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  constructor
  · intro h
    have hinner := congrArg (fun y => ⟪y, u⟫) h
    rw [reflection_inner_self] at hinner
    rw [huu] at hinner
    linarith
  · intro h
    simp [reflection, h]

private lemma fixed_eq_image_indices {n : ℕ} (X : Points n) (u : E) :
    fixed X u = X '' {i : Fin n | reflection u (X i) = X i} := by
  ext x
  constructor
  · rintro ⟨⟨i, rfl⟩, hfix⟩
    exact ⟨i, hfix, rfl⟩
  · rintro ⟨i, hfix, rfl⟩
    exact ⟨⟨i, rfl⟩, hfix⟩

private lemma index_set_ncard (n : ℕ) (p : Fin n → Prop) [DecidablePred p] :
    ({i : Fin n | p i} : Set (Fin n)).ncard = (Finset.univ.filter p).card := by
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext i
  simp

private lemma fixed_ncard_eq_filter {n : ℕ} (X : Points n) (hinj : Function.Injective X)
    (u : E) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i, reflection u (X i) = X i ↔ p i) :
    (fixed X u).ncard = (Finset.univ.filter p).card := by
  rw [fixed_eq_image_indices X u, Set.ncard_image_of_injective _ hinj]
  have hset : ({i : Fin n | reflection u (X i) = X i} : Set (Fin n)) = {i | p i} := by
    ext i; exact hp i
  rw [hset, index_set_ncard]


private lemma hu_sq (u : E) (hu : ‖u‖ = 1) : ∑ a : Fin 3, u.ofLp a ^ 2 = 1 := by
  have h2 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3] at h2
  calc ∑ a : Fin 3, u.ofLp a ^ 2 = ∑ a : Fin 3, u.ofLp a * u.ofLp a :=
        Finset.sum_congr rfl fun a _ => sq _
    _ = 1 := h2

private lemma design_sum_inner_sq (X : Points 7) (hdes : IsDesign2 X) (u : E) (hu : ‖u‖ = 1) :
    ∑ i : Fin 7, ⟪X i, u⟫ ^ 2 = 7 / 3 := by
  rcases hdes with ⟨hcent, hdes2⟩
  have h1 : ∀ i : Fin 7, ⟪X i, u⟫ ^ 2 =
      ∑ a : Fin 3, ∑ b : Fin 3, u.ofLp a * u.ofLp b * ((X i).ofLp a * (X i).ofLp b) := by
    intro i
    rw [inner_eq_sum_fin3, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : (∑ a : Fin 3, ∑ i : Fin 7, ∑ b : Fin 3,
      u.ofLp a * u.ofLp b * ((X i).ofLp a * (X i).ofLp b)) =
      ∑ a : Fin 3, ∑ b : Fin 3, u.ofLp a * u.ofLp b *
        (∑ i : Fin 7, (X i).ofLp a * (X i).ofLp b) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
  rw [h2]
  have h4 : (∑ a : Fin 3, ∑ b : Fin 3,
      u.ofLp a * u.ofLp b * (∑ i : Fin 7, (X i).ofLp a * (X i).ofLp b)) =
      (7 / 3 : ℝ) * ∑ a : Fin 3, u.ofLp a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [hdes2 a a]; ring
    · intro b _ hba; simp [hdes2 a b, hba.symm]
    · simp
  rw [h4, hu_sq u hu, mul_one]

private lemma inner_sq_le_one (X : Points 7) (hunit : UnitPoints X) (u : E) (hu : ‖u‖ = 1)
    (i : Fin 7) : ⟪X i, u⟫ ^ 2 ≤ 1 := by
  have h := abs_real_inner_le_norm (X i) u
  rw [hunit i, hu, mul_one] at h
  exact (sq_le_one_iff_abs_le_one _).mpr h


private lemma perm_of_preserves {n : ℕ} (X : Points n) (hinj : Function.Injective X)
    {f : E → E} (hf_inj : Function.Injective f) (hpres : Preserves X f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f (X i) = X (σ i) := by
  have hmem : ∀ i, ∃ j, X j = f (X i) := by
    intro i
    have : f (X i) ∈ Set.range X := by
      rw [← hpres]
      exact ⟨X i, ⟨i, rfl⟩, rfl⟩
    simpa only [Set.mem_range] using this
  let σ0 : Fin n → Fin n := fun i => Classical.choose (hmem i)
  have hσ0' : ∀ i, X (σ0 i) = f (X i) := fun i => Classical.choose_spec (hmem i)
  have hσ0 : ∀ i, f (X i) = X (σ0 i) := fun i => (hσ0' i).symm
  have hσinj : Function.Injective σ0 := by
    intro i j hij
    apply hinj
    have : f (X i) = f (X j) := by rw [hσ0 i, hσ0 j, hij]
    exact hf_inj this
  have hbij : Function.Bijective σ0 := (Finite.injective_iff_bijective).mp hσinj
  exact ⟨Equiv.ofBijective σ0 hbij, hσ0⟩


private lemma fixed_ncard_le_four (X : Points 7) (hinj : Function.Injective X)
    (hunit : UnitPoints X) (hdes : IsDesign2 X) (u : E) (hu : ‖u‖ = 1) :
    (fixed X u).ncard ≤ 4 := by
  let good : Fin 7 → Prop := fun i => reflection u (X i) = X i
  let Af := Finset.univ.filter good
  let Bf := Finset.univ.filter (fun i => ¬ good i)
  have hfix : (fixed X u).ncard = Af.card := by
    apply fixed_ncard_eq_filter X hinj u good
    intro i
    rfl
  have hsum := design_sum_inner_sq X hdes u hu
  have hA : ∑ i ∈ Af, ⟪X i, u⟫ ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hgood : good i := by simpa [Af] using hi
    have hinner : ⟪X i, u⟫ = 0 := (reflection_fixed_iff u (X i) hu).mp hgood
    simp [hinner]
  have hB : ∑ i ∈ Bf, ⟪X i, u⟫ ^ 2 ≤ (Bf.card : ℝ) := by
    have h := Finset.sum_le_card_nsmul Bf (fun i => ⟪X i, u⟫ ^ 2) (1 : ℝ)
      (by
        intro i hi
        exact inner_sq_le_one X hunit u hu i)
    simpa using h
  have hBcard : Af.card + Bf.card = 7 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) good
    simpa [Af, Bf] using h
  have htotal : (7 / 3 : ℝ) = ∑ i ∈ Af, ⟪X i, u⟫ ^ 2 + ∑ i ∈ Bf, ⟪X i, u⟫ ^ 2 := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ good (fun i => ⟪X i, u⟫ ^ 2)]
  have hle : (7 / 3 : ℝ) ≤ (Bf.card : ℝ) := by
    rw [htotal, hA]
    simpa using hB
  have hBreal : (Bf.card : ℝ) = 7 - (Af.card : ℝ) := by
    have hcast : (Af.card : ℝ) + (Bf.card : ℝ) = 7 := by exact_mod_cast hBcard
    linarith
  have hAfreal : (Af.card : ℝ) ≤ 14 / 3 := by linarith
  have hAf4 : Af.card ≤ 4 := by
    by_contra h
    have h5 : 5 ≤ Af.card := by omega
    have h5r : (5 : ℝ) ≤ (Af.card : ℝ) := by exact_mod_cast h5
    linarith
  rw [hfix]
  exact hAf4


private lemma filter_fixedPoints_card (τ : Equiv.Perm (Fin 7)) :
    (Finset.univ.filter (fun i => τ i = i)).card = Fintype.card (Function.fixedPoints τ) := by
  rw [Fintype.card_subtype]
  rfl


private lemma fixed_ncard_odd {X : Points 7} (hinj : Function.Injective X)
    {u : E} (hu : ‖u‖ = 1) (R : O) (hRrefl : (R : E → E) = reflection u)
    (τ : Equiv.Perm (Fin 7)) (hτ : ∀ i, R (X i) = X (τ i)) :
    Odd (fixed X u).ncard := by
  let good : Fin 7 → Prop := fun i => reflection u (X i) = X i
  have hgood : ∀ i, good i ↔ τ i = i := by
    intro i
    dsimp [good]
    rw [← hRrefl, hτ i]
    constructor
    · intro h; exact hinj h
    · intro h; rw [h]
  have hcard : (fixed X u).ncard = (Finset.univ.filter (fun i => τ i = i)).card := by
    rw [fixed_ncard_eq_filter X hinj u good (fun i => Iff.rfl)]
    congr 1
    apply Finset.filter_congr
    intro i _
    exact hgood i
  have hf : (fixed X u).ncard = Fintype.card (Function.fixedPoints τ) := by
    rw [hcard]
    exact filter_fixedPoints_card τ
  have hR2 : ∀ i, (R : E → E) ((R : E → E) (X i)) = X i := by
    intro i
    rw [hRrefl]
    exact reflection_sq u hu (X i)
  have hτ2 : τ ^ 2 = 1 := by
    apply Equiv.Perm.ext
    intro i
    apply hinj
    calc X ((τ ^ 2) i) = X (τ (τ i)) := by
          simp [pow_two]
      _ = R (X (τ i)) := (hτ (τ i)).symm
      _ = R (R (X i)) := by rw [hτ i]
      _ = X i := hR2 i
  have h2dvd : 2 ∣ τ.support.card := Equiv.Perm.two_dvd_card_support hτ2
  have hcard7 : Fintype.card (Function.fixedPoints τ) = 7 - τ.support.card := by
    rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType, Fintype.card_fin]
  have hle : τ.support.card ≤ 7 := by
    simpa using τ.support.card_le_univ
  have hodd : Odd (Fintype.card (Function.fixedPoints τ)) := by
    rw [hcard7]
    rcases h2dvd with ⟨m, hm⟩
    have hm3 : m ≤ 3 := by omega
    exact ⟨3 - m, by omega⟩
  rwa [hf]


private lemma det_pow (Q : O) (r : ℕ) :
    LinearMap.det ((Q ^ r).toLinearEquiv.toLinearMap) =
      (LinearMap.det Q.toLinearEquiv.toLinearMap) ^ r := by
  induction r with
  | zero =>
    simp [LinearIsometryEquiv.one_def]
  | succ r ih =>
    rw [pow_succ, pow_succ]
    have hQpow : (Q ^ r * Q).toLinearEquiv =
        Q.toLinearEquiv.trans (Q ^ r).toLinearEquiv := by
      rw [LinearIsometryEquiv.mul_def, LinearIsometryEquiv.toLinearEquiv_trans]
    rw [hQpow]
    have hcomp : (Q.toLinearEquiv.trans (Q ^ r).toLinearEquiv).toLinearMap =
        ((Q ^ r).toLinearEquiv.toLinearMap).comp Q.toLinearEquiv.toLinearMap := by
      ext x
      rfl
    rw [hcomp, LinearMap.det_comp, ih, mul_comm]

private lemma iterate_Q_X (Q : O) (X : Points 7) (σ : Equiv.Perm (Fin 7))
    (hσ : ∀ i, Q (X i) = X (σ i)) (r : ℕ) (i : Fin 7) :
    (Q ^ r) (X i) = X ((σ ^ r) i) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    change (Q ^ r * Q) (X i) = X ((σ ^ r * σ) i)
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, Equiv.Perm.mul_apply]
    rw [hσ i, ih (σ i)]

private lemma multiset_exists_odd_of_sum_odd {s : Multiset ℕ} (h : Odd s.sum) :
    ∃ r ∈ s, Odd r := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.sum_cons] at h
    by_cases ha : Odd a
    · exact ⟨a, by simp, ha⟩
    · have hae : Even a := Nat.not_odd_iff_even.mp ha
      have hso : Odd s.sum := by
        by_contra hs
        have hse : Even s.sum := Nat.not_odd_iff_even.mp hs
        exact (Nat.not_even_iff_odd.mpr h) (hae.add hse)
      obtain ⟨r, hr, hro⟩ := ih hso
      exact ⟨r, by simp [hr], hro⟩

private lemma exists_odd_iterate_fixed (σ : Equiv.Perm (Fin 7)) :
    ∃ r i, Odd r ∧ 0 < r ∧ (σ ^ r) i = i := by
  by_cases hfix : ∃ i, σ i = i
  · obtain ⟨i, hi⟩ := hfix
    refine ⟨1, i, ⟨0, by norm_num⟩, by norm_num, ?_⟩
    simp [hi]
  · push Not at hfix
    have hsupp : σ.support = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro i
      exact Equiv.Perm.mem_support.mpr (hfix i)
    have hsum7 : σ.cycleType.sum = 7 := by
      rw [Equiv.Perm.sum_cycleType, hsupp]
      simp
    have hodd7 : Odd (σ.cycleType.sum) := by
      rw [hsum7]; exact ⟨3, by norm_num⟩
    obtain ⟨r, hrc, hrodd⟩ := multiset_exists_odd_of_sum_odd hodd7
    rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hrc
    obtain ⟨c, hc, hclen⟩ := hrc
    have hclen' : c.support.card = r := by simpa using hclen
    have hc_cycle : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    obtain ⟨i, hi⟩ := hc_cycle.nonempty_support
    have hci : c = σ.cycleOf i := Equiv.Perm.cycle_is_cycleOf hi hc
    have hrpos : 0 < r := by
      rw [← hclen']
      exact Finset.card_pos.mpr ⟨i, hi⟩
    have horder : orderOf c = r := by
      rw [hc_cycle.orderOf, hclen']
    have hpow : c ^ r = 1 := by
      rw [← horder]
      exact pow_orderOf_eq_one c
    have hcycle := Equiv.Perm.cycleOf_pow_apply_self σ i r
    rw [← hci, hpow] at hcycle
    exact ⟨r, i, hrodd, hrpos, hcycle.symm⟩


private lemma odd_le_four_eq_one_or_three {n : ℕ} (hodd : Odd n) (hle : n ≤ 4) :
    n = 1 ∨ n = 3 := by
  rcases hodd with ⟨k, rfl⟩
  omega

end M316Work

theorem verifiedM316 (hM303 : M303) : M316 := by
  intro X hdesign hachiral
  obtain ⟨hconf, _, _⟩ := hM303 X hdesign
  obtain ⟨hunit, hdes⟩ := hdesign
  rcases hachiral with ⟨Q, hQdet, hQpres⟩
  obtain ⟨σ, hσ⟩ := M316Work.perm_of_preserves X hconf.1 Q.injective hQpres
  obtain ⟨r, i, hrodd, hrpos, hfix⟩ := M316Work.exists_odd_iterate_fixed σ
  let R : O := Q ^ r
  have hRdet : LinearMap.det R.toLinearEquiv.toLinearMap = -1 := by
    change LinearMap.det ((Q ^ r).toLinearEquiv.toLinearMap) = -1
    rw [M316Work.det_pow, hQdet]
    exact Odd.neg_one_pow hrodd
  have hRx : R (X i) = X i := by
    change (Q ^ r) (X i) = X i
    rw [M316Work.iterate_Q_X Q X σ hσ r i, hfix]
  obtain ⟨u, hu, hRsph⟩ := M316Work.exists_reflection_of_det_neg_one R hRdet (X i) (hunit i) hRx
  have hRrefl : (R : E → E) = reflection u := by
    rw [hRsph]
    funext x
    exact M316Work.sphRefl_apply u hu x
  let τ : Equiv.Perm (Fin 7) := σ ^ r
  have hRτ : ∀ j, (R : E → E) (X j) = X (τ j) := by
    intro j
    change (Q ^ r) (X j) = X ((σ ^ r) j)
    exact M316Work.iterate_Q_X Q X σ hσ r j
  have hRpres : Preserves X (R : E → E) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, rfl⟩ := hx
      rw [hRτ j]
      exact ⟨τ j, rfl⟩
    · intro hy
      obtain ⟨j, rfl⟩ := hy
      refine ⟨X (τ.symm j), ⟨τ.symm j, rfl⟩, ?_⟩
      rw [hRτ, τ.apply_symm_apply]
  have hMirror : Mirror X u := by
    refine ⟨hu, ?_⟩
    rw [← hRrefl]
    exact hRpres
  have hodd : Odd (fixed X u).ncard :=
    M316Work.fixed_ncard_odd hconf.1 hu R hRrefl τ hRτ
  have hle : (fixed X u).ncard ≤ 4 :=
    M316Work.fixed_ncard_le_four X hconf.1 hunit hdes u hu
  rcases M316Work.odd_le_four_eq_one_or_three hodd hle with h1 | h3
  · exact Or.inl ⟨u, hMirror, h1⟩
  · exact Or.inr ⟨u, hMirror, h3⟩

end Sphere.Proofs
