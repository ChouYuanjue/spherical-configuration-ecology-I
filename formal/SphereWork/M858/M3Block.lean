import SphereWork.M858.M3Analytic
import SphereWork.M858.Geom

/-! Stress support, orthogonal decomposition, torque, and block stress decomposition. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix
open Filter Topology Matrix Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

/-! ### Support of stresses on the repeated-edge graph -/

/-- An edge vector supported on a set of chords. -/
def SupportsOn (R : Set (ChordIndex 7)) (a : EdgeSpace 7) : Prop :=
  ∀ e : ChordIndex 7, e ∉ R → a e = 0

lemma supportsOn_repeated {X : Points 7} {a : EdgeSpace 7} (ha : stressNull X a) :
    SupportsOn (repeatedEdges X) a := by
  intro e he
  have hs := single_mem_edgeClasses_of_not_repeated (X := X) he
  have h := ha.2 _ hs
  simpa [edgeScalar, Pi.single_apply] using h

/-- Manifest form of the grouping orthogonal complement. -/
def IsSperp (X : Points 7) (a : EdgeSpace 7) : Prop :=
  ∀ s ∈ edgeClasses X, edgeScalar a s = 0

/-- Orthogonal decomposition of `edgeClasses^⊥` using preservation of classes. -/
lemma sperp_decomp {X : Points 7}
    (hpres : preservesClasses X (edgeClasses X)) {a : EdgeSpace 7} (ha : IsSperp X a) :
    ∃ w n : EdgeSpace 7, w ∈ gramTangent X ∧ IsSperp X w ∧ stressNull X n ∧ a = w + n := by
  obtain ⟨w, hwW, hwperp, hwS, hnS⟩ := projection_mem_sperp hpres ha
  refine ⟨w, a - w, hwW, hwS, ⟨?_, ?_⟩, by abel⟩
  · intro b hb
    exact hwperp b hb
  · intro s hs
    exact hnS s hs

/-! ### Torque identities for rows of a stress -/

lemma spin_antisymm (x y : E) : spin x y = - spin y x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spin, xyz] <;> ring

lemma spin_zero_first (x : E) : spin (0 : E) x = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spin, xyz]

lemma spin_rowVec_sum (X : Points 7) (a : EdgeSpace 7) :
    (∑ i, spin (X i) (rowVec X a i)) =
      ∑ i, ∑ j, symCoeff a i j • spin (X i) (X j) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [rowVec, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]

lemma torque_zero (X : Points 7) (a : EdgeSpace 7) :
    (∑ i, spin (X i) (rowVec X a i)) = 0 := by
  rw [spin_rowVec_sum]
  let S : E := ∑ i, ∑ j, symCoeff a i j • spin (X i) (X j)
  have hswap : S = ∑ i, ∑ j, symCoeff a j i • spin (X j) (X i) := by
    dsimp [S]
    rw [Finset.sum_comm]
  have hneg : S = -S := by
    conv_lhs => rw [hswap]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [symCoeff_symm a j i, spin_antisymm (X j) (X i), smul_neg]
  have h2 : S + S = 0 := by
    nth_rewrite 1 [hneg]
    rw [neg_add_cancel]
  have htwo : (2 : ℝ) • S = 0 := by rw [two_smul]; exact h2
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- A vector whose cross product with a unit vector vanishes is parallel to it. -/
lemma exists_smul_of_spin_eq_zero {x w : E} (hx : ⟪x, x⟫ = 1) (h : spin x w = 0) :
    ∃ c : ℝ, w = c • x := by
  have hsq := spin_spin_apply x w
  rw [h, spin_zero_first, hx, one_smul] at hsq
  refine ⟨⟪x, w⟫, ?_⟩
  exact eq_of_sub_eq_zero hsq.symm

/-- Sum over a block reduces to the contribution of the shared vertex when all
other rows are parallel. -/
lemma spin_sum_block {U : Finset (Fin 7)} {X : Points 7} {a : EdgeSpace 7} {p : Fin 7}
    (hp : p ∈ U) (hothers : ∀ i ∈ U, i ≠ p → ∃ c : ℝ, rowVec X a i = c • X i) :
    (∑ i ∈ U, spin (X i) (rowVec X a i)) = spin (X p) (rowVec X a p) := by
  rw [Finset.sum_eq_single p]
  · intro i hi hip
    obtain ⟨c, hc⟩ := hothers i hi hip
    rw [hc, map_smul, spin_self, smul_zero]
  · intro hnot; exact absurd hp hnot

/-! ### Restriction of edge vectors to a block -/

/-- Restriction to edges whose two endpoints lie in `U`. -/
def restrictU (U : Finset (Fin 7)) (a : EdgeSpace 7) : EdgeSpace 7 :=
  fun e => if e.val.1 ∈ U ∧ e.val.2 ∈ U then a e else 0

lemma restrictU_apply_in {U : Finset (Fin 7)} {a : EdgeSpace 7} {e : ChordIndex 7}
    (he : e.val.1 ∈ U ∧ e.val.2 ∈ U) : restrictU U a e = a e := by
  simp [restrictU, he]

lemma restrictU_apply_out {U : Finset (Fin 7)} {a : EdgeSpace 7} {e : ChordIndex 7}
    (he : ¬ (e.val.1 ∈ U ∧ e.val.2 ∈ U)) : restrictU U a e = 0 := by
  simp [restrictU, he]

lemma symCoeff_restrictU (U : Finset (Fin 7)) (a : EdgeSpace 7) (i j : Fin 7) :
    symCoeff (restrictU U a) i j =
      if i ∈ U ∧ j ∈ U then symCoeff a i j else 0 := by
  unfold symCoeff restrictU
  by_cases hij : i < j
  · have hne : i ≠ j := ne_of_lt hij
    simp [hij, hne]
  · by_cases hji : j < i
    · have hne : i ≠ j := ne_of_gt hji
      simp [hij, hji, hne, and_comm]
    · have heq : i = j := by omega
      subst heq
      simp

lemma restrictU_add_of_support {X : Points 7} {U V : Finset (Fin 7)}
    (hint : ∀ e : ChordIndex 7, e.val.1 ∈ U → e.val.2 ∈ U → e.val.1 ∈ V → e.val.2 ∈ V → False)
    {a : EdgeSpace 7}
    (hsupp : ∀ e : ChordIndex 7, e ∉ repeatedEdges X → a e = 0)
    (hsplit : ∀ e ∈ repeatedEdges X,
      (e.val.1 ∈ U ∧ e.val.2 ∈ U) ∨ (e.val.1 ∈ V ∧ e.val.2 ∈ V)) :
    restrictU U a + restrictU V a = a := by
  funext e
  by_cases he : e ∈ repeatedEdges X
  · rcases hsplit e he with hU | hV
    · have hV : ¬ (e.val.1 ∈ V ∧ e.val.2 ∈ V) := by
        intro h; exact hint e hU.1 hU.2 h.1 h.2
      simp [Pi.add_apply, restrictU_apply_in hU, restrictU_apply_out hV]
    · have hU : ¬ (e.val.1 ∈ U ∧ e.val.2 ∈ U) := by
        intro h; exact hint e h.1 h.2 hV.1 hV.2
      simp [Pi.add_apply, restrictU_apply_in hV, restrictU_apply_out hU]
  · have hz := hsupp e he
    simp [Pi.add_apply, restrictU, hz]

end Sphere.Proofs.M858Work

namespace Sphere.Proofs.M858Work

/-- The set of chords with both endpoints in a vertex set `U`. -/
def edgesIn (U : Finset (Fin 7)) : Set (ChordIndex 7) :=
  {e | e.val.1 ∈ U ∧ e.val.2 ∈ U}

lemma restrictU_eq_self_of_supportsOn {U : Finset (Fin 7)} {a : EdgeSpace 7}
    (h : SupportsOn (edgesIn U) a) : restrictU U a = a := by
  funext e
  by_cases he : e ∈ edgesIn U
  · exact restrictU_apply_in he
  · simp [restrictU, he, h e he]

lemma supportsOn_restrictU (U : Finset (Fin 7)) (a : EdgeSpace 7) :
    SupportsOn (edgesIn U) (restrictU U a) := by
  intro e he
  exact restrictU_apply_out he

lemma symCoeff_eq_zero_of_not_edgesIn {U : Finset (Fin 7)} {a : EdgeSpace 7}
    (h : SupportsOn (edgesIn U) a) {i j : Fin 7} (hij : ¬ (i ∈ U ∧ j ∈ U)) :
    symCoeff a i j = 0 := by
  unfold symCoeff
  split_ifs with h1 h2
  · exact h ⟨(i, j), h1⟩ (fun hm => hij ⟨hm.1, hm.2⟩)
  · exact h ⟨(j, i), h2⟩ (fun hm => hij ⟨hm.2, hm.1⟩)
  · rfl

lemma rowVec_eq_zero_of_supportsIn {X : Points 7} {U : Finset (Fin 7)} {a : EdgeSpace 7}
    (h : SupportsOn (edgesIn U) a) {i : Fin 7} (hi : i ∉ U) :
    rowVec X a i = 0 := by
  unfold rowVec
  apply Finset.sum_eq_zero
  intro j _
  rw [symCoeff_eq_zero_of_not_edgesIn h (fun hh => hi hh.1), zero_smul]

lemma rowVec_restrictU_of_mem {X : Points 7} {U : Finset (Fin 7)} {a : EdgeSpace 7}
    {i : Fin 7} (hi : i ∈ U) :
    rowVec X (restrictU U a) i = ∑ j ∈ U, symCoeff a i j • X j := by
  unfold rowVec
  simp only [symCoeff_restrictU, hi, true_and, ite_smul, zero_smul]
  rw [Finset.sum_ite_mem]
  simp

lemma rowVec_restrictU_of_not_mem {X : Points 7} {U : Finset (Fin 7)} {a : EdgeSpace 7}
    {i : Fin 7} (hi : i ∉ U) :
    rowVec X (restrictU U a) i = 0 := by
  exact rowVec_eq_zero_of_supportsIn (supportsOn_restrictU U a) hi

lemma symCoeff_add (a b : EdgeSpace 7) (i j : Fin 7) :
    symCoeff (a + b) i j = symCoeff a i j + symCoeff b i j := by
  unfold symCoeff
  split_ifs <;> simp

lemma rowVec_add (X : Points 7) (a b : EdgeSpace 7) (i : Fin 7) :
    rowVec X (a + b) i = rowVec X a i + rowVec X b i := by
  simp only [rowVec, symCoeff_add, add_smul, Finset.sum_add_distrib]

lemma rowVec_eq_of_eq_add {X : Points 7} {a r s : EdgeSpace 7} (h : a = r + s) (i : Fin 7) :
    rowVec X a i = rowVec X r i + rowVec X s i := by
  rw [h, rowVec_add]

/-- Disjoint block decomposition of a normal stress supported on the repeated graph. -/
lemma normalStress_restrictU_disjoint {X : Points 7} (hconf : Configuration X)
    {U V : Finset (Fin 7)}
    (hdisj : ∀ i, i ∈ U → i ∈ V → False)
    (hsplit : ∀ e ∈ repeatedEdges X,
      (e.val.1 ∈ U ∧ e.val.2 ∈ U) ∨ (e.val.1 ∈ V ∧ e.val.2 ∈ V))
    {a : EdgeSpace 7} (ha : NormalStress X a) (hsuppR : SupportsOn (repeatedEdges X) a) :
    NormalStress X (restrictU U a) ∧ NormalStress X (restrictU V a) := by
  have hunit : ∀ i, ‖X i‖ = 1 := hconf.2
  have hrow := (normalStress_iff_rowParallel X a hunit).mp ha
  have hdecomp := restrictU_add_of_support (X := X) (U := U) (V := V)
    (fun e h1 h2 h3 h4 => hdisj e.val.1 h1 h3) hsuppR hsplit
  have hrowU : RowParallel X (restrictU U a) := by
    intro i
    by_cases hiU : i ∈ U
    · have hiV : i ∉ V := fun h => hdisj i hiU h
      have hV0 : rowVec X (restrictU V a) i = 0 := rowVec_restrictU_of_not_mem hiV
      have haRow := hrow i
      have hsum := rowVec_eq_of_eq_add (X := X) (a := a) (r := restrictU U a)
        (s := restrictU V a) hdecomp.symm i
      rw [hV0, add_zero] at hsum
      rw [← hsum]
      exact haRow
    · exact ⟨0, by rw [rowVec_restrictU_of_not_mem hiU, zero_smul]⟩
  have hrowV : RowParallel X (restrictU V a) := by
    intro i
    by_cases hiV : i ∈ V
    · have hiU : i ∉ U := fun h => hdisj i h hiV
      have hU0 : rowVec X (restrictU U a) i = 0 := rowVec_restrictU_of_not_mem hiU
      have haRow := hrow i
      have hsum := rowVec_eq_of_eq_add (X := X) (a := a) (r := restrictU U a)
        (s := restrictU V a) hdecomp.symm i
      rw [hU0, zero_add] at hsum
      rw [← hsum]
      exact haRow
    · exact ⟨0, by rw [rowVec_restrictU_of_not_mem hiV, zero_smul]⟩
  exact ⟨(normalStress_iff_rowParallel X _ hunit).mpr hrowU,
    (normalStress_iff_rowParallel X _ hunit).mpr hrowV⟩

/-- Shared-vertex block decomposition of a normal stress supported on the repeated graph. -/
lemma normalStress_restrictU_shared {X : Points 7} (hconf : Configuration X)
    {U V : Finset (Fin 7)} {p : Fin 7}
    (hpU : p ∈ U) (hpV : p ∈ V)
    (hinter : ∀ i, i ∈ U → i ∈ V → i = p)
    (hsplit : ∀ e ∈ repeatedEdges X,
      (e.val.1 ∈ U ∧ e.val.2 ∈ U) ∨ (e.val.1 ∈ V ∧ e.val.2 ∈ V))
    {a : EdgeSpace 7} (ha : NormalStress X a) (hsuppR : SupportsOn (repeatedEdges X) a) :
    NormalStress X (restrictU U a) ∧ NormalStress X (restrictU V a) := by
  have hunit : ∀ i, ‖X i‖ = 1 := hconf.2
  have hrow := (normalStress_iff_rowParallel X a hunit).mp ha
  have hdecomp := restrictU_add_of_support (X := X) (U := U) (V := V)
    (fun e h1 h2 h3 h4 => by
      have h1p : e.val.1 = p := hinter e.val.1 h1 h3
      have h2p : e.val.2 = p := hinter e.val.2 h2 h4
      exact e.property.ne (h1p.trans h2p.symm)) hsuppR hsplit
  have hunitp : ⟪X p, X p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hunit p]; norm_num
  have hothersU : ∀ i ∈ U, i ≠ p → ∃ c : ℝ, rowVec X (restrictU U a) i = c • X i := by
    intro i hiU hip
    have hiV : i ∉ V := fun h => hip (hinter i hiU h)
    have hV0 : rowVec X (restrictU V a) i = 0 := rowVec_restrictU_of_not_mem hiV
    have haRow := hrow i
    have hsum := rowVec_eq_of_eq_add (X := X) (a := a) (r := restrictU U a)
      (s := restrictU V a) hdecomp.symm i
    rw [hV0, add_zero] at hsum
    rw [← hsum]
    exact haRow
  have hothersV : ∀ i ∈ V, i ≠ p → ∃ c : ℝ, rowVec X (restrictU V a) i = c • X i := by
    intro i hiV hip
    have hiU : i ∉ U := fun h => hip (hinter i h hiV)
    have hU0 : rowVec X (restrictU U a) i = 0 := rowVec_restrictU_of_not_mem hiU
    have haRow := hrow i
    have hsum := rowVec_eq_of_eq_add (X := X) (a := a) (r := restrictU U a)
      (s := restrictU V a) hdecomp.symm i
    rw [hU0, zero_add] at hsum
    rw [← hsum]
    exact haRow
  have hrowU : RowParallel X (restrictU U a) := by
    intro i
    by_cases hiU : i ∈ U
    · by_cases hip : i = p
      · subst hip
        have htor := torque_zero X (restrictU U a)
        have hsumU : (∑ i, spin (X i) (rowVec X (restrictU U a) i)) =
            ∑ i ∈ U, spin (X i) (rowVec X (restrictU U a) i) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ U)
          intro i _ hiU
          rw [rowVec_restrictU_of_not_mem hiU, map_zero]
        rw [hsumU, spin_sum_block hpU hothersU] at htor
        exact exists_smul_of_spin_eq_zero hunitp htor
      · exact hothersU i hiU hip
    · exact ⟨0, by rw [rowVec_restrictU_of_not_mem hiU, zero_smul]⟩
  have hrowV : RowParallel X (restrictU V a) := by
    intro i
    by_cases hiV : i ∈ V
    · by_cases hip : i = p
      · subst hip
        have htor := torque_zero X (restrictU V a)
        have hsumV : (∑ i, spin (X i) (rowVec X (restrictU V a) i)) =
            ∑ i ∈ V, spin (X i) (rowVec X (restrictU V a) i) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ V)
          intro i _ hiV
          rw [rowVec_restrictU_of_not_mem hiV, map_zero]
        rw [hsumV, spin_sum_block hpV hothersV] at htor
        exact exists_smul_of_spin_eq_zero hunitp htor
      · exact hothersV i hiV hip
    · exact ⟨0, by rw [rowVec_restrictU_of_not_mem hiV, zero_smul]⟩
  exact ⟨(normalStress_iff_rowParallel X _ hunit).mpr hrowU,
    (normalStress_iff_rowParallel X _ hunit).mpr hrowV⟩

end Sphere.Proofs.M858Work

namespace Sphere.Proofs.M858Work

@[simp] lemma rotPoints_apply_in {S : Finset (Fin 7)} {u : E} {θ : ℝ} {X : Points 7}
    {i : Fin 7} (hi : i ∈ S) : rotPoints S u θ X i = rotAxis u θ (X i) := by
  simp [rotPoints, hi]

@[simp] lemma rotPoints_apply_out {S : Finset (Fin 7)} {u : E} {θ : ℝ} {X : Points 7}
    {i : Fin 7} (hi : i ∉ S) : rotPoints S u θ X i = X i := by
  simp [rotPoints, hi]

lemma rotAxis_injective {u : E} (hu : ‖u‖ = 1) (θ : ℝ) :
    Function.Injective (rotAxis u θ) := by
  intro x y hxy
  have hsub : rotAxis u θ (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hinner : ⟪x - y, x - y⟫ = 0 := by
    have := rotAxis_inner u hu θ (x - y) (x - y)
    rw [hsub] at this
    simpa using this.symm
  have hnorm : ‖x - y‖ ^ 2 = 0 := by rwa [real_inner_self_eq_norm_sq] at hinner
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)]))

lemma sum_rowVec_eq_sum_of_supportsIn {X : Points 7} {A : Finset (Fin 7)}
    {a : EdgeSpace 7} (hsupp : SupportsOn (edgesIn A) a) (i : Fin 7) :
    rowVec X a i = ∑ j ∈ A, symCoeff a i j • X j := by
  unfold rowVec
  symm
  apply Finset.sum_subset (Finset.subset_univ A)
  intro j _ hjA
  rw [symCoeff_eq_zero_of_not_edgesIn hsupp (fun hh => hjA hh.2), zero_smul]

lemma rowVec_rotPoints {X : Points 7} {A : Finset (Fin 7)} {u : E} {θ : ℝ} {a : EdgeSpace 7}
    (hsupp : SupportsOn (edgesIn A) a) (i : Fin 7) :
    rowVec (rotPoints A u θ X) a i =
      if i ∈ A then rotAxis u θ (rowVec X a i) else 0 := by
  by_cases hi : i ∈ A
  · have hrowrot : rowVec (rotPoints A u θ X) a i =
        ∑ j ∈ A, symCoeff a i j • rotPoints A u θ X j := by
      unfold rowVec
      symm
      apply Finset.sum_subset (Finset.subset_univ A)
      intro j _ hjA
      rw [symCoeff_eq_zero_of_not_edgesIn hsupp (fun hh => hjA hh.2), zero_smul]
    rw [if_pos hi, hrowrot, sum_rowVec_eq_sum_of_supportsIn hsupp i, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [rotPoints_apply_in hj, map_smul]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j _
    have hzero : ¬ (i ∈ A ∧ j ∈ A) := fun hh => hi hh.1
    rw [symCoeff_eq_zero_of_not_edgesIn hsupp hzero, zero_smul]

lemma rowParallel_of_normalStress_on {X : Points 7} {A : Finset (Fin 7)} {a : EdgeSpace 7}
    (h : NormalStress X a) (hunit : ∀ i ∈ A, ‖X i‖ = 1)
    (hsupp : SupportsOn (edgesIn A) a) : RowParallel X a := by
  intro i
  by_cases hi : i ∈ A
  · let S := rowVec X a i
    let c : ℝ := ⟪X i, S⟫
    let w : E := S - c • X i
    have hw_orth : ⟪X i, w⟫ = 0 := by
      simp only [w, c, S, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [hunit i hi]
    let v : Points 7 := fun k => if k = i then w else 0
    have hv : Tangent X v := by
      intro k
      by_cases hk : k = i
      · subst hk
        simpa [v] using hw_orth
      · simp [v, hk]
    have hvel := (normalStress_iff_velocity X a).mp h v hv
    rw [edgeScalar_edgeVelocity_eq_sum] at hvel
    have hsum : (∑ k : Fin 7, ⟪v k, rowVec X a k⟫) = ⟪w, S⟫ := by
      have := Finset.sum_eq_single i
        (s := Finset.univ) (f := fun k : Fin 7 => ⟪v k, rowVec X a k⟫)
        (by intro k hk hne; simp [v, hne])
        (by intro hi'; simp at hi')
      simpa [v, S] using this
    rw [hsum] at hvel
    have hw_norm : ⟪w, S⟫ = ‖w‖ ^ 2 := by
      have hS : S = w + c • X i := by simp [w]
      rw [hS, inner_add_right, inner_smul_right]
      have hwx : ⟪w, X i⟫ = 0 := by
        rw [real_inner_comm]
        exact hw_orth
      rw [hwx]
      simp
    rw [hw_norm] at hvel
    have hw0 : w = 0 := by
      have : ‖w‖ = 0 := by
        have hsq : ‖w‖ ^ 2 = 0 := hvel
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
      exact norm_eq_zero.mp this
    have hS : S = c • X i := by
      have := sub_eq_zero.mp hw0
      simpa [w, c] using this
    exact ⟨c, hS⟩
  · exact ⟨0, by rw [rowVec_eq_zero_of_supportsIn hsupp hi, zero_smul]⟩

lemma normalStress_iff_rowParallel_on {X : Points 7} {A : Finset (Fin 7)} {a : EdgeSpace 7}
    (hsupp : SupportsOn (edgesIn A) a) (hunit : ∀ i ∈ A, ‖X i‖ = 1) :
    NormalStress X a ↔ RowParallel X a :=
  ⟨fun h => rowParallel_of_normalStress_on h hunit hsupp, normalStress_of_rowParallel X a⟩

lemma normalStress_rotPoints_iff {X : Points 7} {A : Finset (Fin 7)} {u : E} {θ : ℝ}
    (hu : ‖u‖ = 1) {a : EdgeSpace 7}
    (hsupp : SupportsOn (edgesIn A) a) (hunitA : ∀ i ∈ A, ‖X i‖ = 1) :
    NormalStress (rotPoints A u θ X) a ↔ NormalStress X a := by
  have hunitRot : ∀ i ∈ A, ‖rotPoints A u θ X i‖ = 1 := by
    intro i hi
    rw [rotPoints_apply_in hi]
    have hsq : ‖rotAxis u θ (X i)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, rotAxis_inner u hu θ (X i) (X i),
        real_inner_self_eq_norm_sq, hunitA i hi, one_pow]
    nlinarith [norm_nonneg (rotAxis u θ (X i))]
  have hrow (i : Fin 7) (c : ℝ) :
      rowVec X a i = c • X i ↔ rowVec (rotPoints A u θ X) a i = c • rotPoints A u θ X i := by
    by_cases hi : i ∈ A
    · rw [rowVec_rotPoints hsupp i, if_pos hi, rotPoints_apply_in hi]
      constructor
      · intro h
        rw [h, map_smul]
      · intro h
        apply rotAxis_injective hu θ
        rw [map_smul]
        exact h
    · rw [rowVec_rotPoints hsupp i, if_neg hi, rotPoints_apply_out hi,
        rowVec_eq_zero_of_supportsIn hsupp hi]
  rw [normalStress_iff_rowParallel_on hsupp hunitRot,
    normalStress_iff_rowParallel_on hsupp hunitA]
  constructor
  · intro h i
    obtain ⟨c, hc⟩ := h i
    exact ⟨c, (hrow i c).mpr hc⟩
  · intro h i
    obtain ⟨c, hc⟩ := h i
    exact ⟨c, (hrow i c).mp hc⟩

lemma normalStress_agree_on_vertices {X X' : Points 7} {A : Finset (Fin 7)} {a : EdgeSpace 7}
    (hsupp : SupportsOn (edgesIn A) a) (hagree : ∀ i ∈ A, X' i = X i)
    (hunit : ∀ i ∈ A, ‖X i‖ = 1) :
    NormalStress X' a ↔ NormalStress X a := by
  have hunit' : ∀ i ∈ A, ‖X' i‖ = 1 := by
    intro i hi; rw [hagree i hi]; exact hunit i hi
  have hrowV : ∀ i, rowVec X' a i = rowVec X a i := by
    intro i
    by_cases hi : i ∈ A
    · rw [sum_rowVec_eq_sum_of_supportsIn hsupp (X := X') i,
          sum_rowVec_eq_sum_of_supportsIn hsupp (X := X) i]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hagree j hj]
    · rw [rowVec_eq_zero_of_supportsIn (X := X') hsupp hi,
          rowVec_eq_zero_of_supportsIn (X := X) hsupp hi]
  rw [normalStress_iff_rowParallel_on hsupp hunit',
    normalStress_iff_rowParallel_on hsupp hunit]
  constructor
  · intro h i
    by_cases hi : i ∈ A
    · obtain ⟨c, hc⟩ := h i
      refine ⟨c, ?_⟩
      rw [← hrowV i, hc, hagree i hi]
    · exact ⟨0, by rw [rowVec_eq_zero_of_supportsIn (X := X) hsupp hi, zero_smul]⟩
  · intro h i
    by_cases hi : i ∈ A
    · obtain ⟨c, hc⟩ := h i
      refine ⟨c, ?_⟩
      rw [hrowV i, hc, hagree i hi]
    · exact ⟨0, by rw [rowVec_eq_zero_of_supportsIn (X := X') hsupp hi, zero_smul]⟩

end Sphere.Proofs.M858Work
