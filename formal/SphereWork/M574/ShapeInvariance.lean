import SphereTasks.Part5

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set Sphere
namespace Sphere.Work.M574
open Sphere.Tasks

/-- `Energy (dot f)` only depends on the shape class.  We first record the
elementary double-sum identity expressing the ordered pair sum in terms of
the triangular sum and the diagonal. -/
lemma two_mul_triangular_sum (f : Fin 8 → Fin 8 → ℝ) (hsym : ∀ i j, f i j = f j i) :
    (∑ i : Fin 8, ∑ j : Fin 8, f i j) =
      2 * (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), f i j) +
        ∑ i : Fin 8, f i i := by
  have hsplit_i : ∀ i : Fin 8,
      (∑ j : Fin 8, f i j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), f i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i > j), f i j) + f i i := by
    intro i
    have hpartition : (Finset.univ : Finset (Fin 8)) =
        (Finset.univ.filter (fun j : Fin 8 => i < j)) ∪
        ((Finset.univ.filter (fun j : Fin 8 => i > j)) ∪ {i}) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and]
      rcases lt_trichotomy i j with h | h | h
      · simp [h]
      · subst h; simp
      · simp [h]
    conv_lhs => rw [hpartition]
    rw [Finset.sum_union]
    · rw [Finset.sum_union]
      · rw [Finset.sum_singleton]
        ring
      · apply Finset.disjoint_left.mpr
        intro j h1 h2
        simp only [Finset.mem_filter] at h1
        simp only [Finset.mem_singleton] at h2
        exact h1.2.ne h2
    · apply Finset.disjoint_left.mpr
      intro j h1 h2
      simp only [Finset.mem_filter] at h1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact absurd h2.2 (not_lt.mpr h1.2.le)
      · exact (ne_of_lt h1.2) h2.symm
  have hlower : (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i > j), f i j) =
      (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), f i j) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp [h, hsym j i]
    · simp [h, not_lt.mp h]
  have hsum : (∑ i : Fin 8, ∑ j : Fin 8, f i j) =
      (∑ i : Fin 8, ((∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), f i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i > j), f i j))) +
        ∑ i : Fin 8, f i i := by
    simp_rw [hsplit_i]
    rw [Finset.sum_add_distrib]
  rw [hsum, Finset.sum_add_distrib, hlower]
  ring

/-- `Energy (dot f)` only depends on the shape class. -/
lemma energy_dot_eq_of_shape {f : ℝ → ℝ} {X Y : Points 8} (h : shape X = shape Y) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp h
  let gX : Fin 8 → Fin 8 → ℝ := fun i j => dot f (X i) (X j)
  let gY : Fin 8 → Fin 8 → ℝ := fun i j => dot f (Y i) (Y j)
  have hsymX : ∀ i j, gX i j = gX j i := by
    intro i j
    simp only [gX, dot]
    rw [real_inner_comm]
  have hsymY : ∀ i j, gY i j = gY j i := by
    intro i j
    simp only [gY, dot]
    rw [real_inner_comm]
  have hg : ∀ i j, gX i j = gY (σ i) (σ j) := by
    intro i j
    simp only [gX, gY, dot, hQ i, hQ j]
    rw [Q.inner_map_map]
  have hdouble : (∑ i : Fin 8, ∑ j : Fin 8, gX i j) =
      ∑ i : Fin 8, ∑ j : Fin 8, gY i j := by
    calc (∑ i : Fin 8, ∑ j : Fin 8, gX i j)
        = ∑ i : Fin 8, ∑ j : Fin 8, gY (σ i) (σ j) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          exact hg i j
      _ = ∑ i : Fin 8, ∑ j : Fin 8, gY i (σ j) :=
          Equiv.sum_comp σ (fun i => ∑ j : Fin 8, gY i (σ j))
      _ = ∑ i : Fin 8, ∑ j : Fin 8, gY i j := by
          apply Finset.sum_congr rfl; intro i _
          exact Equiv.sum_comp σ (fun j => gY i j)
  have hdiag : (∑ i : Fin 8, gX i i) = ∑ i : Fin 8, gY i i := by
    calc (∑ i : Fin 8, gX i i)
        = ∑ i : Fin 8, gY (σ i) (σ i) := by
          apply Finset.sum_congr rfl; intro i _
          exact hg i i
      _ = ∑ i : Fin 8, gY i i := Equiv.sum_comp σ (fun i => gY i i)
  have hX := two_mul_triangular_sum gX hsymX
  have hY := two_mul_triangular_sum gY hsymY
  have hE : Energy (dot f) X =
      ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), gX i j := rfl
  have hE' : Energy (dot f) Y =
      ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), gY i j := rfl
  rw [hE, hE']
  nlinarith

lemma unitPoints_of_shape {X Y : Points 8} (h : shape X = shape Y) :
    UnitPoints X ↔ UnitPoints Y := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp h
  constructor
  · intro hX i
    have h1 := hX (σ.symm i)
    have hi : X (σ.symm i) = Q (Y i) := by
      have := hQ (σ.symm i)
      simpa using this
    rw [← Q.norm_map (Y i), ← hi]
    exact h1
  · intro hY i
    rw [hQ i, Q.norm_map]
    exact hY (σ i)

lemma configuration_of_shape {X Y : Points 8} (h : shape X = shape Y) :
    Configuration X ↔ Configuration Y := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp h
  have hQinj : Function.Injective Q := Q.injective
  constructor
  · rintro ⟨hinj, hunit⟩
    refine ⟨?_, (unitPoints_of_shape h).mp hunit⟩
    intro i j hij
    have h1 : X (σ.symm i) = X (σ.symm j) := by
      have hi : X (σ.symm i) = Q (Y i) := by simpa using hQ (σ.symm i)
      have hj : X (σ.symm j) = Q (Y j) := by simpa using hQ (σ.symm j)
      rw [hi, hj, hij]
    have h2 : σ.symm i = σ.symm j := hinj h1
    simpa using congrArg σ h2
  · rintro ⟨hinj, hunit⟩
    refine ⟨?_, (unitPoints_of_shape h).mpr hunit⟩
    intro i j hij
    have h1 : Q (Y (σ i)) = Q (Y (σ j)) := by rw [← hQ i, ← hQ j, hij]
    exact σ.injective (hinj (hQinj h1))

lemma centered_of_shape {X Y : Points 8} (h : shape X = shape Y) :
    Centered X ↔ Centered Y := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp h
  have hsum_eq : (∑ i : Fin 8, X i) = Q (∑ i : Fin 8, Y (σ i)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl; intro i _
    exact hQ i
  have hperm : (∑ i : Fin 8, Y (σ i)) = ∑ i : Fin 8, Y i :=
    Equiv.sum_comp σ (fun i => Y i)
  constructor
  · intro hX
    rw [hperm, hX] at hsum_eq
    exact (Q.map_eq_zero_iff).mp hsum_eq.symm
  · intro hY
    rw [hperm, hY, map_zero] at hsum_eq
    exact hsum_eq

lemma maxLe_of_shape {X Y : Points 8} (h : shape X = shape Y) (q : ℝ) :
    MaxLe X q ↔ MaxLe Y q := by
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff X Y).mp h
  have hinnerX : ∀ i j, ⟪X i, X j⟫ = ⟪Y (σ i), Y (σ j)⟫ := by
    intro i j
    rw [hQ i, hQ j, Q.inner_map_map]
  have hinnerY : ∀ i j, ⟪Y i, Y j⟫ = ⟪X (σ.symm i), X (σ.symm j)⟫ := by
    intro i j
    have h1 : X (σ.symm i) = Q (Y i) := by
      have := hQ (σ.symm i); simpa using this
    have h2 : X (σ.symm j) = Q (Y j) := by
      have := hQ (σ.symm j); simpa using this
    rw [h1, h2, Q.inner_map_map]
  constructor
  · intro hX i j hij
    rw [hinnerY i j]
    have hne : σ.symm i ≠ σ.symm j := fun he => hij.ne (σ.symm.injective he)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hX _ _ hlt
    · rw [real_inner_comm]
      exact hX _ _ hgt
  · intro hY i j hij
    rw [hinnerX i j]
    have hne : σ i ≠ σ j := fun he => hij.ne (σ.injective he)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hY _ _ hlt
    · rw [real_inner_comm]
      exact hY _ _ hgt

lemma centerCap_of_shape {X Y : Points 8} (h : shape X = shape Y) (q : ℝ) :
    centerCap q X ↔ centerCap q Y := by
  unfold centerCap
  rw [configuration_of_shape h, centered_of_shape h, maxLe_of_shape h q]

/-- Applying an orthogonal map and a permutation preserves the shape class. -/
lemma shape_comp_orthogonal_perm (Q : O) (σ : Equiv.Perm (Fin 8)) (Z : Points 8) :
    shape (fun i => Q (Z (σ i))) = shape Z := by
  rw [shape_eq_iff]
  refine ⟨Q, σ, fun i => rfl⟩

lemma centerCapMin_forward_of_shape {s q : ℝ} {X Y : Points 8} (h : shape X = shape Y) :
    centerCapMin s q X → centerCapMin s q Y := by
  intro hX
  unfold centerCapMin at hX ⊢
  rw [← centerCap_of_shape h q]
  refine ⟨hX.1, ?_⟩
  intro Z hZ
  obtain ⟨Q, σ, hQ⟩ := (shape_eq_iff Y X).mp h.symm
  let Z' : Points 8 := fun i => Q (Z (σ i))
  have hshape : shape Z' = shape Z := shape_comp_orthogonal_perm Q σ Z
  have hZ' : centerCap q Z' := (centerCap_of_shape hshape q).mpr hZ
  have hmin := hX.2 Z' hZ'
  have hEX : Energy (dot (thresholdPot s)) X =
      Energy (dot (thresholdPot s)) Y := energy_dot_eq_of_shape (f := thresholdPot s) h
  have hEZ : Energy (dot (thresholdPot s)) Z' =
      Energy (dot (thresholdPot s)) Z := energy_dot_eq_of_shape (f := thresholdPot s) hshape
  linarith

lemma centerCapMin_of_shape {s q : ℝ} {X Y : Points 8} (h : shape X = shape Y) :
    centerCapMin s q X ↔ centerCapMin s q Y :=
  ⟨centerCapMin_forward_of_shape h, centerCapMin_forward_of_shape h.symm⟩

end Sphere.Work.M574
