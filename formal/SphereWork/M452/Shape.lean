import SphereTasks.Part4
import SphereWork.M452.Geometry

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs
namespace M452Aux

open Sphere.Tasks

variable {n : ℕ}

private theorem double_energy (K : E → E → ℝ) (sym : ∀ x y, K x y = K y x)
    (X : Points n) :
    Energy K X + Energy K X = ∑ i : Fin n, ∑ j : Fin n,
      if i = j then 0 else K (X i) (X j) := by
  have alt : Energy K X = ∑ i : Fin n, ∑ j : Fin n,
      if j < i then K (X i) (X j) else 0 := by
    simp only [Energy, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [sym (X j) (X i)]
  conv => lhs; rhs; rw [alt]
  simp only [Energy, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp
  · simp [h, h.ne', not_lt.mpr h.le]

lemma energy_eq_of_shape_eq {X Y : Points n} (he : shape X = shape Y) (f : ℝ → ℝ) :
    Energy (dot f) X = Energy (dot f) Y := by
  obtain ⟨Q, σ, h⟩ := (shape_eq_iff X Y).mp he
  let F := fun i j : Fin n => if i = j then (0 : ℝ) else dot f (Y i) (Y j)
  have eq : Energy (dot f) X + Energy (dot f) X =
      Energy (dot f) Y + Energy (dot f) Y := by
    have hsym : ∀ x y : E, dot f x y = dot f y x := by
      intro x y; unfold dot; rw [real_inner_comm]
    rw [double_energy (dot f) hsym, double_energy (dot f) hsym]
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, F (σ i) (σ j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [F, Equiv.apply_eq_iff_eq, h, dot, Q.inner_map_map]
      _ = ∑ i : Fin n, ∑ j : Fin n, F (σ i) j :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (F (σ i))
      _ = _ := Equiv.sum_comp σ (fun i => ∑ j : Fin n, F i j)
  rw [← two_mul, ← two_mul] at eq
  exact mul_left_cancel₀ two_ne_zero eq

lemma configuration_of_shape_eq {X Y : Points n} (hx : Configuration X)
    (he : shape X = shape Y) : Configuration Y := by
  obtain ⟨Q, σ, h⟩ := (shape_eq_iff X Y).mp he
  constructor
  · intro i j hij
    have he : X (σ.symm i) = X (σ.symm j) := by
      rw [h (σ.symm i), h (σ.symm j), σ.apply_symm_apply, σ.apply_symm_apply, hij]
    exact σ.symm.injective (hx.1 he)
  · intro j
    have hj := hx.2 (σ.symm j)
    have he : X (σ.symm j) = Q (Y j) := by rw [h (σ.symm j), σ.apply_symm_apply]
    rw [he, Q.norm_map] at hj
    exact hj

lemma preserves_of_range_eq {X Y : Points n} (h : Set.range X = Set.range Y) :
    FullGroup X = FullGroup Y := by
  ext g
  simp [FullGroup, Preserves, h]

lemma range_eq_image_of_perm (X Y : Points n) (Q : O)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i, X i = Q (Y (σ i))) :
    Set.range X = Q '' Set.range Y := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Y (σ i), ⟨σ i, rfl⟩, (h i).symm⟩
  · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
    exact ⟨σ.symm j, by rw [h (σ.symm j), σ.apply_symm_apply]⟩

lemma orbit_image_eq (X Y : Points n) (Q : O)
    (hrange : Set.range X = Q '' Set.range Y) (y : E) :
    orbit (FullGroup X) (Q y) = Q '' orbit (FullGroup Y) y := by
  ext z
  constructor
  · rintro ⟨g, ⟨⟨U, rfl⟩, hpres⟩, rfl⟩
    let V : O := Q.trans (U.trans Q.symm)
    have hVpres : Preserves Y V := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hQu : Q u ∈ Set.range X := by rw [hrange]; exact ⟨u, hu, rfl⟩
        have hUQu : U (Q u) ∈ Set.range X := by
          rw [← hpres]; exact ⟨Q u, hQu, rfl⟩
        rw [hrange] at hUQu
        obtain ⟨v, hv, hQv⟩ := hUQu
        have : V u = v := by
          change Q.symm (U (Q u)) = v
          rw [← hQv, Q.symm_apply_apply]
        rwa [this]
      · intro hw
        have hQw : Q w ∈ Set.range X := by rw [hrange]; exact ⟨w, hw, rfl⟩
        rw [← hpres, hrange] at hQw
        obtain ⟨x, ⟨u, hu, rfl⟩, hUx⟩ := hQw
        refine ⟨u, hu, ?_⟩
        change Q.symm (U (Q u)) = w
        rw [hUx, Q.symm_apply_apply]
    refine ⟨V y, ⟨V, ⟨⟨V, rfl⟩, hVpres⟩, rfl⟩, ?_⟩
    change Q (Q.symm (U (Q y))) = U (Q y)
    exact Q.apply_symm_apply (U (Q y))
  · rintro ⟨w, ⟨g, ⟨⟨V, rfl⟩, hpres⟩, rfl⟩, rfl⟩
    let U : O := Q.symm.trans (V.trans Q)
    have hUpres : Preserves X U := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [hrange] at ha ⊢
        obtain ⟨u, hu, rfl⟩ := ha
        refine ⟨V u, ?_, ?_⟩
        · rw [← hpres]; exact ⟨u, hu, rfl⟩
        · simp [U]
      · intro hx
        rw [hrange] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        rw [← hpres] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        refine ⟨Q u, ?_, ?_⟩
        · rw [hrange]; exact ⟨u, hu, rfl⟩
        · simp [U]
    refine ⟨U, ⟨⟨U, rfl⟩, hUpres⟩, ?_⟩
    simp [U]

lemma hasType_of_shape_eq {X Y : Points n} (hxy : shape X = shape Y)
    (G : Set (E → E)) (L : List ℕ) (h : HasType X G L) : HasType Y G L := by
  obtain ⟨Q, σ, hperm⟩ := (shape_eq_iff X Y).mp hxy
  have hrange : Set.range X = Q '' Set.range Y := range_eq_image_of_perm X Y Q σ hperm
  obtain ⟨⟨R, hR⟩, ⟨p, hp1, hp2⟩⟩ := h
  constructor
  · refine ⟨Q.trans R, ?_⟩
    rw [← hR]
    symm
    apply preserves_of_range_eq
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨σ i, ?_⟩
      change R (Q (Y (σ i))) = R (X i)
      rw [← hperm i]
    · rintro ⟨i, rfl⟩
      refine ⟨σ.symm i, ?_⟩
      change R (X (σ.symm i)) = R (Q (Y i))
      rw [hperm (σ.symm i), σ.apply_symm_apply]
  · refine ⟨fun i => Q.symm (p i), ?_, ?_⟩
    · intro i
      obtain ⟨hmem, hcard⟩ := hp1 i
      constructor
      · rw [hrange] at hmem
        obtain ⟨y, hy, hyq⟩ := hmem
        simpa [← hyq] using hy
      · have horb : orbit (FullGroup X) (p i) = Q '' orbit (FullGroup Y) (Q.symm (p i)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p i))
        rw [← hcard, horb, Set.ncard_image_of_injective _ Q.injective]
    · intro y hy
      have hQy : Q y ∈ Set.range X := by rw [hrange]; exact ⟨y, hy, rfl⟩
      obtain ⟨i, hi, huniq⟩ := hp2 (Q y) hQy
      refine ⟨i, ?_, ?_⟩
      · have horb : orbit (FullGroup X) (p i) = Q '' orbit (FullGroup Y) (Q.symm (p i)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p i))
        have hQmem : Q y ∈ Q '' orbit (FullGroup Y) (Q.symm (p i)) := horb ▸ hi
        exact (Q.injective.mem_set_image).mp hQmem
      · intro j hj
        have horb : orbit (FullGroup X) (p j) = Q '' orbit (FullGroup Y) (Q.symm (p j)) := by
          simpa [Q.apply_symm_apply] using orbit_image_eq X Y Q hrange (Q.symm (p j))
        apply huniq j
        rw [horb]
        exact ⟨y, hj, rfl⟩

lemma hasType_iff_shape_eq {X Y : Points n} (hxy : shape X = shape Y)
    (G : Set (E → E)) (L : List ℕ) : HasType X G L ↔ HasType Y G L :=
  ⟨hasType_of_shape_eq hxy G L, hasType_of_shape_eq hxy.symm G L⟩

lemma rotOrder_of_shape_eq {X Y : Points n} (hxy : shape X = shape Y) (k : ℕ) :
    rotOrder X k ↔ rotOrder Y k := by
  obtain ⟨Q, σ, hperm⟩ := (shape_eq_iff X Y).mp hxy
  have hrange : Set.range X = Q '' Set.range Y := range_eq_image_of_perm X Y Q σ hperm
  have hrangeY : Set.range Y = Q.symm '' Set.range X := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨Q (Y i), ?_, Q.symm_apply_apply (Y i)⟩
      rw [hrange]
      exact ⟨Y i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hrange] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [Q.symm_apply_apply]
      exact hy
  unfold rotOrder
  constructor <;> rintro ⟨hk, R, hR⟩
  · refine ⟨hk, Q.trans R, ?_⟩
    have hr1 : Set.range (fun i => (Q.trans R) (Y i)) =
        R '' (Q '' Set.range Y) := by
      ext z; simp [Set.mem_range, Set.mem_image]
    have hr2 : R '' (Q '' Set.range Y) = R '' Set.range X := by rw [hrange]
    have hr3 : Set.range (fun i => R (X i)) = R '' Set.range X := by
      ext z; simp [Set.mem_range, Set.mem_image]
    rw [Preserves] at hR ⊢
    rw [hr1, hr2, ← hr3]
    exact hR
  · refine ⟨hk, Q.symm.trans R, ?_⟩
    have hr1 : Set.range (fun i => (Q.symm.trans R) (X i)) =
        R '' (Q.symm '' Set.range X) := by
      ext z; simp [Set.mem_range, Set.mem_image]
    have hr2 : R '' (Q.symm '' Set.range X) = R '' Set.range Y := by rw [hrangeY]
    have hr3 : Set.range (fun i => R (Y i)) = R '' Set.range Y := by
      ext z; simp [Set.mem_range, Set.mem_image]
    rw [Preserves] at hR ⊢
    rw [hr1, hr2, ← hr3]
    exact hR

lemma dot_minimum_realizable {f : ℝ → ℝ} (hf : Spectrum f) {X : Points 7}
    (hmin : Minimum (dot f) X) : Realizable X := by
  obtain ⟨V, hV, c, hc⟩ := hf
  refine ⟨V, hV, ?_⟩
  refine ⟨hmin.1, ?_⟩
  intro Y hY
  have hchord (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      chord V x y = V (2 - 2 * ⟪x, y⟫) := by
    rw [chord, norm_sub_sq_real, hx, hy]
    congr 1
    ring
  have hinner_lt {Z : Points 7} (hZ : Configuration Z) {i j : Fin 7} (hij : i < j) :
      ⟪Z i, Z j⟫ < 1 := by
    have hle : ⟪Z i, Z j⟫ ≤ 1 := by
      calc
        ⟪Z i, Z j⟫ ≤ |⟪Z i, Z j⟫| := le_abs_self _
        _ ≤ ‖Z i‖ * ‖Z j‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [hZ.2 i, hZ.2 j]; ring
    have hne : ⟪Z i, Z j⟫ ≠ 1 := by
      intro he
      have hdist : ‖Z i - Z j‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hZ.2 i, hZ.2 j, he]
        ring
      have hzero : Z i - Z j = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hdist
        exact norm_eq_zero.mp this
      have hijeq : Z i = Z j := sub_eq_zero.mp hzero
      exact ne_of_lt hij (hZ.1 hijeq)
    exact lt_of_le_of_ne hle hne
  have hconst (Z : Points 7) (hZ : Configuration Z) :
      Energy (dot f) Z = Energy (chord V) Z + Energy (fun _ _ : E => c) Z := by
    have hstep : Energy (dot f) Z =
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          (chord V (Z i) (Z j) + c) := by
      simp only [Energy, dot]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hlt := hinner_lt hZ hij
      rw [hchord (Z i) (Z j) (hZ.2 i) (hZ.2 j), hc _ hlt]
    rw [hstep]
    simp only [Energy, Finset.sum_add_distrib]
  have h1 := hmin.2 Y hY
  rw [hconst X hmin.1, hconst Y hY] at h1
  have hconstEq : Energy (fun _ _ : E => c) X = Energy (fun _ _ : E => c) Y := rfl
  linarith

end M452Aux
end Sphere.Proofs
