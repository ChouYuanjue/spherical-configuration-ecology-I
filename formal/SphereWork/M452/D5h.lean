import SphereTasks.Part4
import SphereWork.M452.Geometry
import SphereWork.M452.Shape

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs
namespace M452Aux

open Sphere.Tasks

lemma turn_comp_sign (a b s s' h h' : ℝ) (hs : Sign s) (hs' : Sign s') (p : E) :
    turn a s h (turn b s' h' p) = turn (a + s * b) (s * s') (h * h') p := by
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    ext k <;> fin_cases k <;> simp [turn, xyz, Real.cos_add, Real.sin_add] <;> ring

lemma sign_mul {s t : ℝ} (hs : Sign s) (ht : Sign t) : Sign (s * t) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [Sign]

lemma turn_cube_sign (a s t : ℝ) (hs : Sign s) (ht : Sign t) (p : E) :
    turn a s t (turn a s t (turn a s t p)) = turn ((2 + s) * a) s t p := by
  have hss : Sign (s * s) := sign_mul hs hs
  have htt : Sign (t * t) := sign_mul ht ht
  calc
    turn a s t (turn a s t (turn a s t p)) =
        turn (a + s * a) (s * s) (t * t) (turn a s t p) :=
      turn_comp_sign a a s s t t hs hs (turn a s t p)
    _ = turn ((a + s * a) + (s * s) * a) ((s * s) * s) ((t * t) * t) p :=
      turn_comp_sign (a + s * a) a (s * s) s (t * t) t hss hs p
    _ = turn ((2 + s) * a) s t p := by
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have ht2 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
      have hcoef : (a + s * a) + (s * s) * a = (2 + s) * a := by
        rw [hs2]; ring
      have hs3 : (s * s) * s = s := by rw [hs2]; ring
      have ht3 : (t * t) * t = t := by rw [ht2]; ring
      rw [hcoef, hs3, ht3]

lemma turn_e1 (x s h : ℝ) :
    turn x s h (xyz 1 0 0) = xyz (Real.cos x) (Real.sin x) 0 := by
  ext k; fin_cases k <;> simp [turn, xyz]

lemma turn_e2 (x s h : ℝ) :
    turn x s h (xyz 0 1 0) = xyz (-Real.sin x * s) (Real.cos x * s) 0 := by
  ext k; fin_cases k <;> simp [turn, xyz] <;> ring

lemma turn_e3 (x s h : ℝ) :
    turn x s h (xyz 0 0 1) = xyz 0 0 h := by
  ext k; fin_cases k <;> simp [turn, xyz]

lemma D5h_cube_eq_id_imp {h : E → E} (hh : h ∈ D5h)
    (h3 : (fun x => h (h (h x))) = id) : h = id := by
  obtain ⟨j, s, t, hs, ht, rfl⟩ := hh
  let a : ℝ := (j.val : ℝ) * (2 * Real.pi / 5)
  have hcube : ∀ p : E, turn ((2 + s) * a) s t p = p := by
    intro p
    have h3p := congrFun h3 p
    have hc := turn_cube_sign a s t hs ht p
    rw [hc] at h3p
    simpa [a] using h3p
  rcases hs with rfl | rfl
  · -- s = 1
    have e3 := hcube (xyz 0 0 1)
    have ht_eq : t = 1 := by
      have hz := congrArg (fun v : E => v 2) e3
      rw [turn_e3] at hz
      simpa [xyz] using hz
    subst ht_eq
    have e1 := hcube (xyz 1 0 0)
    have hcos : Real.cos (3 * a) = 1 := by
      have hx := congrArg (fun v : E => v 0) e1
      rw [turn_e1] at hx
      have : (3 : ℝ) * a = (2 + (1 : ℝ)) * a := by ring
      rw [← this] at hx
      simpa [xyz] using hx
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (3 * a)).mp hcos
    have hj0 : j = 0 := by
      have hZ : 5 * n = 3 * (j.val : ℤ) := by
        have hreal : (5 : ℝ) * (n : ℝ) = 3 * (j.val : ℝ) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hn' := congrArg (fun x : ℝ => x / Real.pi) hn
          dsimp [a] at hn'
          field_simp [hpi] at hn'
          linarith
        exact_mod_cast hreal
      have hjlt : (j.val : ℤ) < 5 := by exact_mod_cast j.isLt
      have hjnon : (0 : ℤ) ≤ j.val := by exact_mod_cast Nat.zero_le j.val
      fin_cases j <;> omega
    subst hj0
    funext p
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul]
    exact turn_zero_pos p
  · -- s = -1
    exfalso
    have hcube2 : ∀ p : E, turn a (-1) t p = p := by
      intro p
      have h := hcube p
      have hcoef : (2 + (-1 : ℝ)) * a = a := by ring
      rwa [hcoef] at h
    have e2 := hcube2 (xyz 0 1 0)
    have hsin : Real.sin a = 0 := by
      have hx := congrArg (fun v : E => v 0) e2
      rw [turn_e2] at hx
      simpa [xyz] using hx
    have hcos : Real.cos a = -1 := by
      have hy := congrArg (fun v : E => v 1) e2
      rw [turn_e2] at hy
      simp [xyz] at hy
      linarith
    obtain ⟨n, hn⟩ := (Real.sin_eq_zero_iff).mp hsin
    have hZ : 5 * n = 2 * (j.val : ℤ) := by
      have hreal : (5 : ℝ) * (n : ℝ) = 2 * (j.val : ℝ) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hn' := congrArg (fun x : ℝ => x / Real.pi) hn
        dsimp [a] at hn'
        field_simp [hpi] at hn'
        linarith
      exact_mod_cast hreal
    have hjlt : j.val < 5 := j.isLt
    have hjval : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
    rcases hjval with h | h | h | h | h
    · norm_num [a, h] at hcos
    · have hj : (j.val : ℤ) = 1 := by exact_mod_cast h
      omega
    · have hj : (j.val : ℤ) = 2 := by exact_mod_cast h
      omega
    · have hj : (j.val : ℤ) = 3 := by exact_mod_cast h
      omega
    · have hj : (j.val : ℤ) = 4 := by exact_mod_cast h
      omega


-- Conjugation of FullGroup by an orthogonal map (left composition).
lemma mem_fullGroup_comp_left {n : ℕ} {Y : Points n} (L : O) {g : E → E}
    (hg : g ∈ FullGroup (fun i => L (Y i))) :
    ∃ h : O, (h : E → E) ∈ FullGroup Y ∧
      (∀ x : E, g x = L (h (L.symm x))) := by
  obtain ⟨⟨U, rfl⟩, hpres⟩ := hg
  let h : O := (L.trans U).trans L.symm
  refine ⟨h, ?_, ?_⟩
  · refine ⟨⟨h, rfl⟩, ?_⟩
    rw [Preserves] at hpres ⊢
    have hrange : Set.range (fun i => L (Y i)) = L '' Set.range Y := by
      ext z
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨Y i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    have hpres' : U '' (L '' Set.range Y) = L '' Set.range Y := by
      rw [← hrange]; exact hpres
    have himg : (h : E → E) '' Set.range Y =
        L.symm '' (U '' (L '' Set.range Y)) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, rfl⟩ := hy
        refine ⟨U (L (Y i)), ?_, ?_⟩
        · exact ⟨L (Y i), ⟨Y i, ⟨i, rfl⟩, rfl⟩, rfl⟩
        · simp [h]
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨v, hv, rfl⟩ := hw
        obtain ⟨y, hy, rfl⟩ := hv
        obtain ⟨i, rfl⟩ := hy
        exact ⟨Y i, ⟨i, rfl⟩, by simp [h]⟩
    rw [himg, hpres']
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hw
      simpa using hy
    · rintro ⟨i, rfl⟩
      exact ⟨L (Y i), ⟨Y i, ⟨i, rfl⟩, rfl⟩, by simp⟩
  · intro x
    simp [h]

lemma turnO_two_thirds_cube (p : E) :
    (turnO (2 * Real.pi / 3) 1 (Or.inl rfl) : E → E)
      ((turnO (2 * Real.pi / 3) 1 (Or.inl rfl) : E → E)
        ((turnO (2 * Real.pi / 3) 1 (Or.inl rfl) : E → E) p)) = p := by
  have hfun : (turnO (2 * Real.pi / 3) 1 (Or.inl rfl) : E → E) =
      turn (2 * Real.pi / 3) 1 1 := by
    funext p; exact turnO_apply _ _ _ p
  simp only [hfun]
  rw [turn_cube_sign (2 * Real.pi / 3) 1 1 (Or.inl rfl) (Or.inl rfl) p]
  have hcoef : (2 + (1 : ℝ)) * (2 * Real.pi / 3) = 2 * Real.pi := by ring
  rw [hcoef]
  ext k
  fin_cases k <;> simp [turn, xyz, Real.cos_two_pi, Real.sin_two_pi]

lemma turn_two_thirds_ne_id :
    (turnO (2 * Real.pi / 3) 1 (Or.inl rfl) : E → E) ≠ id := by
  intro h
  have := congrArg (fun f : E → E => f (xyz 1 0 0)) h
  change turn (2 * Real.pi / 3) 1 1 (xyz 1 0 0) = xyz 1 0 0 at this
  rw [turn_e1] at this
  have hx := congrArg (fun v : E => v 0) this
  simp [xyz, cos_two_pi_div_three] at hx
  norm_num at hx

lemma not_rotOrder5_of_rotOrder3 {f : ℝ → ℝ} (hf : Spectrum f)
    {X : Points 7} (hmin : Minimum (dot f) X) (h3 : rotOrder X 3)
    (hM442 : M442) : ¬ rotOrder X 5 := by
  intro h5
  have hreal : Realizable X := dot_minimum_realizable hf hmin
  obtain ⟨_, htype⟩ := hM442 X hreal h5
  obtain ⟨⟨Q, hQ⟩, _⟩ := htype
  obtain ⟨_, R, hR⟩ := h3
  let g3O : O := turnO (2 * Real.pi / 3) 1 (Or.inl rfl)
  have hg3_eq : (g3O : E → E) = turn (2 * Real.pi / 3) 1 1 := by
    funext p; exact turnO_apply _ _ _ p
  have hgmem : (g3O : E → E) ∈ FullGroup (fun i => R (X i)) := by
    refine ⟨⟨g3O, rfl⟩, ?_⟩
    rw [hg3_eq]
    exact hR
  let L : O := Q.symm.trans R
  have hLX : (fun i => R (X i)) = fun i => L (Q (X i)) := by
    funext i
    simp [L]
  rw [hLX] at hgmem
  obtain ⟨hO, hhfull, hgexp⟩ := mem_fullGroup_comp_left L hgmem
  have hD : (hO : E → E) ∈ D5h := by
    rw [← hQ]
    exact hhfull
  have hgexp_fun : (g3O : E → E) = L ∘ (hO : E → E) ∘ L.symm := by
    funext x
    exact hgexp x
  have hcube_fun : (fun x => (hO : E → E) ((hO : E → E) ((hO : E → E) x))) = id := by
    funext y
    have hc := turnO_two_thirds_cube (L y)
    change (g3O : E → E) ((g3O : E → E) ((g3O : E → E) (L y))) = L y at hc
    rw [hgexp_fun] at hc
    simp only [Function.comp_apply] at hc
    simp only [L.symm_apply_apply] at hc
    exact L.injective hc
  have hne : (hO : E → E) ≠ id := by
    intro hid
    apply turn_two_thirds_ne_id
    rw [hgexp_fun, hid]
    funext x
    simp
  exact hne (D5h_cube_eq_id_imp hD hcube_fun)

end M452Aux
end Sphere.Proofs
