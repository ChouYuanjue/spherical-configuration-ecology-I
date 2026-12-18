import SphereStatements
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp

set_option maxHeartbeats 10000000

/-!
# Finite group-action facts for the group `C2v` on eight points

This file isolates the combinatorial and elementary geometric input needed for
the `C2v [2,2,2,2]` exclusion in M819: if a configuration of eight points has
full symmetry group `C2v` and four two-point orbits, then one of the two
reflections in `C2v` fixes at least four of the eight points.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Classical Filter Topology

namespace Sphere.Proofs.M819Group

open Sphere

/-! ## The four elements of `C2v` -/

/-- Coordinate vector with entries `x, y, z`. -/
def e3 (x y z : ℝ) : E := xyz x y z

def px (v : E) : E := xyz (-v 0) (v 1) (v 2)
def py (v : E) : E := xyz (v 0) (-v 1) (v 2)
def pz (v : E) : E := xyz (-v 0) (-v 1) (v 2)

lemma C2v_eq : C2v = ({id, px, py, pz} : Set (E → E)) := by
  have h0 : (turn 0 1 1 : E → E) = id := by
    funext v; apply PiLp.ext; intro i; fin_cases i <;> simp [turn, xyz]
  have hpx : (turn Real.pi (-1) 1 : E → E) = px := by
    funext v; simp [px, turn, xyz]
  have hpy : (turn 0 (-1) 1 : E → E) = py := by
    funext v; simp [py, turn, xyz]
  have hpz : (turn Real.pi 1 1 : E → E) = pz := by
    funext v; simp [pz, turn, xyz]
  ext g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    fin_cases j <;> rcases hs with rfl | rfl <;> simp [h0, hpx, hpy, hpz]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, Or.inl rfl, by simp [h0]⟩
    · exact ⟨1, -1, Or.inr rfl, by simp [hpx]⟩
    · exact ⟨0, -1, Or.inr rfl, by simp [hpy]⟩
    · exact ⟨1, 1, Or.inl rfl, by simp [hpz]⟩

lemma id_mem_C2v : (id : E → E) ∈ C2v := by rw [C2v_eq]; simp
lemma px_mem_C2v : px ∈ C2v := by rw [C2v_eq]; simp
lemma py_mem_C2v : py ∈ C2v := by rw [C2v_eq]; simp
lemma pz_mem_C2v : pz ∈ C2v := by rw [C2v_eq]; simp

lemma px_apply (v : E) : px v = xyz (-v 0) (v 1) (v 2) := rfl
lemma py_apply (v : E) : py v = xyz (v 0) (-v 1) (v 2) := rfl
lemma pz_apply (v : E) : pz v = xyz (-v 0) (-v 1) (v 2) := rfl

lemma px_px (v : E) : px (px v) = v := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [px, xyz]
lemma py_py (v : E) : py (py v) = v := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [py, xyz]
lemma pz_pz (v : E) : pz (pz v) = v := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [pz, xyz]

lemma px_py (v : E) : px (py v) = pz v := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [px, py, pz, xyz]
lemma py_px (v : E) : py (px v) = pz v := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [px, py, pz, xyz]
lemma px_pz (v : E) : px (pz v) = py v := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [px, py, pz, xyz]
lemma pz_px (v : E) : pz (px v) = py v := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [px, py, pz, xyz]
lemma py_pz (v : E) : py (pz v) = px v := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [px, py, pz, xyz]
lemma pz_py (v : E) : pz (py v) = px v := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [px, py, pz, xyz]

lemma orbit_C2v_eq (x : E) : orbit C2v x = {x, px x, py x, pz x} := by
  rw [C2v_eq]
  ext y
  simp only [orbit, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨id, by simp, rfl⟩
    · exact ⟨px, by simp, rfl⟩
    · exact ⟨py, by simp, rfl⟩
    · exact ⟨pz, by simp, rfl⟩

/-- The three nonidentity elements of `C2v` have orbit size two through `x`
exactly when precisely one of them fixes `x`. -/
lemma unique_fixer_of_orbit_ncard_two (x : E)
    (h2 : (orbit C2v x).ncard = 2) :
    (px x = x ∧ py x ≠ x ∧ pz x ≠ x) ∨
    (px x ≠ x ∧ py x = x ∧ pz x ≠ x) ∨
    (px x ≠ x ∧ py x ≠ x ∧ pz x = x) := by
  have hEq := orbit_C2v_eq x
  by_cases hpx : px x = x
  · by_cases hpy : py x = x
    · have hpz : pz x = x := by rw [← px_py x, hpy, hpx]
      have hsingle : orbit C2v x = {x} := by
        rw [hEq, hpx, hpy, hpz]
        ext y; simp
      rw [hsingle, Set.ncard_singleton] at h2
      norm_num at h2
    · by_cases hpz : pz x = x
      · -- px and pz fix, hence py fixes too
        have hpy' : py x = x := by rw [← px_pz x, hpz, hpx]
        exact absurd hpy' hpy
      · exact Or.inl ⟨hpx, hpy, hpz⟩
  · by_cases hpy : py x = x
    · by_cases hpz : pz x = x
      · have hpx' : px x = x := by rw [← py_pz x, hpz, hpy]
        exact absurd hpx' hpx
      · exact Or.inr (Or.inl ⟨hpx, hpy, hpz⟩)
    · by_cases hpz : pz x = x
      · exact Or.inr (Or.inr ⟨hpx, hpy, hpz⟩)
      · -- none fixes: the orbit has four distinct elements
        have hxy : px x ≠ py x := by
          intro h
          have h1 := congrArg px h
          rw [px_px, px_py] at h1
          exact hpz h1.symm
        have hxz : px x ≠ pz x := by
          intro h
          have h1 := congrArg px h
          rw [px_px, px_pz] at h1
          exact hpy h1.symm
        have hyz : py x ≠ pz x := by
          intro h
          have h1 := congrArg py h
          rw [py_py, py_pz] at h1
          exact hpx h1.symm
        have hxpx : x ≠ px x := fun h => hpx h.symm
        have hxpy : x ≠ py x := fun h => hpy h.symm
        have hxpz : x ≠ pz x := fun h => hpz h.symm
        have h4 : (orbit C2v x).ncard = 4 := by
          rw [hEq]
          rw [Set.ncard_insert_of_notMem (by simp [hxpx, hxpy, hxpz]),
              Set.ncard_insert_of_notMem (by simp [hxy, hxz]),
              Set.ncard_insert_of_notMem (by simp [hyz]),
              Set.ncard_singleton]
        norm_num [h4] at h2


/-! ## Fixed-point sets and orbit facts -/

section Counting
variable {n : ℕ}

/-- Points of the configuration fixed by an arbitrary self-map `f` of `E`. -/
def fixSet (Y : Points n) (f : E → E) : Set E :=
  {x | x ∈ Set.range Y ∧ f x = x}

lemma fixSet_eq_image (Y : Points n) (f : E → E) :
    fixSet Y f = Y '' {i : Fin n | f (Y i) = Y i} := by
  ext x
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨⟨i, rfl⟩, h⟩

lemma fixSet_ncard_eq_filter (Y : Points n) (hY : Function.Injective Y) (f : E → E) :
    (fixSet Y f).ncard = (Finset.univ.filter (fun i : Fin n => f (Y i) = Y i)).card := by
  classical
  rw [fixSet_eq_image, Set.ncard_image_of_injective _ hY]
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext i
  simp

lemma fullGroup_comp_mem {X : Points n} {f g : E → E}
    (hf : f ∈ FullGroup X) (hg : g ∈ FullGroup X) :
    (f ∘ g) ∈ FullGroup X := by
  obtain ⟨⟨U, hU⟩, hpU⟩ := hf
  obtain ⟨⟨V, hV⟩, hpV⟩ := hg
  refine ⟨⟨V.trans U, ?_⟩, ?_⟩
  · funext x
    change U (V x) = f (g x)
    rw [← hU, ← hV]
  · have hpU' : Preserves X (U : E → E) := by
      rw [hU]; exact hpU
    have hpV' : Preserves X (V : E → E) := by
      rw [hV]; exact hpV
    have hfg : f ∘ g = (U ∘ V : E → E) := by
      funext x
      change f (g x) = U (V x)
      rw [← hU, ← hV]
    rw [hfg]
    unfold Preserves at hpU' hpV' ⊢
    rw [Set.image_comp, hpV', hpU']

lemma fullGroup_symm_mem {X : Points n} {g : E → E} (hg : g ∈ FullGroup X) :
    ∃ ginv ∈ FullGroup X, (∀ x, ginv (g x) = x) ∧ (∀ x, g (ginv x) = x) := by
  obtain ⟨⟨U, hU⟩, hpU⟩ := hg
  have hpU' : Preserves X (U : E → E) := by
    rw [hU]; exact hpU
  refine ⟨(U.symm : E → E), ?_, ?_, ?_⟩
  · refine ⟨⟨U.symm, rfl⟩, ?_⟩
    unfold Preserves at hpU' ⊢
    calc (U.symm : E → E) '' Set.range X
        = (U.symm : E → E) '' ((U : E → E) '' Set.range X) := by rw [hpU']
      _ = ((U.symm : E → E) ∘ (U : E → E)) '' Set.range X := by rw [Set.image_comp]
      _ = Set.range X := by simp
  · intro x
    have hgx : g x = U x := by rw [← hU]
    rw [hgx, U.symm_apply_apply]
  · intro x
    have hgx : g (U.symm x) = U (U.symm x) := by rw [← hU]
    rw [hgx, U.apply_symm_apply]

/-- Two points in the same orbit under the full symmetry group have the same orbit. -/
lemma orbit_eq_of_mem_fullGroup {X : Points n} {x y : E}
    (h : y ∈ orbit (FullGroup X) x) :
    orbit (FullGroup X) y = orbit (FullGroup X) x := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨ginv, hginv, hleft, hright⟩ := fullGroup_symm_mem hg
  ext z
  constructor
  · rintro ⟨h1, hh1, hz⟩
    refine ⟨h1 ∘ g, fullGroup_comp_mem hh1 hg, ?_⟩
    simp only [Function.comp_apply]
    exact hz
  · rintro ⟨h2, hh2, hz⟩
    refine ⟨h2 ∘ ginv, fullGroup_comp_mem hh2 hginv, ?_⟩
    simp only [Function.comp_apply]
    rw [hleft x]
    exact hz

lemma orbit_ncard_eq_of_orbitSizes {X : Points n} {sizes : List ℕ}
    (h : OrbitSizes X (FullGroup X) sizes) {x : E} (hx : x ∈ Set.range X) :
    ∃ i : Fin sizes.length, (orbit (FullGroup X) x).ncard = sizes.get i := by
  obtain ⟨p, hp, huniq⟩ := h
  obtain ⟨i, hxi, -⟩ := huniq x hx
  refine ⟨i, ?_⟩
  rw [orbit_eq_of_mem_fullGroup hxi, (hp i).2]

/-- The sum of the three fixed-point counts of `px, py, pz` is the number of points,
provided every point has exactly one nonidentity fixer. -/
lemma sum_fixSet_ncard_eq_eight {Y : Points 8} (hY : Function.Injective Y)
    (hfix : ∀ x ∈ Set.range Y,
      (px x = x ∧ py x ≠ x ∧ pz x ≠ x) ∨
      (px x ≠ x ∧ py x = x ∧ pz x ≠ x) ∨
      (px x ≠ x ∧ py x ≠ x ∧ pz x = x)) :
    (fixSet Y px).ncard + (fixSet Y py).ncard + (fixSet Y pz).ncard = 8 := by
  classical
  rw [fixSet_ncard_eq_filter Y hY, fixSet_ncard_eq_filter Y hY, fixSet_ncard_eq_filter Y hY]
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin 8,
      (if px (Y i) = Y i then 1 else 0) + (if py (Y i) = Y i then 1 else 0) +
        (if pz (Y i) = Y i then 1 else 0) = 1 := by
    intro i
    have hi := hfix (Y i) ⟨i, rfl⟩
    rcases hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp

end Counting


/-! ## Parity of fixed-point counts for involutions -/

lemma even_fixSet_ncard_of_preserves {Y : Points 8} (hY : Function.Injective Y)
    {f : E → E} (hinv : ∀ x, f (f x) = x) (hpres : Preserves Y f) :
    Even (fixSet Y f).ncard := by
  classical
  have hmem : ∀ i : Fin 8, ∃ j, Y j = f (Y i) := by
    intro i
    have : f (Y i) ∈ f '' Set.range Y := ⟨Y i, ⟨i, rfl⟩, rfl⟩
    rw [hpres] at this
    exact this
  let σ : Fin 8 → Fin 8 := fun i => Classical.choose (hmem i)
  have hσ : ∀ i, Y (σ i) = f (Y i) := fun i => Classical.choose_spec (hmem i)
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    have h1 : f (Y i) = f (Y j) := by rw [← hσ i, ← hσ j, hij]
    have h2 : f (f (Y i)) = f (f (Y j)) := congrArg f h1
    rw [hinv, hinv] at h2
    exact hY h2
  have hσσ : ∀ i, σ (σ i) = i := by
    intro i
    apply hY
    rw [hσ (σ i), hσ i, hinv]
  have hiter : σ^[2] = id := by
    funext i
    change σ (σ i) = i
    exact hσσ i
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := σ) (p := 2) (n := 1) hiter
  have hcard_fixed : Fintype.card (Function.fixedPoints σ) =
      (Finset.univ.filter (fun i : Fin 8 => σ i = i)).card := by
    have h : Fintype.card (Function.fixedPoints σ) =
        Fintype.card {i : Fin 8 // σ i = i} := rfl
    rw [h]
    rw [Fintype.card_subtype]
  have hfilter_eq : (Finset.univ.filter (fun i : Fin 8 => f (Y i) = Y i)) =
      (Finset.univ.filter (fun i : Fin 8 => σ i = i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      apply hY
      rw [hσ i, h]
    · intro h
      rw [← hσ i, h]
  rw [fixSet_ncard_eq_filter Y hY f, hfilter_eq, ← hcard_fixed]
  have hzero : Fintype.card (Fin 8) ≡ 0 [MOD 2] := by
    rw [Fintype.card_fin]
    norm_num [Nat.ModEq]
  have hc : Fintype.card (Function.fixedPoints σ) ≡ 0 [MOD 2] :=
    hmod.symm.trans hzero
  exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp hc)

/-! ## Elementary facts about the half-turn `pz` -/

lemma inner_fin3 (x y : E) : ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

def basis (i : Fin 3) : E := EuclideanSpace.single i (1:ℝ)

lemma basis_coord (i : Fin 3) (x : E) : ⟪x, basis i⟫ = x i := by
  rw [real_inner_comm]
  simp [basis, EuclideanSpace.inner_single_left]

lemma basis_norm (i : Fin 3) : ‖basis i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, basis_coord]
  simp [basis]

lemma basis_ne_neg (i : Fin 3) : basis i ≠ -basis i := by
  intro h
  have := congrArg (fun v : E => v i) h
  simp [basis] at this
  norm_num at this

lemma pz_eq_halfTurn : pz = halfTurn (basis 2) := by
  funext x
  apply PiLp.ext
  intro k
  have hinner : ⟪x, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫ = x 2 := by
    simpa [basis] using basis_coord 2 x
  fin_cases k
  · simp [pz, halfTurn, hinner, basis, xyz]
  · simp [pz, halfTurn, hinner, basis, xyz]
  · simp [pz, halfTurn, hinner, basis, xyz]
    ring

lemma halfTurn_fixed_eq_iff {u x : E} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) :
    halfTurn u x = x → x = u ∨ x = -u := by
  intro h
  have hcoef : x = ⟪x, u⟫ • u := by
    apply PiLp.ext
    intro k
    have hc := congrArg (fun v : E => v k) h
    simp only [halfTurn, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
    simp only [PiLp.smul_apply, smul_eq_mul]
    linarith
  have hnorm : |⟪x, u⟫| = 1 := by
    have hn := congrArg norm hcoef
    rw [hx, norm_smul, hu, mul_one, Real.norm_eq_abs] at hn
    exact hn.symm
  have hc : ⟪x, u⟫ = 1 ∨ ⟪x, u⟫ = -1 := by
    have := abs_eq_abs.mp (show |⟪x, u⟫| = |(1:ℝ)| by simpa using hnorm)
    simpa using this
  rcases hc with hc | hc
  · left
    rw [hcoef, hc, one_smul]
  · right
    rw [hcoef, hc]
    simp

lemma pz_fixSet_ncard_le_two {Y : Points 8} (hY : Configuration Y) :
    (fixSet Y pz).ncard ≤ 2 := by
  have hsub : fixSet Y pz ⊆ ({basis 2, -basis 2} : Set E) := by
    rintro x ⟨⟨i, rfl⟩, hfix⟩
    have hfix' : halfTurn (basis 2) (Y i) = Y i := by
      rwa [← pz_eq_halfTurn]
    have hres := halfTurn_fixed_eq_iff (u := basis 2) (x := Y i)
      (basis_norm 2) (hY.2 i) hfix'
    simpa using hres
  calc (fixSet Y pz).ncard ≤ ({basis 2, -basis 2} : Set E).ncard :=
        Set.ncard_le_ncard hsub
    _ = 2 := by
        rw [Set.ncard_pair]
        exact basis_ne_neg 2


/-! ## Conjugation by an orthogonal map -/

section Conjugation
variable {n : ℕ}

def conjFun (Q : O) (g : E → E) : E → E := fun y => Q (g (Q.symm y))

lemma conjFun_conjFun_symm (Q : O) (g : E → E) :
    conjFun Q (conjFun Q.symm g) = g := by
  funext x
  simp [conjFun]

lemma conjFun_symm_conjFun (Q : O) (g : E → E) :
    conjFun Q.symm (conjFun Q g) = g := by
  funext x
  simp [conjFun]

lemma range_rotate (Q : O) (X : Points n) :
    Set.range (fun i => Q (X i)) = Q '' Set.range X := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨X i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

lemma preserves_conj_down (Q : O) {X : Points n} {g : E → E}
    (hg : Preserves (fun i => Q (X i)) g) :
    Preserves X (conjFun Q.symm g) := by
  have hY : Set.range (fun i => Q (X i)) = Q '' Set.range X := range_rotate Q X
  have hg' : g '' (Q '' Set.range X) = Q '' Set.range X := by
    simpa [Preserves, hY] using hg
  unfold Preserves
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change Q.symm (g (Q x)) ∈ Set.range X
    have hmem : g (Q x) ∈ Q '' Set.range X := by
      rw [← hg']
      exact ⟨Q x, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, hy, hgy⟩ := hmem
    have heq : Q.symm (g (Q x)) = y := by
      rw [← hgy, Q.symm_apply_apply]
    rw [heq]
    exact hy
  · intro hz
    have hmem : Q z ∈ Q '' Set.range X := ⟨z, hz, rfl⟩
    rw [← hg'] at hmem
    obtain ⟨w, hw, hgw⟩ := hmem
    obtain ⟨y, hy, rfl⟩ := hw
    refine ⟨y, hy, ?_⟩
    change Q.symm (g (Q y)) = z
    rw [hgw, Q.symm_apply_apply]

lemma preserves_conj_up (Q : O) {X : Points n} (U : O)
    (hU : Preserves X (U : E → E)) :
    Preserves (fun i => Q (X i)) (conjFun Q (U : E → E)) := by
  have hY : Set.range (fun i => Q (X i)) = Q '' Set.range X := range_rotate Q X
  have hX : (U : E → E) '' Set.range X = Set.range X := hU
  unfold Preserves
  rw [hY]
  ext z
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    simp only [conjFun, Q.symm_apply_apply]
    refine ⟨U x, ?_, rfl⟩
    rw [← hX]
    exact ⟨x, hx, rfl⟩
  · intro hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hxpre : U.symm x ∈ Set.range X := by
      have hmem : x ∈ (U : E → E) '' Set.range X := by
        rw [hX]; exact hx
      obtain ⟨a, ha, hUa⟩ := hmem
      have : a = U.symm x := by
        rw [← hUa]; simp
      rwa [this] at ha
    refine ⟨Q (U.symm x), ⟨U.symm x, hxpre, rfl⟩, ?_⟩
    simp only [conjFun, Q.symm_apply_apply, U.apply_symm_apply]

lemma conjFun_mem_fullGroup_down (Q : O) {X : Points n} {g : E → E}
    (hg : g ∈ FullGroup (fun i => Q (X i))) :
    conjFun Q.symm g ∈ FullGroup X := by
  obtain ⟨⟨R, hR⟩, hRpres⟩ := hg
  have hRpres' : Preserves (fun i => Q (X i)) (R : E → E) := by
    rw [hR]; exact hRpres
  let V : O := Q.trans (R.trans Q.symm)
  have hVfun : (V : E → E) = conjFun Q.symm g := by
    funext x
    change Q.symm (R (Q x)) = Q.symm (g (Q x))
    rw [hR]
  have hVpres : Preserves X (V : E → E) := by
    have hVeq : (V : E → E) = conjFun Q.symm (R : E → E) := by
      funext x; rfl
    rw [hVeq]
    exact preserves_conj_down (X := X) Q hRpres'
  refine ⟨⟨V, hVfun⟩, ?_⟩
  rwa [← hVfun]

lemma conjFun_mem_fullGroup_up (Q : O) {X : Points n} {g : E → E}
    (hg : g ∈ FullGroup X) :
    conjFun Q g ∈ FullGroup (fun i => Q (X i)) := by
  obtain ⟨⟨R, hR⟩, hRpres⟩ := hg
  have hRpres' : Preserves X (R : E → E) := by
    rw [hR]; exact hRpres
  let H : O := Q.symm.trans (R.trans Q)
  have hHfun : (H : E → E) = conjFun Q g := by
    funext y
    change Q (R (Q.symm y)) = Q (g (Q.symm y))
    rw [hR]
  have hHpres : Preserves (fun i => Q (X i)) (H : E → E) := by
    have hHeq : (H : E → E) = conjFun Q (R : E → E) := by
      funext y; rfl
    rw [hHeq]
    exact preserves_conj_up Q R hRpres'
  refine ⟨⟨H, hHfun⟩, ?_⟩
  rwa [← hHfun]

lemma orbit_rotate (Q : O) (X : Points n) (x : E) :
    orbit (FullGroup (fun i => Q (X i))) (Q x) = Q '' orbit (FullGroup X) x := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    let h := conjFun Q.symm g
    have hh : h ∈ FullGroup X := conjFun_mem_fullGroup_down Q hg
    refine ⟨h x, ⟨h, hh, rfl⟩, ?_⟩
    simp only [h, conjFun]
    rw [Q.apply_symm_apply]
    simp
  · rintro ⟨z, ⟨h, hh, rfl⟩, rfl⟩
    let g := conjFun Q h
    have hg : g ∈ FullGroup (fun i => Q (X i)) := conjFun_mem_fullGroup_up Q hh
    refine ⟨g, hg, ?_⟩
    simp only [g, conjFun]
    rw [Q.symm_apply_apply]

lemma orbitSizes_rotate (Q : O) {X : Points n} {L : List ℕ}
    (h : OrbitSizes X (FullGroup X) L) :
    OrbitSizes (fun i => Q (X i)) (FullGroup (fun i => Q (X i))) L := by
  obtain ⟨p, hp, huniq⟩ := h
  let Y : Points n := fun i => Q (X i)
  have hrange : Set.range Y = Q '' Set.range X := range_rotate Q X
  refine ⟨fun i => Q (p i), ?_, ?_⟩
  · intro i
    constructor
    · obtain ⟨j, hj⟩ := (hp i).1
      exact ⟨j, by show Q (X j) = Q (p i); rw [hj]⟩
    · rw [show (fun i => Q (p i)) i = Q (p i) from rfl, orbit_rotate Q X (p i),
        Set.ncard_image_of_injective _ Q.injective]
      exact (hp i).2
  · intro y hy
    rw [hrange] at hy
    obtain ⟨x, hxX, rfl⟩ := hy
    obtain ⟨i, hxi, -⟩ := huniq x hxX
    refine ⟨i, ?_, ?_⟩
    · change Q x ∈ orbit (FullGroup Y) (Q (p i))
      rw [orbit_rotate Q X (p i)]
      exact ⟨x, hxi, rfl⟩
    · intro j hj
      apply (huniq x hxX).unique ?_ hxi
      change Q x ∈ orbit (FullGroup Y) (Q (p j)) at hj
      rw [orbit_rotate Q X (p j)] at hj
      obtain ⟨z, hz, hQz⟩ := hj
      have hzx : z = x := Q.injective hQz
      rwa [hzx] at hz

/-! ## Reflection conjugation and fixed points -/

lemma reflection_conj (Q : O) (v x : E) :
    Q.symm (reflection v (Q x)) = reflection (Q.symm v) x := by
  unfold reflection
  have hinner : ⟪Q x, v⟫ = ⟪x, Q.symm v⟫ := by
    conv_lhs => rw [← Q.apply_symm_apply v]
    rw [Q.inner_map_map]
  simp only [map_sub, map_smul, hinner]
  rw [Q.symm_apply_apply]

lemma mirror_conj_down (Q : O) {X : Points n} {v : E}
    (hm : Mirror (fun i => Q (X i)) v) :
    Mirror X (Q.symm v) := by
  refine ⟨by rw [Q.symm.norm_map]; exact hm.1, ?_⟩
  have hY : Set.range (fun i => Q (X i)) = Q '' Set.range X := range_rotate Q X
  have hm' : reflection v '' (Q '' Set.range X) = Q '' Set.range X := by
    simpa [Preserves, hY] using hm.2
  have hQQ : Q.symm '' (Q '' Set.range X) = Set.range X := by
    rw [← Set.image_comp]
    simp
  unfold Preserves
  calc reflection (Q.symm v) '' Set.range X
      = reflection (Q.symm v) '' (Q.symm '' (Q '' Set.range X)) := by rw [hQQ]
    _ = (reflection (Q.symm v) ∘ Q.symm) '' (Q '' Set.range X) := by
          rw [Set.image_comp]
    _ = (Q.symm ∘ reflection v) '' (Q '' Set.range X) := by
          congr 1
          funext z
          simp only [Function.comp_apply]
          simpa using (reflection_conj Q v (Q.symm z)).symm
    _ = Q.symm '' (reflection v '' (Q '' Set.range X)) := by
          rw [Set.image_comp]
    _ = Q.symm '' (Q '' Set.range X) := by rw [hm']
    _ = Set.range X := hQQ

lemma fixed_conj_down (Q : O) {X : Points n} {v : E} :
    fixed X (Q.symm v) = Q.symm '' fixed (fun i => Q (X i)) v := by
  have hrange : Q.symm '' Set.range (fun i => Q (X i)) = Set.range X := by
    have h := range_rotate Q X
    rw [h]
    rw [← Set.image_comp]
    simp
  ext x
  constructor
  · rintro ⟨hx, hfix⟩
    have hmem : Q x ∈ Set.range (fun i => Q (X i)) := by
      rw [range_rotate]
      exact ⟨x, hx, rfl⟩
    refine ⟨Q x, ⟨hmem, ?_⟩, Q.symm_apply_apply x⟩
    have h := congrArg Q hfix
    rw [← reflection_conj Q v x] at h
    simpa using h
  · rintro ⟨y, ⟨hy, hfix⟩, rfl⟩
    have hxX : Q.symm y ∈ Set.range X := by
      rw [← hrange]
      exact ⟨y, hy, rfl⟩
    refine ⟨hxX, ?_⟩
    have h := reflection_conj Q v (Q.symm y)
    simpa [hfix] using h.symm

lemma mirror_fixed_ncard_down (Q : O) {X : Points n} {v : E}
    (hm : Mirror (fun i => Q (X i)) v) :
    Mirror X (Q.symm v) ∧
      (fixed X (Q.symm v)).ncard = (fixed (fun i => Q (X i)) v).ncard := by
  refine ⟨mirror_conj_down Q hm, ?_⟩
  rw [fixed_conj_down, Set.ncard_image_of_injective _ Q.symm.injective]

end Conjugation


/-! ## The two reflections in `C2v` and the fixed-point counting theorem -/

lemma reflection_basis_zero : reflection (basis 0) = px := by
  funext x
  rw [reflection, basis_coord]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [px, basis, xyz] <;> ring

lemma reflection_basis_one : reflection (basis 1) = py := by
  funext x
  rw [reflection, basis_coord]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [py, basis, xyz] <;> ring

theorem exists_reflection_fixes_four_of_fullGroup_eq
    {Y : Points 8} (hY : Configuration Y) (hG : FullGroup Y = C2v)
    (hOrb : OrbitSizes Y (FullGroup Y) [2,2,2,2]) :
    ∃ u : E, ‖u‖ = 1 ∧ Preserves Y (reflection u) ∧ 4 ≤ (fixed Y u).ncard := by
  classical
  have hOrb2 : ∀ x ∈ Set.range Y, (orbit C2v x).ncard = 2 := by
    intro x hx
    obtain ⟨i, hi⟩ := orbit_ncard_eq_of_orbitSizes hOrb hx
    rw [hG] at hi
    have hget : ([2,2,2,2] : List ℕ).get i = 2 := by
      fin_cases i <;> rfl
    rwa [hget] at hi
  have hfix : ∀ x ∈ Set.range Y,
      (px x = x ∧ py x ≠ x ∧ pz x ≠ x) ∨
      (px x ≠ x ∧ py x = x ∧ pz x ≠ x) ∨
      (px x ≠ x ∧ py x ≠ x ∧ pz x = x) := by
    intro x hx
    exact unique_fixer_of_orbit_ncard_two x (hOrb2 x hx)
  have hsum := sum_fixSet_ncard_eq_eight hY.1 hfix
  have hpx_mem : px ∈ FullGroup Y := by rw [hG]; exact px_mem_C2v
  have hpy_mem : py ∈ FullGroup Y := by rw [hG]; exact py_mem_C2v
  have heven_px : Even (fixSet Y px).ncard :=
    even_fixSet_ncard_of_preserves hY.1 px_px hpx_mem.2
  have heven_py : Even (fixSet Y py).ncard :=
    even_fixSet_ncard_of_preserves hY.1 py_py hpy_mem.2
  have hpz_le : (fixSet Y pz).ncard ≤ 2 := pz_fixSet_ncard_le_two hY
  have hbig : 4 ≤ (fixSet Y px).ncard ∨ 4 ≤ (fixSet Y py).ncard := by
    by_contra h
    push_neg at h
    obtain ⟨a, ha⟩ := heven_px
    obtain ⟨b, hb⟩ := heven_py
    omega
  rcases hbig with hpx4 | hpy4
  · refine ⟨basis 0, basis_norm 0, ?_, ?_⟩
    · rw [reflection_basis_zero]
      exact hpx_mem.2
    · have : fixed Y (basis 0) = fixSet Y px := by
        unfold fixed fixSet
        rw [reflection_basis_zero]
      rwa [this]
  · refine ⟨basis 1, basis_norm 1, ?_, ?_⟩
    · rw [reflection_basis_one]
      exact hpy_mem.2
    · have : fixed Y (basis 1) = fixSet Y py := by
        unfold fixed fixSet
        rw [reflection_basis_one]
      rwa [this]

/-- The main content of this file: `HasType X C2v [2,2,2,2]` forces a mirror
of `X` fixing at least four of the eight points. -/
theorem exists_reflection_fixes_four_of_hasType
    {X : Points 8} (hX : Configuration X) (hType : HasType X C2v [2,2,2,2]) :
    ∃ u : E, ‖u‖ = 1 ∧ Preserves X (reflection u) ∧ 4 ≤ (fixed X u).ncard := by
  obtain ⟨⟨Q, hQ⟩, hOrbX⟩ := hType
  let Y : Points 8 := fun i => Q (X i)
  have hYconf : Configuration Y := by
    refine ⟨fun i j h => hX.1 (Q.injective h), fun i => ?_⟩
    show ‖Q (X i)‖ = 1
    rw [Q.norm_map]
    exact hX.2 i
  have hOrbY : OrbitSizes Y (FullGroup Y) [2,2,2,2] := orbitSizes_rotate Q hOrbX
  obtain ⟨v, hvnorm, hvpres, hvfour⟩ :=
    exists_reflection_fixes_four_of_fullGroup_eq hYconf hQ hOrbY
  have hm : Mirror Y v := ⟨hvnorm, hvpres⟩
  obtain ⟨hmX, hncard⟩ := mirror_fixed_ncard_down Q hm
  refine ⟨Q.symm v, hmX.1, hmX.2, ?_⟩
  rw [hncard]
  exact hvfour


/-! ## Persistence of a four-point-fixed mirror under limits -/

section Persistence
variable {n : ℕ}

lemma tendsto_coord_of_dist_tendsto {N : ℕ} {X : ℕ → Points N} {X0 : Points N}
    (h : Tendsto (fun n => dist (X n) X0) atTop (𝓝 0)) (i : Fin N) :
    Tendsto (fun n => X n i) atTop (𝓝 (X0 i)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h
  exact (dist_pi_le_iff (X := fun _ : Fin N => E) (f := X n) (g := X0)
    (r := dist (X n) X0) dist_nonneg).mp le_rfl i

lemma continuous_reflection_pair : Continuous (fun p : E × E => reflection p.2 p.1) := by
  unfold reflection
  fun_prop

/-- If `X0` has no mirror fixing at least four points, then all sufficiently
close configurations avoid the type `C2v [2,2,2,2]`. -/
theorem exists_delta_not_hasType_of_no_four_fixed
    {X0 : Points 8} (hX0 : Configuration X0)
    (hno : ∀ u : E, ‖u‖ = 1 → (fixed X0 u).ncard < 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : Points 8, Configuration X →
      dist X X0 < δ → ¬ HasType X C2v [2,2,2,2] := by
  classical
  by_contra h
  push Not at h
  let X : ℕ → Points 8 := fun n =>
    Classical.choose (h (1 / ((n : ℝ) + 1)) (by positivity))
  have hXspec : ∀ n, Configuration (X n) ∧ dist (X n) X0 < 1 / ((n : ℝ) + 1) ∧
      HasType (X n) C2v [2,2,2,2] := fun n =>
    Classical.choose_spec (h (1 / ((n : ℝ) + 1)) (by positivity))
  let u : ℕ → E := fun n =>
    Classical.choose (exists_reflection_fixes_four_of_hasType (hXspec n).1 (hXspec n).2.2)
  have huspec : ∀ n, ‖u n‖ = 1 ∧ Preserves (X n) (reflection (u n)) ∧
      4 ≤ (fixed (X n) (u n)).ncard := fun n =>
    Classical.choose_spec (exists_reflection_fixes_four_of_hasType (hXspec n).1 (hXspec n).2.2)
  let F : ℕ → Finset (Fin 8) := fun n =>
    Finset.univ.filter (fun i : Fin 8 => reflection (u n) (X n i) = X n i)
  have hFcard : ∀ n, 4 ≤ (F n).card := by
    intro n
    have h1 := (huspec n).2.2
    have h2 : (fixed (X n) (u n)).ncard = (F n).card := by
      simpa [F, fixed, fixSet] using
        fixSet_ncard_eq_filter (X n) (hXspec n).1.1 (reflection (u n))
    omega
  have hfreq : ∃ᶠ n in atTop, ∃ S : Finset (Fin 8), F n = S :=
    Filter.Eventually.frequently (Filter.Eventually.of_forall (fun n => ⟨F n, rfl⟩))
  obtain ⟨S, hSfreq⟩ := Filter.frequently_exists.mp hfreq
  obtain ⟨φ, hφmono, hφeq⟩ := Filter.extraction_of_frequently_atTop hSfreq
  have hScard : 4 ≤ S.card := by
    have := hFcard (φ 0)
    rwa [hφeq 0] at this
  have hsphere : ∀ n, u (φ n) ∈ Metric.sphere (0 : E) (1 : ℝ) := by
    intro n
    rw [Metric.mem_sphere, dist_zero_right]
    exact (huspec (φ n)).1
  obtain ⟨v, hvmem, ψ, hψmono, hvlim⟩ :=
    (isCompact_sphere (0 : E) (1 : ℝ)).tendsto_subseq hsphere
  let χ : ℕ → ℕ := fun n => φ (ψ n)
  have hχmono : StrictMono χ := fun a b hab => hφmono (hψmono hab)
  have hulim : Tendsto (fun n => u (χ n)) atTop (𝓝 v) := by
    simpa [χ, Function.comp_def] using hvlim
  have hvnorm : ‖v‖ = 1 := by
    have hvdist : dist v 0 = 1 := Metric.mem_sphere.mp hvmem
    simpa [dist_zero_right] using hvdist
  have hden : Tendsto (fun n : ℕ => (χ n : ℝ) + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine ⟨N, fun n hn => ?_⟩
    have hχn : N ≤ χ n := le_trans hn (hχmono.id_le n)
    have hχnr : (N : ℝ) ≤ (χ n : ℝ) := by exact_mod_cast hχn
    linarith
  have hto0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((χ n : ℝ) + 1)) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp hden
    simpa [Function.comp_def, one_div] using hinv
  have hXdist : Tendsto (fun n => dist (X (χ n)) X0) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hto0
    exact (hXspec (χ n)).2.1.le
  have hXcoord : ∀ i : Fin 8, Tendsto (fun n => X (χ n) i) atTop (𝓝 (X0 i)) :=
    fun i => tendsto_coord_of_dist_tendsto hXdist i
  have hlimfix : ∀ i ∈ S, reflection v (X0 i) = X0 i := by
    intro i hi
    have hfixseq : ∀ n, reflection (u (χ n)) (X (χ n) i) = X (χ n) i := by
      intro n
      have hmem : i ∈ F (χ n) := by
        have : χ n = φ (ψ n) := rfl
        rw [this, hφeq (ψ n)]
        exact hi
      simpa [F] using (Finset.mem_filter.mp hmem).2
    have hinner_zero : ∀ n, ⟪X (χ n) i, u (χ n)⟫ = 0 := by
      intro n
      have h := congrArg (fun y : E => ⟪y, u (χ n)⟫) (hfixseq n)
      rw [reflection, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        (huspec (χ n)).1] at h
      simp only [one_pow, mul_one] at h
      linarith
    have hlim_inner : Tendsto (fun n => ⟪X (χ n) i, u (χ n)⟫) atTop (𝓝 ⟪X0 i, v⟫) :=
      Filter.Tendsto.inner (hXcoord i) hulim
    have hzero : Tendsto (fun n => ⟪X (χ n) i, u (χ n)⟫) atTop (𝓝 (0 : ℝ)) := by
      simpa only [hinner_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    have hinner_lim : ⟪X0 i, v⟫ = 0 := tendsto_nhds_unique hlim_inner hzero
    simp [reflection, hinner_lim]
  have hsub : X0 '' (S : Set (Fin 8)) ⊆ fixed X0 v := by
    rintro y ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, hlimfix i hi⟩
  have hfin : (fixed X0 v).Finite :=
    (Set.finite_range X0).subset (fun x hx => hx.1)
  have hScard_le : 4 ≤ (fixed X0 v).ncard := by
    calc 4 ≤ S.card := hScard
      _ = (X0 '' (S : Set (Fin 8))).ncard := by
            rw [Set.ncard_image_of_injective _ hX0.1, Set.ncard_coe_finset]
      _ ≤ (fixed X0 v).ncard := Set.ncard_le_ncard hsub hfin
  have := hno v hvnorm
  omega

end Persistence

end Sphere.Proofs.M819Group
