import SphereTasks.Part7

namespace Sphere.Proofs
open Sphere.Tasks
open Sphere
open scoped RealInnerProductSpace BigOperators

namespace M725Work

private lemma reflection_inner_left (u x y : E) :
    ⟪reflection u x, y⟫ = ⟪x, y⟫ - 2 * ⟪x, u⟫ * ⟪u, y⟫ := by
  simp [reflection, inner_sub_left, inner_smul_left]

private lemma reflection_inner_self (u x : E) :
    ⟪reflection u x, u⟫ = ⟪x, u⟫ - 2 * ⟪x, u⟫ * ⟪u, u⟫ :=
  reflection_inner_left u x u

private lemma norm_sq_eq_one {u : E} (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu]
  norm_num

private lemma reflection_sq {u : E} (hu : ‖u‖ = 1) (x : E) :
    reflection u (reflection u x) = x := by
  have huu : ⟪u, u⟫ = 1 := norm_sq_eq_one hu
  have hinner : ⟪reflection u x, u⟫ = -⟪x, u⟫ := by
    rw [reflection_inner_self, huu]
    ring
  rw [reflection]
  rw [hinner]
  rw [reflection]
  module

private lemma reflection_comm {u v : E} (huv : ⟪u, v⟫ = 0) (x : E) :
    reflection u (reflection v x) = reflection v (reflection u x) := by
  have hvu : ⟪v, u⟫ = 0 := by
    rw [real_inner_comm, huv]
  have hinner_v : ⟪reflection v x, u⟫ = ⟪x, u⟫ := by
    rw [reflection_inner_left, hvu]
    ring
  have hinner_u : ⟪reflection u x, v⟫ = ⟪x, v⟫ := by
    rw [reflection_inner_left, huv]
    ring
  conv_lhs => rw [reflection]
  conv_rhs => rw [reflection]
  rw [hinner_v, hinner_u]
  simp only [reflection]
  module

private lemma mem_of_preserves {n : ℕ} {X : Points n} {f : E → E}
    (hpres : Preserves X f) {x : E} (hx : x ∈ Set.range X) : f x ∈ Set.range X := by
  have h := hpres
  rw [Preserves] at h
  have hmem : f x ∈ f '' Set.range X := ⟨x, hx, rfl⟩
  rwa [h] at hmem

private lemma reflection_v_mem_fixed_u {n : ℕ} {X : Points n} {u v : E}
    (hMv : Mirror X v) (huv : ⟪u, v⟫ = 0) {x : E} (hx : x ∈ fixed X u) :
    reflection v x ∈ fixed X u := by
  refine ⟨mem_of_preserves hMv.2 hx.1, ?_⟩
  rw [reflection_comm huv, hx.2]

private lemma reflection_v_ne_self_of_fixed_u {n : ℕ} {X : Points n} {u v : E}
    (hcomp : fixed X v = Set.range X \ fixed X u) {x : E} (hx : x ∈ fixed X u) :
    reflection v x ≠ x := by
  intro hvx
  have hxv : x ∈ fixed X v := ⟨hx.1, hvx⟩
  rw [hcomp] at hxv
  exact hxv.2 hx

private lemma fixed_or_other {n : ℕ} {X : Points n} {u v : E}
    (hcomp : fixed X v = Set.range X \ fixed X u) {x : E} (hx : x ∈ Set.range X) :
    reflection u x = x ∨ reflection v x = x := by
  by_cases h : reflection u x = x
  · exact Or.inl h
  · right
    have hxv : x ∈ fixed X v := by
      rw [hcomp]
      exact ⟨hx, fun hx' => h hx'.2⟩
    exact hxv.2

private noncomputable def swapPoint {n : ℕ} (X : Points n) (u v : E) (x : E) : E :=
  if x ∈ Set.range X then
    if reflection u x = x then reflection v x else reflection u x
  else x

private lemma swapPoint_of_mem {n : ℕ} {X : Points n} {u v : E} {x : E}
    (hx : x ∈ Set.range X) :
    swapPoint X u v x = if reflection u x = x then reflection v x else reflection u x := by
  simp [swapPoint, hx]

private lemma swapPoint_mem {n : ℕ} {X : Points n} {u v : E}
    (hMu : Mirror X u) (hMv : Mirror X v)
    (hcomp : fixed X v = Set.range X \ fixed X u) {x : E} (hx : x ∈ Set.range X) :
    swapPoint X u v x ∈ Set.range X := by
  rw [swapPoint_of_mem hx]
  by_cases h : reflection u x = x
  · rw [ite_eq_left h]
    exact mem_of_preserves hMv.2 hx
  · rw [ite_eq_right h]
    have hxv : x ∈ fixed X v := by
      rw [hcomp]
      exact ⟨hx, fun hx' => h hx'.2⟩
    exact mem_of_preserves hMu.2 hxv.1

private lemma swapPoint_invol {n : ℕ} {X : Points n} {u v : E}
    (hMu : Mirror X u) (hMv : Mirror X v)
    (huv : ⟪u, v⟫ = 0) {x : E} (hx : x ∈ Set.range X) :
    swapPoint X u v (swapPoint X u v x) = x := by
  rw [swapPoint_of_mem hx]
  by_cases h : reflection u x = x
  · rw [ite_eq_left h]
    have hvs : reflection v x ∈ Set.range X := mem_of_preserves hMv.2 hx
    have hfix : reflection u (reflection v x) = reflection v x := by
      rw [reflection_comm huv, h]
    rw [swapPoint_of_mem hvs, ite_eq_left hfix, reflection_sq hMv.1 x]
  · rw [ite_eq_right h]
    have hrs : reflection u x ∈ Set.range X := mem_of_preserves hMu.2 hx
    have hnot : ¬ reflection u (reflection u x) = reflection u x := by
      rw [reflection_sq hMu.1 x]
      intro h'
      exact h h'.symm
    rw [swapPoint_of_mem hrs, ite_eq_right hnot, reflection_sq hMu.1 x]

private lemma swapPoint_ne {n : ℕ} {X : Points n} {u v : E}
    (hcomp : fixed X v = Set.range X \ fixed X u) {x : E} (hx : x ∈ Set.range X) :
    swapPoint X u v x ≠ x := by
  rw [swapPoint_of_mem hx]
  by_cases h : reflection u x = x
  · rw [ite_eq_left h]
    exact reflection_v_ne_self_of_fixed_u hcomp ⟨hx, h⟩
  · rw [ite_eq_right h]
    exact h

private lemma orbit_eq_swap {n : ℕ} {X : Points n} {u v : E}
    (hcomp : fixed X v = Set.range X \ fixed X u)
    (huv : ⟪u, v⟫ = 0) {x : E} (hx : x ∈ Set.range X) :
    orbit {id, reflection u, reflection v, reflection u ∘ reflection v} x =
      {x, swapPoint X u v x} := by
  rw [swapPoint_of_mem hx]
  by_cases h : reflection u x = x
  · rw [ite_eq_left h]
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl h
      · exact Or.inr rfl
      · right
        change reflection u (reflection v x) = reflection v x
        rw [reflection_comm huv, h]
    · intro hy
      rcases hy with rfl | rfl
      · exact ⟨id, by simp, rfl⟩
      · exact ⟨reflection v, by simp, rfl⟩
  · rw [ite_eq_right h]
    have hvx : reflection v x = x := by
      rcases fixed_or_other hcomp hx with hu | hv
      · exact absurd hu h
      · exact hv
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl hvx
      · right
        change reflection u (reflection v x) = reflection u x
        rw [hvx]
    · intro hy
      rcases hy with rfl | rfl
      · exact ⟨id, by simp, rfl⟩
      · exact ⟨reflection u, by simp, rfl⟩


private noncomputable def partnerIndex {n : ℕ} (X : Points n) (u v : E)
    (hMu : Mirror X u) (hMv : Mirror X v)
    (hcomp : fixed X v = Set.range X \ fixed X u) (i : Fin n) : Fin n :=
  Classical.choose (swapPoint_mem hMu hMv hcomp (show X i ∈ Set.range X from ⟨i, rfl⟩))

private lemma partnerIndex_spec {n : ℕ} {X : Points n} {u v : E}
    (hMu : Mirror X u) (hMv : Mirror X v)
    (hcomp : fixed X v = Set.range X \ fixed X u) (i : Fin n) :
    swapPoint X u v (X i) = X (partnerIndex X u v hMu hMv hcomp i) :=
  (Classical.choose_spec (swapPoint_mem hMu hMv hcomp (show X i ∈ Set.range X from ⟨i, rfl⟩))).symm

private lemma orbit_index_iff {n : ℕ} {X : Points n} {u v : E}
    (hXinj : Function.Injective X)
    (hMu : Mirror X u) (hMv : Mirror X v)
    (hcomp : fixed X v = Set.range X \ fixed X u)
    (huv : ⟪u, v⟫ = 0) (i j : Fin n) :
    X i ∈ orbit {id, reflection u, reflection v, reflection u ∘ reflection v} (X j) ↔
      i = j ∨ i = partnerIndex X u v hMu hMv hcomp j := by
  have hx : X j ∈ Set.range X := ⟨j, rfl⟩
  rw [orbit_eq_swap hcomp huv hx, partnerIndex_spec hMu hMv hcomp j]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (hXinj h)
    · exact Or.inr (hXinj h)
  · intro h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

end M725Work

open M725Work

theorem verifiedM725 : M725 := by
  intro X u v hconf hMu hvPerp hcomp
  rcases hvPerp with ⟨hMv, huv⟩
  have hXinj : Function.Injective X := hconf.1
  let f : Fin 8 → Fin 8 := partnerIndex X u v hMu hMv hcomp
  have hf_spec : ∀ i, X (f i) = swapPoint X u v (X i) := by
    intro i
    change X (partnerIndex X u v hMu hMv hcomp i) = swapPoint X u v (X i)
    exact (partnerIndex_spec hMu hMv hcomp i).symm
  have hf_ne : ∀ i, f i ≠ i := by
    intro i h
    have h1 : X i = swapPoint X u v (X i) := by
      rw [← hf_spec i, h]
    exact swapPoint_ne hcomp (show X i ∈ Set.range X from ⟨i, rfl⟩) h1.symm
  have hf_invol : ∀ i, f (f i) = i := by
    intro i
    apply hXinj
    rw [hf_spec (f i), hf_spec i]
    exact swapPoint_invol hMu hMv huv (show X i ∈ Set.range X from ⟨i, rfl⟩)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h := congrArg f hij
    simpa [hf_invol] using h
  classical
  let R : Finset (Fin 8) := Finset.univ.filter (fun i => i < f i)
  have hR_not_mem : ∀ i, i ∈ R → f i ∉ R := by
    intro i hi hfi
    rw [Finset.mem_filter] at hi hfi
    have hlt1 : i < f i := hi.2
    have hlt2 : f i < f (f i) := hfi.2
    rw [hf_invol i] at hlt2
    omega
  have hR_cover : ∀ i, i ∈ R ∨ f i ∈ R := by
    intro i
    by_cases h : i < f i
    · left
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, h⟩
    · right
      have hle : f i ≤ i := le_of_not_gt h
      have hne : f i ≠ i := fun h' => hf_ne i h'
      have hlt : f i < i := lt_of_le_of_ne hle hne
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hf_invol i]
      exact hlt
  have hR_union : R ∪ R.image f = Finset.univ := by
    apply Finset.ext
    intro i
    constructor
    · intro _; exact Finset.mem_univ i
    · intro _
      by_cases h : i ∈ R
      · exact Finset.mem_union_left _ h
      · have hfi : f i ∈ R := (hR_cover i).resolve_left h
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f i, hfi, hf_invol i⟩)
  have hR_disj : Disjoint R (R.image f) := by
    rw [Finset.disjoint_left]
    intro i hi hmem
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmem
    exact hR_not_mem a ha hi
  have hR_card : R.card = 4 := by
    have hcard := Finset.card_union_of_disjoint hR_disj
    rw [hR_union] at hcard
    have himg : (R.image f).card = R.card := Finset.card_image_of_injective R hf_inj
    rw [himg, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  let e : Fin 4 ≃ ↥R := (Finset.equivFinOfCardEq hR_card).symm
  let r : Fin 4 → Fin 8 := fun k => ((e k : ↥R) : Fin 8)
  let p : Fin 4 → E := fun k => X (r k)
  have hr_mem : ∀ k, r k ∈ R := fun k => (e k).property
  have hr_inj : Function.Injective r := by
    intro k l hkl
    apply e.injective
    exact Subtype.ext hkl
  have hp_mem : ∀ k, p k ∈ Set.range X := fun k => ⟨r k, rfl⟩
  have horb2 : ∀ k,
      (orbit {id, reflection u, reflection v, reflection u ∘ reflection v} (p k)).ncard = 2 := by
    intro k
    have hpk : p k ∈ Set.range X := hp_mem k
    rw [orbit_eq_swap hcomp huv hpk]
    exact Set.ncard_pair (Ne.symm (swapPoint_ne hcomp hpk))
  have hcover : ∀ x ∈ Set.range X,
      ∃! k, x ∈ orbit {id, reflection u, reflection v, reflection u ∘ reflection v} (p k) := by
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    by_cases hi : i ∈ R
    · let k0 : Fin 4 := e.symm ⟨i, hi⟩
      have hk0 : r k0 = i := by
        change ((e (e.symm ⟨i, hi⟩) : ↥R) : Fin 8) = i
        simp
      refine ⟨k0, ?_, ?_⟩
      · have h := (orbit_index_iff hXinj hMu hMv hcomp huv i (r k0)).mpr
          (Or.inl hk0.symm)
        simpa [p] using h
      · intro k hk
        have hrel := (orbit_index_iff hXinj hMu hMv hcomp huv i (r k)).mp
          (by simpa [p] using hk)
        rcases hrel with hri | hfr
        · have hrk : r k = r k0 := hri.symm.trans hk0.symm
          exact hr_inj hrk
        · have hfr' : i = f (r k) := hfr
          have hfrR : f (r k) ∈ R := by
            rw [hfr'.symm]
            exact hi
          exact absurd hfrR (hR_not_mem (r k) (hr_mem k))
    · have hfi : f i ∈ R := (hR_cover i).resolve_left hi
      let k0 : Fin 4 := e.symm ⟨f i, hfi⟩
      have hk0 : r k0 = f i := by
        change ((e (e.symm ⟨f i, hfi⟩) : ↥R) : Fin 8) = f i
        simp
      refine ⟨k0, ?_, ?_⟩
      · have h : i = f (r k0) := by rw [hk0, hf_invol i]
        have h' := (orbit_index_iff hXinj hMu hMv hcomp huv i (r k0)).mpr
          (Or.inr h)
        simpa [p] using h'
      · intro k hk
        have hrel := (orbit_index_iff hXinj hMu hMv hcomp huv i (r k)).mp
          (by simpa [p] using hk)
        rcases hrel with hri | hfr
        · have hiR : i ∈ R := by rw [hri]; exact hr_mem k
          exact absurd hiR hi
        · have hfr' : i = f (r k) := hfr
          have hk_eq : r k = f i := by
            have h := congrArg f hfr'
            rw [hf_invol (r k)] at h
            exact h.symm
          have hrk : r k = r k0 := hk_eq.trans hk0.symm
          exact hr_inj hrk
  refine ⟨⟨p, ?_, hcover⟩, ?_⟩
  · intro k
    refine ⟨hp_mem k, ?_⟩
    have h2 := horb2 k
    have hget : ([2, 2, 2, 2] : List ℕ).get k = 2 := by
      fin_cases k <;> rfl
    rw [hget]
    exact h2
  · intro x hx
    have hmem := reflection_v_mem_fixed_u (X := X) (u := u) hMv huv hx
    have hne := reflection_v_ne_self_of_fixed_u (X := X) (u := u) hcomp hx
    have hsq := reflection_sq hMv.1 x
    exact ⟨hmem, hne, hsq⟩

end Sphere.Proofs
