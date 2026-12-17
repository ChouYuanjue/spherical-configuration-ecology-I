import SphereTasks.Part8C
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

noncomputable section
open scoped BigOperators RealInnerProductSpace
open Sphere.Tasks

namespace SphereWork.M861.Finite

abbrev E7 := ChordIndex 7

def incident (v : Fin 7) (e : E7) : Prop := e.1.1 = v ∨ e.1.2 = v

def Adj (e f : E7) : Prop := e ≠ f ∧ ∃ v, incident v e ∧ incident v f

open Classical in
def star (v : Fin 7) : Finset E7 :=
  Finset.univ.filter (fun e => incident v e)

def mkEdge (i j : Fin 7) (h : i ≠ j) : E7 :=
  if hlt : i < j then ⟨(i, j), hlt⟩
  else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩

lemma mkEdge_incident_left (i j : Fin 7) (h : i ≠ j) : incident i (mkEdge i j h) := by
  unfold mkEdge incident
  by_cases hlt : i < j <;> simp [hlt]

lemma mkEdge_incident_right (i j : Fin 7) (h : i ≠ j) : incident j (mkEdge i j h) := by
  unfold mkEdge incident
  by_cases hlt : i < j <;> simp [hlt]

lemma mkEdge_injective_iff (i j i' j' : Fin 7) (h : i ≠ j) (h' : i' ≠ j') :
    mkEdge i j h = mkEdge i' j' h' ↔ (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  unfold mkEdge
  by_cases hij : i < j <;> by_cases hij' : i' < j' <;>
    simp only [dif_pos, dif_neg, hij, hij', not_true_eq_false, false_implies, Subtype.mk.injEq,
      Prod.mk.injEq, true_and, and_true, false_and] <;>
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all <;> omega

lemma star_card (v : Fin 7) : (star v).card = 6 := by
  classical
  have hcard : (Finset.univ.erase v : Finset (Fin 7)).card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  have hbij : (Finset.univ.erase v : Finset (Fin 7)).card = (star v).card := by
    refine Finset.card_bij (fun u hu => mkEdge v u (Ne.symm (Finset.ne_of_mem_erase hu))) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mkEdge_incident_left v u (Ne.symm (Finset.ne_of_mem_erase hu))⟩
    · intro u hu u' hu' H
      have H' := (mkEdge_injective_iff v u v u' (Ne.symm (Finset.ne_of_mem_erase hu))
        (Ne.symm (Finset.ne_of_mem_erase hu'))).mp H
      rcases H' with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (Finset.ne_of_mem_erase hu').symm
    · intro e he
      have hi : incident v e := (Finset.mem_filter.mp he).2
      rcases hi with h1 | h2
      · refine ⟨e.1.2, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro hv
          have hlt := e.property
          rw [h1, hv] at hlt
          exact (lt_irrefl v hlt).elim
        · apply Subtype.ext
          unfold mkEdge
          have hlt : v < e.1.2 := by rw [← h1]; exact e.property
          rw [dif_pos hlt]
          exact Prod.ext h1.symm rfl
      · refine ⟨e.1.1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro hv
          have := e.property
          omega
        · apply Subtype.ext
          unfold mkEdge
          have hnot : ¬ v < e.1.1 := by omega
          rw [dif_neg hnot]
          exact Prod.ext rfl h2.symm
  omega

lemma eq_mkEdge_of_incident {e : E7} {i j : Fin 7} (hij : i ≠ j)
    (hi : incident i e) (hj : incident j e) : e = mkEdge i j hij := by
  unfold incident at hi hj
  rcases hi with h1 | h1 <;> rcases hj with h2 | h2
  · exact absurd (h1.symm.trans h2) hij
  · apply Subtype.ext
    unfold mkEdge
    have hlt : i < j := by rw [← h1, ← h2]; exact e.property
    rw [dif_pos hlt]
    exact Prod.ext h1 h2
  · apply Subtype.ext
    unfold mkEdge
    have hnot : ¬ i < j := by
      rw [← h2, ← h1]; exact not_lt.mpr (le_of_lt e.property)
    rw [dif_neg hnot]
    exact Prod.ext h2 h1
  · exact absurd (h1.symm.trans h2) hij

lemma incident_or_of_share {e f : E7} (h : ∃ v, incident v e ∧ incident v f) :
    incident e.1.1 f ∨ incident e.1.2 f := by
  rcases h with ⟨v, hv_e, hv_f⟩
  unfold incident at hv_e hv_f
  rcases hv_e with h1 | h1 <;> rcases hv_f with h2 | h2
  · exact Or.inl (by unfold incident; left; exact h2.trans h1.symm)
  · exact Or.inl (by unfold incident; right; exact h2.trans h1.symm)
  · exact Or.inr (by unfold incident; left; exact h2.trans h1.symm)
  · exact Or.inr (by unfold incident; right; exact h2.trans h1.symm)

lemma incident_mkEdge_iff (i j x : Fin 7) (hij : i ≠ j) :
    incident x (mkEdge i j hij) ↔ x = i ∨ x = j := by
  constructor
  · intro hx
    unfold incident at hx
    unfold mkEdge at hx
    by_cases hlt : i < j <;> simp [hlt] at hx
    · rcases hx with h | h <;> [left; right] <;> exact h.symm
    · rcases hx with h | h <;> [right; left] <;> exact h.symm
  · intro hx
    rcases hx with h | h
    · rw [h]; exact mkEdge_incident_left i j hij
    · rw [h]; exact mkEdge_incident_right i j hij

lemma clique_six_star {S : Finset E7} (hcard : S.card = 6)
    (hclique : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ∃ v, incident v f ∧ incident v g) :
    ∃ v, S = star v := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hne
  let a := e.1.1
  let b := e.1.2
  have hab : a ≠ b := e.property.ne
  let A := S.filter (fun f => incident a f)
  let B := S.filter (fun f => incident b f)
  have he_mk : e = mkEdge a b hab := by
    apply eq_mkEdge_of_incident (i := a) (j := b) hab
    · unfold incident; left; rfl
    · unfold incident; right; rfl
  have heA : e ∈ A := by
    exact Finset.mem_filter.mpr ⟨he, by rw [he_mk]; exact mkEdge_incident_left a b hab⟩
  have heB : e ∈ B := by
    exact Finset.mem_filter.mpr ⟨he, by rw [he_mk]; exact mkEdge_incident_right a b hab⟩
  have hsubA : A ⊆ S := by intro x hx; exact (Finset.mem_filter.mp hx).1
  have hsubB : B ⊆ S := by intro x hx; exact (Finset.mem_filter.mp hx).1
  have hunion : S = A ∪ B := by
    ext f
    constructor
    · intro hf
      by_cases hfe : f = e
      · rw [hfe]
        exact Finset.mem_union.mpr (Or.inl heA)
      · have hsh := hclique f hf e he hfe
        rcases hsh with ⟨v, hv_f, hv_e⟩
        -- v is a or b
        have hv : v = a ∨ v = b := by
          unfold incident at hv_e
          rcases hv_e with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        rcases hv with rfl | rfl
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hf, hv_f⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hf, hv_f⟩))
    · intro hf
      rcases Finset.mem_union.mp hf with h | h
      · exact hsubA h
      · exact hsubB h
  have hinter : A ∩ B = {e} := by
    ext f
    constructor
    · intro hf
      have hAf := (Finset.mem_filter.mp (Finset.mem_inter.mp hf).1).2
      have hBf := (Finset.mem_filter.mp (Finset.mem_inter.mp hf).2).2
      have hfe : f = e := by
        rw [he_mk]
        exact eq_mkEdge_of_incident (i := a) (j := b) hab hAf hBf
      simp [hfe]
    · intro hf
      rw [Finset.mem_singleton] at hf
      rw [hf]
      exact Finset.mem_inter.mpr ⟨heA, heB⟩
  have hABC := Finset.card_union_add_card_inter A B
  rw [← hunion, hcard, hinter, Finset.card_singleton] at hABC
  have hA : A = S ∨ A.card ≤ 2 := by
    by_cases hAS : A = S
    · exact Or.inl hAS
    · right
      have hnotsubset : ¬ S ⊆ A := by
        intro hs
        exact hAS (Finset.Subset.antisymm hsubA hs)
      have hnot : ∃ g ∈ S, g ∉ A := by
        by_contra hcon
        push_neg at hcon
        exact hnotsubset hcon
      obtain ⟨g, hgS, hgA⟩ := hnot
      have hgb : incident b g := by
        have hgs := hclique g hgS e he (by
          intro hge
          apply hgA
          rw [hge]
          exact heA)
        rcases hgs with ⟨v, hv_g, hv_e⟩
        have hv : v = a ∨ v = b := by
          unfold incident at hv_e
          rcases hv_e with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        rcases hv with rfl | rfl
        · exact False.elim (hgA (Finset.mem_filter.mpr ⟨hgS, hv_g⟩))
        · exact hv_g
      have hga : ¬ incident a g := by
        intro h; exact hgA (Finset.mem_filter.mpr ⟨hgS, h⟩)
      -- choose other endpoint x of g not a,b? since incident b and not incident a, x ≠ a
      have hgb' := hgb
      unfold incident at hgb' hga
      rcases hgb' with hg1 | hg2
      · -- g.1.1 = b, g.1.2 ≠ a
        let x := g.1.2
        have hxa : x ≠ a := by
          intro hx; apply hga; right; exact hx
        have hg_eq : g = mkEdge b x (by omega) := by
          apply eq_mkEdge_of_incident (i := b) (j := x) (by omega) ?_ ?_
          · unfold incident; left; exact hg1
          · unfold incident; right; rfl
        have hsub2 : A ⊆ {e, mkEdge a x (Ne.symm hxa)} := by
          intro f hf
          have hfS := hsubA hf
          have hfa : incident a f := (Finset.mem_filter.mp hf).2
          have hfg : f ≠ g := by
            intro h; subst h; exact hgA hf
          have hsh := hclique f hfS g hgS hfg
          -- f contains a, intersects g={b,x}; so contains b or x
          have hbx : incident b f ∨ incident x f := by
            rcases hsh with ⟨v, hv_f, hv_g⟩
            -- hv_g incident v g; g={b,x}
            rw [hg_eq] at hv_g
            have hv_bx : v = b ∨ v = x := (incident_mkEdge_iff b x v (by omega)).mp hv_g
            rcases hv_bx with rfl | rfl
            · exact Or.inl hv_f
            · exact Or.inr hv_f
          rcases hbx with hfb | hfx
          · have hfe : f = e := by
              rw [he_mk]
              exact eq_mkEdge_of_incident (i := a) (j := b) hab hfa hfb
            simp [hfe]
          · have hfx' : f = mkEdge a x (Ne.symm hxa) :=
              eq_mkEdge_of_incident (Ne.symm hxa) hfa hfx
            simp [hfx']
        exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
      · -- g.1.2 = b, g.1.1 ≠ a
        let x := g.1.1
        have hxa : x ≠ a := by
          intro hx; apply hga; left; exact hx
        have hg_eq : g = mkEdge b x (by omega) := by
          apply eq_mkEdge_of_incident (i := b) (j := x) (by omega) ?_ ?_
          · unfold incident; right; exact hg2
          · unfold incident; left; rfl
        have hsub2 : A ⊆ {e, mkEdge a x (Ne.symm hxa)} := by
          intro f hf
          have hfS := hsubA hf
          have hfa : incident a f := (Finset.mem_filter.mp hf).2
          have hfg : f ≠ g := by
            intro h; subst h; exact hgA hf
          have hsh := hclique f hfS g hgS hfg
          have hbx : incident b f ∨ incident x f := by
            rcases hsh with ⟨v, hv_f, hv_g⟩
            rw [hg_eq] at hv_g
            have hv_bx : v = b ∨ v = x := (incident_mkEdge_iff b x v (by omega)).mp hv_g
            rcases hv_bx with rfl | rfl
            · exact Or.inl hv_f
            · exact Or.inr hv_f
          rcases hbx with hfb | hfx
          · have hfe : f = e := by
              rw [he_mk]
              exact eq_mkEdge_of_incident (i := a) (j := b) hab hfa hfb
            simp [hfe]
          · have hfx' : f = mkEdge a x (Ne.symm hxa) :=
              eq_mkEdge_of_incident (Ne.symm hxa) hfa hfx
            simp [hfx']
        exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
  have hB : B = S ∨ B.card ≤ 2 := by
    by_cases hBS : B = S
    · exact Or.inl hBS
    · right
      have hnotsubset : ¬ S ⊆ B := by
        intro hs
        exact hBS (Finset.Subset.antisymm hsubB hs)
      have hnot : ∃ g ∈ S, g ∉ B := by
        by_contra hcon
        push_neg at hcon
        exact hnotsubset hcon
      obtain ⟨g, hgS, hgB⟩ := hnot
      have hga : incident a g := by
        have hgs := hclique g hgS e he (by
          intro hge
          apply hgB
          rw [hge]
          exact heB)
        rcases hgs with ⟨v, hv_g, hv_e⟩
        have hv : v = a ∨ v = b := by
          unfold incident at hv_e
          rcases hv_e with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        rcases hv with rfl | rfl
        · exact hv_g
        · exact False.elim (hgB (Finset.mem_filter.mpr ⟨hgS, hv_g⟩))
      have hgb : ¬ incident b g := by
        intro h; exact hgB (Finset.mem_filter.mpr ⟨hgS, h⟩)
      have hga' := hga
      unfold incident at hga' hgb
      rcases hga' with hg1 | hg2
      · let x := g.1.2
        have hxb : x ≠ b := by
          intro hx; apply hgb; right; exact hx
        have hg_eq : g = mkEdge a x (by omega) := by
          apply eq_mkEdge_of_incident (i := a) (j := x) (by omega) ?_ ?_
          · unfold incident; left; exact hg1
          · unfold incident; right; rfl
        have hsub2 : B ⊆ {e, mkEdge b x (Ne.symm hxb)} := by
          intro f hf
          have hfS := hsubB hf
          have hfb : incident b f := (Finset.mem_filter.mp hf).2
          have hfg : f ≠ g := by
            intro h; subst h; exact hgB hf
          have hsh := hclique f hfS g hgS hfg
          have hax : incident a f ∨ incident x f := by
            rcases hsh with ⟨v, hv_f, hv_g⟩
            rw [hg_eq] at hv_g
            have hv_ax : v = a ∨ v = x := (incident_mkEdge_iff a x v (by omega)).mp hv_g
            rcases hv_ax with rfl | rfl
            · exact Or.inl hv_f
            · exact Or.inr hv_f
          rcases hax with hfa | hfx
          · have hfe : f = e := by
              rw [he_mk]
              exact eq_mkEdge_of_incident (i := a) (j := b) hab hfa hfb
            simp [hfe]
          · have hfx' : f = mkEdge b x (Ne.symm hxb) :=
              eq_mkEdge_of_incident (Ne.symm hxb) hfb hfx
            simp [hfx']
        exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
      · let x := g.1.1
        have hxb : x ≠ b := by
          intro hx; apply hgb; left; exact hx
        have hg_eq : g = mkEdge a x (by omega) := by
          apply eq_mkEdge_of_incident (i := a) (j := x) (by omega) ?_ ?_
          · unfold incident; right; exact hg2
          · unfold incident; left; rfl
        have hsub2 : B ⊆ {e, mkEdge b x (Ne.symm hxb)} := by
          intro f hf
          have hfS := hsubB hf
          have hfb : incident b f := (Finset.mem_filter.mp hf).2
          have hfg : f ≠ g := by
            intro h; subst h; exact hgB hf
          have hsh := hclique f hfS g hgS hfg
          have hax : incident a f ∨ incident x f := by
            rcases hsh with ⟨v, hv_f, hv_g⟩
            rw [hg_eq] at hv_g
            have hv_ax : v = a ∨ v = x := (incident_mkEdge_iff a x v (by omega)).mp hv_g
            rcases hv_ax with rfl | rfl
            · exact Or.inl hv_f
            · exact Or.inr hv_f
          rcases hax with hfa | hfx
          · have hfe : f = e := by
              rw [he_mk]
              exact eq_mkEdge_of_incident (i := a) (j := b) hab hfa hfb
            simp [hfe]
          · have hfx' : f = mkEdge b x (Ne.symm hxb) :=
              eq_mkEdge_of_incident (Ne.symm hxb) hfb hfx
            simp [hfx']
        exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
  by_cases hAS : A = S
  · refine ⟨a, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      rw [← hAS] at hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, (Finset.mem_filter.mp hf).2⟩
    · rw [star_card, hcard]
  · have hAcard : A.card ≤ 2 := by
      rcases hA with h | h
      · exact absurd h hAS
      · exact h
    by_cases hBS : B = S
    · refine ⟨b, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro f hf
        rw [← hBS] at hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, (Finset.mem_filter.mp hf).2⟩
      · rw [star_card, hcard]
    · have hBcard : B.card ≤ 2 := by
        rcases hB with h | h
        · exact absurd h hBS
        · exact h
      omega

lemma exists_third (v w : Fin 7) : ∃ u : Fin 7, u ≠ v ∧ u ≠ w := by
  classical
  by_contra hcon
  push_neg at hcon
  have hsub : (Finset.univ : Finset (Fin 7)) ⊆ {v, w} := by
    intro u _
    by_cases huv : u = v
    · simp [huv]
    · simp [hcon u huv]
  have hcard := Finset.card_le_card hsub
  have h2 : ({v, w} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
  simp at hcard
  omega

lemma star_injective : Function.Injective (star : Fin 7 → Finset E7) := by
  classical
  intro v w hvw
  obtain ⟨u, huv, huw⟩ := exists_third v w
  have huv' : v ≠ u := Ne.symm huv
  have hv : mkEdge v u huv' ∈ star v := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mkEdge_incident_left v u huv'⟩
  have hw : mkEdge v u huv' ∈ star w := by
    rw [hvw] at hv
    exact hv
  have hinc : incident w (mkEdge v u huv') := (Finset.mem_filter.mp hw).2
  have hwu := (incident_mkEdge_iff v u w huv').mp hinc
  rcases hwu with hwv | hwu
  · exact hwv.symm
  · exact absurd hwu.symm huw

theorem exists_vertexPerm_of_adj_preserving (π : Equiv.Perm E7)
    (hπ : ∀ e f : E7, Adj (π e) (π f) ↔ Adj e f) :
    ∃ σ : Equiv.Perm (Fin 7), ∀ e : E7,
      π e = mkEdge (σ e.1.1) (σ e.1.2) (σ.injective.ne e.property.ne) := by
  classical
  have hstar_ex : ∀ v : Fin 7, ∃ w : Fin 7, (star v).image π = star w := by
    intro v
    apply clique_six_star
    · rw [Finset.card_image_of_injective _ π.injective, star_card]
    · intro f hf g hg hfg
      obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨h, hhS, rfl⟩ := Finset.mem_image.mp hg
      have heh : e ≠ h := by
        intro H
        apply hfg
        rw [H]
      have hinc : ∃ w, incident w e ∧ incident w h := by
        refine ⟨v, ?_, ?_⟩
        · exact (Finset.mem_filter.mp heS).2
        · exact (Finset.mem_filter.mp hhS).2
      exact ((hπ e h).mpr ⟨heh, hinc⟩).2
  let f : Fin 7 → Fin 7 := fun v => Classical.choose (hstar_ex v)
  have hf_spec : ∀ v, (star v).image π = star (f v) := fun v => Classical.choose_spec (hstar_ex v)
  have hf_inj : Function.Injective f := by
    intro v w hvw
    apply star_injective
    ext e
    constructor
    · intro he
      have hmem : π e ∈ (star w).image π := by
        rw [hf_spec w, ← hvw, ← hf_spec v]
        exact Finset.mem_image.mpr ⟨e, he, rfl⟩
      obtain ⟨e', he', hpe'⟩ := Finset.mem_image.mp hmem
      have heq : e' = e := π.injective hpe'
      rwa [← heq]
    · intro he
      have hmem : π e ∈ (star v).image π := by
        rw [hf_spec v, hvw, ← hf_spec w]
        exact Finset.mem_image.mpr ⟨e, he, rfl⟩
      obtain ⟨e', he', hpe'⟩ := Finset.mem_image.mp hmem
      have heq : e' = e := π.injective hpe'
      rwa [← heq]
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ : ∀ v, σ v = f v := fun v => by simp [σ]
  refine ⟨σ, ?_⟩
  intro e
  have ha : incident (f e.1.1) (π e) := by
    have hm : π e ∈ (star e.1.1).image π :=
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, rfl⟩
    rw [hf_spec] at hm
    exact (Finset.mem_filter.mp hm).2
  have hb : incident (f e.1.2) (π e) := by
    have hm : π e ∈ (star e.1.2).image π :=
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, rfl⟩
    rw [hf_spec] at hm
    exact (Finset.mem_filter.mp hm).2
  have hne : f e.1.1 ≠ f e.1.2 := hf_inj.ne e.property.ne
  have hres : π e = mkEdge (f e.1.1) (f e.1.2) hne :=
    eq_mkEdge_of_incident hne ha hb
  simpa [hσ] using hres

end SphereWork.M861.Finite
