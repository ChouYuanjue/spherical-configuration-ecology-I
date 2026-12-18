import SphereTasks.Part4
import Mathlib.Logic.Equiv.Fin.Rotate

noncomputable section
namespace Sphere.Proofs.M437Cycle
open Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

structure Cycle where
  north : Fin 8
  south : Fin 8
  distinct : north ≠ south
  site : Fin 6 ↪ Fin 8
  site_ne_north : ∀ i, site i ≠ north
  site_ne_south : ∀ i, site i ≠ south

def step : Equiv.Perm (Fin 6) := finRotate 6

lemma step_ne : ∀ i : Fin 6, step i ≠ i := by decide
lemma step_twice_ne : ∀ i : Fin 6, step (step i) ≠ i := by decide

lemma exists_cycle (p q : Fin 8) (hpq : p ≠ q) : ∃ C : Cycle, C.north = p ∧ C.south = q := by
  classical
  let A : Finset (Fin 8) := ({p,q} : Finset (Fin 8))ᶜ
  have hA : A.card = 6 := by simp [A, Finset.card_compl, hpq]
  let e : Fin 6 ≃ {i // i ∈ A} := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hA)).symm
  let f : Fin 6 ↪ Fin 8 :=
    ⟨fun i => (e i).1, fun _ _ h => e.injective (Subtype.ext h)⟩
  have hf (i : Fin 6) : f i ≠ p ∧ f i ≠ q := by
    change (e i).1 ≠ p ∧ (e i).1 ≠ q
    have he := (e i).2
    simpa only [A, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using he
  exact ⟨⟨p,q,hpq,f,fun i => (hf i).1,fun i => (hf i).2⟩,rfl,rfl⟩

def edge (i j : Fin 8) : Fin 8 × Fin 8 := (min i j,max i j)

lemma edge_lt {i j : Fin 8} (h : i ≠ j) : (edge i j).1 < (edge i j).2 := by
  rcases lt_or_gt_of_ne h with h | h
  · simpa [edge,min_eq_left h.le,max_eq_right h.le] using h
  · simpa [edge,min_eq_right h.le,max_eq_left h.le] using h

lemma edge_cases {a b c d : Fin 8} (h : edge a b = edge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · exact Or.inl (by simpa [edge,min_eq_left hab,max_eq_right hab,min_eq_left hcd,max_eq_right hcd] using h)
  · exact Or.inr (by simpa [edge,min_eq_left hab,max_eq_right hab,min_eq_right hcd,max_eq_left hcd] using h)
  · have h' : b = c ∧ a = d := by
      simpa [edge,min_eq_right hab,max_eq_left hab,min_eq_left hcd,max_eq_right hcd] using h
    exact Or.inr ⟨h'.2,h'.1⟩
  · have h' : b = d ∧ a = c := by
      simpa [edge,min_eq_right hab,max_eq_left hab,min_eq_right hcd,max_eq_left hcd] using h
    exact Or.inl ⟨h'.2,h'.1⟩

def I (X : Points 8) (e : Fin 8 × Fin 8) : ℝ := ⟪X e.1, X e.2⟫

lemma I_edge (X : Points 8) (i j : Fin 8) : I X (edge i j) = ⟪X i, X j⟫ := by
  rcases le_total i j with h | h
  · simp [I,edge,min_eq_left h,max_eq_right h]
  · simp [I,edge,min_eq_right h,max_eq_left h,real_inner_comm]

lemma I_bound (X : Points 8) (hX : Configuration X) (e : Fin 8 × Fin 8) :
    -1 ≤ I X e ∧ I X e ≤ 1 := by
  have h := abs_real_inner_le_norm (X e.1) (X e.2)
  simpa [I, hX.2 e.1, hX.2 e.2, abs_le] using h

/- The conversion from pairs to the unordered energy sum follows M414
   (Ying, 9f74d5f), CC BY-NC 4.0. -/
lemma group_le_energy {α : Type*} [Fintype α] (X : Points 8) (f : ℝ → ℝ)
    (g : α → Fin 8 × Fin 8)
    (hinj : Function.Injective g) (hg : ∀ a, (g a).1 < (g a).2)
    (hn : ∀ e, 0 ≤ f (I X e)) :
    (∑ a, f (I X (g a))) ≤ Energy (dot f) X := by
  classical
  let edges : Finset (Fin 8 × Fin 8) := Finset.univ.filter (fun e => e.1 < e.2)
  have hsub : Finset.univ.image g ⊆ edges := by
    intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg a⟩
  have heq : (∑ e ∈ edges, f (I X e)) = Energy (dot f) X := by
    unfold edges
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [Energy, dot, I, Finset.sum_filter]
  calc
    (∑ a, f (I X (g a))) = ∑ e ∈ Finset.univ.image g, f (I X e) :=
      (Finset.sum_image (s := (Finset.univ : Finset α)) (g := g)
        (f := fun e => f (I X e)) hinj.injOn).symm
    _ ≤ ∑ e ∈ edges, f (I X e) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hn e)
    _ = _ := heq

lemma near_and_cycle {C : Cycle} (p : Fin 6 → Fin 8)
    (hp : ∀ i, p i = C.north ∨ p i = C.south) :
    ∀ f : ℝ → ℝ, ∀ X : Points 8, (∀ e, 0 ≤ f (I X e)) →
      (∑ i, f ⟪X (C.site i), X (p i)⟫) +
      (∑ i, f ⟪X (C.site i), X (C.site (step i))⟫) ≤ Energy (dot f) X := by
  classical
  have hpn (i j : Fin 6) : C.site i ≠ p j := by
    rcases hp j with h | h
    · rw [h]; exact C.site_ne_north i
    · rw [h]; exact C.site_ne_south i
  let g : Fin 6 ⊕ Fin 6 → Fin 8 × Fin 8 :=
    Sum.elim (fun i => edge (C.site i) (p i)) (fun i => edge (C.site i) (C.site (step i)))
  have hinj : Function.Injective g := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · rcases edge_cases h with ⟨h1,_⟩ | ⟨h1,_⟩
      · exact congrArg Sum.inl (C.site.injective h1)
      · exact (hpn i j h1).elim
    · rcases edge_cases h with ⟨_,h2⟩ | ⟨_,h2⟩
      · exact (hpn (step j) i h2.symm).elim
      · exact (hpn j i h2.symm).elim
    · rcases edge_cases h.symm with ⟨_,h2⟩ | ⟨_,h2⟩
      · exact (hpn (step i) j h2.symm).elim
      · exact (hpn i j h2.symm).elim
    · rcases edge_cases h with ⟨h1,_⟩ | ⟨h1,h2⟩
      · exact congrArg Sum.inr (C.site.injective h1)
      · exact (step_twice_ne i ((congrArg step (C.site.injective h2)).trans
          (C.site.injective h1).symm)).elim
  have hg : ∀ a, (g a).1 < (g a).2 := by
    intro a
    rcases a with i | i
    · exact edge_lt (hpn i i)
    · exact edge_lt (fun h => step_ne i (C.site.injective h).symm)
  intro f X hn
  simpa [g, Fintype.sum_sum_type, I_edge] using group_le_energy X f g hinj hg hn

/-- The antipodal pair, both polar stars, and the cyclic neighbors are
nineteen distinct physical edges. No assumptions on the azimuth tie pattern
are needed for this disjointness statement. -/
lemma all_cycle_edges (C : Cycle) (f : ℝ → ℝ) (X : Points 8) (hn : ∀ e, 0 ≤ f (I X e)) :
    f ⟪X C.north, X C.south⟫ +
      ((∑ i, (f ⟪X (C.site i), X C.north⟫ + f ⟪X (C.site i), X C.south⟫)) +
        ∑ i, f ⟪X (C.site i), X (C.site (step i))⟫) ≤ Energy (dot f) X := by
  classical
  let gp (p : Fin 8) (i : Fin 6) := edge (C.site i) p
  let gs (i : Fin 6) := edge (C.site i) (C.site (step i))
  let ge := edge C.north C.south
  have hp_inj (p : Fin 8) (hp : ∀ i, C.site i ≠ p) : Function.Injective (gp p) := by
    intro i j h
    rcases edge_cases h with ⟨h1,_⟩ | ⟨h1,_⟩
    · exact C.site.injective h1
    · exact (hp i h1).elim
  have hs_inj : Function.Injective gs := by
    intro i j h
    rcases edge_cases h with ⟨h1,_⟩ | ⟨h1,h2⟩
    · exact C.site.injective h1
    · exact (step_twice_ne i ((congrArg step (C.site.injective h2)).trans
        (C.site.injective h1).symm)).elim
  have hp_ge (p : Fin 8) (i : Fin 6) : gp p i ≠ ge := by
    intro h
    rcases edge_cases h with ⟨h1,_⟩ | ⟨h1,_⟩
    · exact C.site_ne_north i h1
    · exact C.site_ne_south i h1
  have hs_ge (i : Fin 6) : gs i ≠ ge := by
    intro h
    rcases edge_cases h with ⟨h1,_⟩ | ⟨h1,_⟩
    · exact C.site_ne_north i h1
    · exact C.site_ne_south i h1
  have hp_gs (p : Fin 8) (hp : ∀ i, C.site i ≠ p) (i j : Fin 6) :
      gp p i ≠ gs j := by
    intro h
    rcases edge_cases h with ⟨_,h2⟩ | ⟨_,h2⟩
    · exact hp (step j) h2.symm
    · exact hp j h2.symm
  have hns (i j : Fin 6) : gp C.north i ≠ gp C.south j := by
    intro h
    rcases edge_cases h with ⟨_,h2⟩ | ⟨h1,_⟩
    · exact C.distinct h2
    · exact C.site_ne_south i h1
  let g : Unit ⊕ (Fin 6 ⊕ (Fin 6 ⊕ Fin 6)) → Fin 8 × Fin 8 :=
    Sum.elim (fun _ => ge) (Sum.elim (gp C.north) (Sum.elim (gp C.south) gs))
  have hi : Function.Injective g := by
    intro i j h
    rcases i with ⟨⟩ | (i | (i | i)) <;> rcases j with ⟨⟩ | (j | (j | j))
    · rfl
    · exact (hp_ge C.north j h.symm).elim
    · exact (hp_ge C.south j h.symm).elim
    · exact (hs_ge j h.symm).elim
    · exact (hp_ge C.north i h).elim
    · exact congrArg (fun k => Sum.inr (Sum.inl k)) (hp_inj C.north C.site_ne_north h)
    · exact (hns i j h).elim
    · exact (hp_gs C.north C.site_ne_north i j h).elim
    · exact (hp_ge C.south i h).elim
    · exact (hns j i h.symm).elim
    · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inl k))) (hp_inj C.south C.site_ne_south h)
    · exact (hp_gs C.south C.site_ne_south i j h).elim
    · exact (hs_ge i h).elim
    · exact (hp_gs C.north C.site_ne_north j i h.symm).elim
    · exact (hp_gs C.south C.site_ne_south j i h.symm).elim
    · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr k))) (hs_inj h)
  have hg : ∀ k, (g k).1 < (g k).2 := by
    intro k
    rcases k with ⟨⟩ | (k | (k | k))
    · exact edge_lt C.distinct
    · exact edge_lt (C.site_ne_north k)
    · exact edge_lt (C.site_ne_south k)
    · exact edge_lt (fun h => step_ne k (C.site.injective h).symm)
  simpa [g, gp, gs, ge, Fintype.sum_sum_type, I_edge, Finset.sum_add_distrib, add_assoc] using
    group_le_energy X f g hi hg hn
end Sphere.Proofs.M437Cycle
