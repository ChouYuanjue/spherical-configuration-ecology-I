import SphereTasks.Part1TamGraph

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped BigOperators

namespace M161Work

private lemma ncard_equiv_congr {α β : Type*} [Finite α] [Finite β]
    {s : Set α} {t : Set β} (e : α ≃ β) (h : ∀ a, a ∈ s ↔ e a ∈ t) :
    s.ncard = t.ncard :=
  Set.ncard_congr (fun a _ => e a)
    (fun a ha => (h a).mp ha)
    (fun _ _ _ _ heq => e.injective heq)
    (fun b hb => ⟨e.symm b, (h (e.symm b)).mpr (by simpa using hb), e.apply_symm_apply b⟩)

private lemma valency_relabel {n : ℕ} (G : Fin n → Fin n → Prop)
    (p : Equiv.Perm (Fin n)) (v : Fin n) :
    valency (relabel G p) v = valency G (p v) :=
  ncard_equiv_congr p fun _ => Iff.rfl

private lemma marked_relabel {n : ℕ} (G : Fin n → Fin n → Prop)
    (p : Equiv.Perm (Fin n)) (v i j : Fin n) :
    marked (relabel G p) v i j ↔ marked G (p v) (p i) (p j) := by
  simp only [marked, relabel, p.injective.ne_iff]
  constructor
  · rintro ⟨hij, hvi, hvj, hij' | ⟨z, hzv, hnvz, hiz, hjz⟩⟩
    · exact ⟨hij, hvi, hvj, Or.inl hij'⟩
    · exact ⟨hij, hvi, hvj, Or.inr ⟨p z, p.injective.ne hzv, hnvz, hiz, hjz⟩⟩
  · rintro ⟨hij, hvi, hvj, hij' | ⟨z, hzv, hnvz, hiz, hjz⟩⟩
    · exact ⟨hij, hvi, hvj, Or.inl hij'⟩
    · refine ⟨hij, hvi, hvj, Or.inr ⟨p.symm z, ?_, ?_, ?_, ?_⟩⟩
      · intro hz
        apply hzv
        simpa using congrArg p hz
      · simpa using hnvz
      · simpa using hiz
      · simpa using hjz

private lemma eligible_relabel {n : ℕ} (G : Fin n → Fin n → Prop)
    (hG : Eligible G) (p : Equiv.Perm (Fin n)) :
    Eligible (relabel G p) where
  loopless i := hG.loopless (p i)
  symmetric i j := hG.symmetric (p i) (p j)
  edge := by
    obtain ⟨i, j, hij⟩ := hG.edge
    exact ⟨p.symm i, p.symm j, by simpa [relabel] using hij⟩
  degrees i := by
    rw [valency_relabel]
    exact hG.degrees (p i)
  common i j hij := by
    rw [ncard_equiv_congr p (s := {z | relabel G p i z ∧ relabel G p j z})
      (t := {z | G (p i) z ∧ G (p j) z}) fun _ => Iff.rfl]
    exact hG.common (p i) (p j) (p.injective.ne hij)
  triangles v := by
    have htri := hG.triangles (p v)
    rw [valency_relabel]
    rw [ncard_equiv_congr (Equiv.prodCongr p p)
      (s := {e : Fin n × Fin n | relabel G p v e.1 ∧ relabel G p v e.2 ∧ relabel G p e.1 e.2})
      (t := {e : Fin n × Fin n | G (p v) e.1 ∧ G (p v) e.2 ∧ G e.1 e.2})
      fun _ => Iff.rfl]
    exact htri
  partners v i := by
    rw [ncard_equiv_congr p (s := {j | marked (relabel G p) v i j})
      (t := {j | marked G (p v) (p i) j}) fun j => marked_relabel G p v i j]
    exact hG.partners (p v) (p i)
  noTriple v hv i j l hij hjl hli := by
    rw [valency_relabel] at hv
    rw [marked_relabel] at hij hjl hli
    exact hG.noTriple (p v) hv (p i) (p j) (p l) hij hjl hli

private def posCode (n : ℕ) (i j : Fin n) : ℕ := i.val * n + j.val

private lemma posCode_lt {n : ℕ} (i j : Fin n) : posCode n i j < n * n := by
  dsimp only [posCode]
  have hi : i.val + 1 ≤ n := i.isLt
  have hj : j.val < n := j.isLt
  nlinarith

private lemma posCode_inj {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h : posCode n i₁ j₁ = posCode n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  dsimp only [posCode] at h
  have hi : i₁.val = i₂.val := by nlinarith [j₁.isLt, j₂.isLt]
  have hj : j₁.val = j₂.val := by nlinarith
  exact ⟨Fin.ext hi, Fin.ext hj⟩

private def bitWeight (n : ℕ) (i j : Fin n) : ℕ := 2 ^ (n * n - posCode n i j)

private lemma sum_range_pow_two : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k + 1 = 2 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_range_pow_two m
    omega

private lemma tail_sum_lt {n : ℕ} (i₀ a : Fin n) (g : Fin n → Fin n → ℕ)
    (hg : ∀ u v, g u v ≤ bitWeight n u v) :
    ∑ u : Fin n, ∑ v : Fin n, (if posCode n i₀ a < posCode n u v then g u v else 0) <
      bitWeight n i₀ a := by
  classical
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun q => posCode n i₀ a < posCode n q.1 q.2
  have hsum_eq :
      ∑ u : Fin n, ∑ v : Fin n, (if posCode n i₀ a < posCode n u v then g u v else 0) =
        ∑ q ∈ S, g q.1 q.2 := by
    rw [← Fintype.sum_prod_type (f := fun q : Fin n × Fin n => if posCode n i₀ a < posCode n q.1 q.2 then g q.1 q.2 else 0)]
    rw [Finset.sum_filter]
  have hle_wt : ∑ q ∈ S, g q.1 q.2 ≤ ∑ q ∈ S, bitWeight n q.1 q.2 :=
    Finset.sum_le_sum fun q _ => hg q.1 q.2
  let phi : Fin n × Fin n → ℕ := fun q => n * n - posCode n q.1 q.2
  have hinj : ∀ q₁ ∈ S, ∀ q₂ ∈ S, phi q₁ = phi q₂ → q₁ = q₂ := by
    intro q₁ _ q₂ _ hphi
    dsimp only [phi] at hphi
    have hlt1 := posCode_lt q₁.1 q₁.2
    have hlt2 := posCode_lt q₂.1 q₂.2
    have hpc : posCode n q₁.1 q₁.2 = posCode n q₂.1 q₂.2 := by omega
    obtain ⟨h1, h2⟩ := posCode_inj hpc
    exact Prod.ext h1 h2
  have himg : ∑ q ∈ S, bitWeight n q.1 q.2 = ∑ m ∈ S.image phi, 2 ^ m := by
    refine (Finset.sum_image (by
      intro q₁ h1 q₂ h2 hphi
      exact hinj q₁ h1 q₂ h2 hphi)).symm
  have hsub : S.image phi ⊆ Finset.range (n * n - posCode n i₀ a) := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨q, hq, rfl⟩ := hm
    rw [Finset.mem_filter] at hq
    have hlt := posCode_lt q.1 q.2
    rw [Finset.mem_range]
    dsimp only [phi]
    omega
  have hle_range : ∑ m ∈ S.image phi, 2 ^ m ≤ ∑ m ∈ Finset.range (n * n - posCode n i₀ a), 2 ^ m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hgeo := sum_range_pow_two (n * n - posCode n i₀ a)
  dsimp only [bitWeight]
  omega

private noncomputable def score {n : ℕ} (G : Fin n → Fin n → Prop) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n,
    by classical exact if i < j ∧ G i j then bitWeight n i j else 0

end M161Work
open M161Work

theorem verifiedM161 : M161 := by
  intro n k f G hG hdeg
  classical
  let P : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun p => byDegree (relabel G p) k f
  have hid : Equiv.refl (Fin n) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image P (fun p => score (relabel G p)) ⟨Equiv.refl _, hid⟩
  have hp_deg : byDegree (relabel G p) k f := (Finset.mem_filter.mp hp_mem).2
  have hp_elig : Eligible (relabel G p) := eligible_relabel G hG p
  refine ⟨p, hp_elig, hp_deg, ?_⟩
  by_contra hnot
  unfold prefixOrder at hnot
  push Not at hnot
  obtain ⟨i, a, b, hia, hab, hval_eq, hprev, hGib, hnGia⟩ := hnot
  let G' : Fin n → Fin n → Prop := relabel G p
  let s : Equiv.Perm (Fin n) := Equiv.swap a b
  let p' : Equiv.Perm (Fin n) := s.trans p
  let G'' : Fin n → Fin n → Prop := relabel G p'
  have hG''_eq (u v : Fin n) : G'' u v ↔ G' (s u) (s v) := Iff.rfl
  have hp'_deg : byDegree G'' k f := by
    intro v
    have h1 : valency G'' v = valency G' (s v) := valency_relabel G' s v
    rw [h1]
    by_cases hva : v = a
    · rw [hva]
      have hsa : s a = b := Equiv.swap_apply_left a b
      rw [hsa, ← hval_eq]
      exact hp_deg a
    · by_cases hvb : v = b
      · rw [hvb]
        have hsb : s b = a := Equiv.swap_apply_right a b
        rw [hsb, hval_eq]
        exact hp_deg b
      · have hs_fix : s v = v := Equiv.swap_apply_of_ne_of_ne hva hvb
        rw [hs_fix]
        exact hp_deg v
  have hp'_mem : p' ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'_deg⟩
  have hle_max : score G'' ≤ score G' := hp_max p' hp'_mem
  have hab_lt : a < b := Fin.lt_def.mpr (by omega)
  have hia_lt : posCode n i a < posCode n i b := by
    dsimp only [posCode]
    have : a.val < b.val := by omega
    omega
  let term (H : Fin n → Fin n → Prop) (u v : Fin n) : ℕ :=
    if u < v ∧ H u v then bitWeight n u v else 0
  have hpref_eq (u v : Fin n) (hpos : posCode n u v < posCode n i a) :
      term G'' u v = term G' u v := by
    have hu_lt : u.val ≤ i.val := by
      dsimp only [posCode] at hpos
      by_contra hgt
      rw [not_le] at hgt
      have hi1 : i.val + 1 ≤ u.val := hgt
      nlinarith [a.isLt]
    have huv_ne (hu : u < v) : u ≠ a ∧ u ≠ b := by
      have : u.val < a.val := by omega
      constructor <;> intro heq <;> subst heq <;> omega
    by_cases huv : u < v
    · obtain ⟨hua, hub⟩ := huv_ne huv
      have hsu : s u = u := Equiv.swap_apply_of_ne_of_ne hua hub
      by_cases hva : v = a
      · have hui : u < i := by
          rcases lt_trichotomy u i with h | rfl | h
          · exact h
          · rw [hva] at hpos; exact absurd hpos (lt_irrefl _)
          · exfalso; dsimp only [posCode] at hpos; have : i.val + 1 ≤ u.val := h; nlinarith [a.isLt]
        have hiff : G'' u v ↔ G' u v := by
          rw [hva, hG''_eq, hsu, Equiv.swap_apply_left]
          exact (hprev u hui).symm
        simp only [term, huv, hiff, true_and]
      · by_cases hvb : v = b
        · have hui : u < i := by
            by_cases hui_eq : u = i
            · rw [hui_eq, hvb] at hpos
              dsimp only [posCode] at hpos
              omega
            · rcases lt_or_gt_of_ne hui_eq with h | h
              · exact h
              · exfalso; dsimp only [posCode] at hpos; have : i.val + 1 ≤ u.val := h; nlinarith [a.isLt]
          have hiff : G'' u v ↔ G' u v := by
            rw [hvb, hG''_eq, hsu, Equiv.swap_apply_right]
            exact hprev u hui
          simp only [term, huv, hiff, true_and]
        · have hsv : s v = v := Equiv.swap_apply_of_ne_of_ne hva hvb
          have hiff : G'' u v ↔ G' u v := by rw [hG''_eq, hsu, hsv]
          simp only [term, huv, hiff, true_and]
    · simp only [term, huv, false_and, ↓reduceIte]
  have hflip_G' : term G' i a = 0 := by
    dsimp only [term]
    split_ifs with h
    · exact absurd h.2 hnGia
    · rfl
  have hflip_G'' : term G'' i a = bitWeight n i a := by
    have hG''ia : G'' i a := by
      have hsi : s i = i := Equiv.swap_apply_of_ne_of_ne hia.ne (hia.trans hab_lt).ne
      rw [hG''_eq, hsi, Equiv.swap_apply_left]
      exact hGib
    simp only [term, hia, hG''ia, and_self, ↓reduceIte]
  have hsplit (H : Fin n → Fin n → Prop) :
      score H =
        (∑ u : Fin n, ∑ v : Fin n, if posCode n u v < posCode n i a then term H u v else 0) +
        term H i a +
        (∑ u : Fin n, ∑ v : Fin n, if posCode n i a < posCode n u v then term H u v else 0) := by
    have heq_score : score H = ∑ u : Fin n, ∑ v : Fin n, term H u v := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => rfl
    rw [heq_score]
    have hsplit_inner (u v : Fin n) :
        term H u v =
          (if posCode n u v < posCode n i a then term H u v else 0) +
          (if u = i then (if v = a then term H u v else 0) else 0) +
          (if posCode n i a < posCode n u v then term H u v else 0) := by
      rcases lt_trichotomy (posCode n u v) (posCode n i a) with hlt | heq | hgt
      · split_ifs <;> (try omega); subst_vars; omega
      · obtain ⟨rfl, rfl⟩ := posCode_inj heq
        split_ifs <;> omega
      · split_ifs <;> (try omega); subst_vars; omega
    calc
      ∑ u : Fin n, ∑ v : Fin n, term H u v
          = ∑ u : Fin n, ∑ v : Fin n,
              ((if posCode n u v < posCode n i a then term H u v else 0) +
               (if u = i then (if v = a then term H u v else 0) else 0) +
               (if posCode n i a < posCode n u v then term H u v else 0)) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsplit_inner u v
      _ = (∑ u : Fin n, ∑ v : Fin n, if posCode n u v < posCode n i a then term H u v else 0) +
          (∑ u : Fin n, ∑ v : Fin n, if u = i then (if v = a then term H u v else 0) else 0) +
          (∑ u : Fin n, ∑ v : Fin n, if posCode n i a < posCode n u v then term H u v else 0) := by
            simp_rw [Finset.sum_add_distrib]
      _ = (∑ u : Fin n, ∑ v : Fin n, if posCode n u v < posCode n i a then term H u v else 0) +
          term H i a +
          (∑ u : Fin n, ∑ v : Fin n, if posCode n i a < posCode n u v then term H u v else 0) := by
            congr 2
            simp
  have hpre_eq :
      (∑ u : Fin n, ∑ v : Fin n, if posCode n u v < posCode n i a then term G'' u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, if posCode n u v < posCode n i a then term G' u v else 0 := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · exact hpref_eq u v h
    · rfl
  have htail :
      (∑ u : Fin n, ∑ v : Fin n, if posCode n i a < posCode n u v then term G' u v else 0) <
        bitWeight n i a :=
    tail_sum_lt i a (term G') fun u v => by
      dsimp only [term]
      split_ifs <;> simp
  rw [hsplit G'', hsplit G', hpre_eq, hflip_G', hflip_G''] at hle_max
  omega

end Sphere.Proofs
