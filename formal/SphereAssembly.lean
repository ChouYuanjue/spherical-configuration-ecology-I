import SphereFinite
import Mathlib.Tactic.NormNum

noncomputable section
open MeasureTheory
namespace Sphere
variable {n : ℕ}

-- The following ARE conditional proofs. No assumption is a new axiom.
theorem shapes_mono {P Q : Points n → Prop}
    (h : ∀ X, Configuration X → P X → Q X) : Shapes P ⊆ Shapes Q := by
  rintro K ⟨X, hx, hp, he⟩
  exact ⟨X, hx, h X hx hp, he⟩

theorem finite_to_real {X : Points n} (h : FiniteRealizable X) : Realizable X := by
  obtain ⟨k,hk⟩ := h
  exact finite_sound n k X hk

variable {G : Set (E → E)} {L : List ℕ} {d : ℕ}

theorem Row.occurs (h : Row n G L d) : Occurs n G L := by
  obtain ⟨_, U, _, ⟨p, hp, X, hx, ht, he⟩, _, hs⟩ := h
  exact ⟨X, ht, finite_to_real (hs X hx ht (he ▸ hp))⟩

theorem all_occur (rows : Theorem11) : AllOccur := by
  obtain ⟨a,b,c,e,g,h,i,j,k,l,m,_⟩ := rows
  exact ⟨a.occurs,b.occurs,c.occurs,e.occurs,g.occurs,h.occurs,
    i.occurs,j.occurs,k.occurs,l.occurs,m.occurs⟩

theorem listed (cand : Candidates) (mir : Theorem12) (four : NoFourPairs)
    (geom : SingleMirrorGeometry) : OnlyListed := by
  obtain ⟨seven, eight⟩ := cand
  obtain ⟨m71, m84, m82⟩ := mir
  constructor
  · intro X hx
    rcases seven X hx with ok | cs
    · exact ok
    obtain ⟨u, hu, hc, hn⟩ := geom 7 X _ hx.choose_spec.2.1 cs
    obtain ⟨v, hv⟩ := m71 hx.choose X u hx.choose_spec.1 hx.choose_spec.2 hu hc
    exact (hn v hv).elim
  · intro X hx nt
    rcases eight X hx with ok | bad | cs4 | cs2 | t
    · exact ok
    · exact (four X hx bad).elim
    · obtain ⟨u, hu, hc, hn⟩ := geom 8 X _ hx.choose_spec.2.1 cs4
      obtain ⟨v, hv, _⟩ := m84 hx.choose X u hx.choose_spec.1 hx.choose_spec.2 hu hc
      exact (hn v hv).elim
    · obtain ⟨u, hu, hc, hn⟩ := geom 8 X _ hx.choose_spec.2.1 cs2
      obtain ⟨v, hv, _⟩ := m82 hx.choose X u hx.choose_spec.1 hx.choose_spec.2 hu hc
      exact (hn v hv).elim
    · exact (nt t).elim

theorem dim_or {P Q : Points n → Prop} {b : ℕ}
    (hp : dimH (Shapes P) ≤ b) (hq : dimH (Shapes Q) ≤ b) :
    dimH (Shapes (fun X => P X ∨ Q X)) ≤ b := by
  have h : Shapes (fun X => P X ∨ Q X) ⊆ Shapes P ∪ Shapes Q := by
    rintro K ⟨X,hx,hp' | hq',he⟩
    · exact Or.inl ⟨X,hx,hp',he⟩
    · exact Or.inr ⟨X,hx,hq',he⟩
  exact (dimH_mono h).trans ((dimH_union _ _).le.trans (max_le hp hq))

theorem Row.bound (h : Row n G L d) {b : ℕ} (hd : d ≤ b) :
    dimH (Shapes (fun X : Points n => HasType X G L)) ≤ b :=
  h.1.trans (Nat.cast_le.mpr hd)

theorem Row.lower (h : Row n G L d) : (d : ENNReal) ≤ dimH (R n) := by
  obtain ⟨_, U, _, _, he, hs⟩ := h
  apply he.ge.trans
  apply dimH_mono
  rintro p ⟨hp, X, hx, ht, hX⟩
  exact ⟨X, hx, finite_to_real (hs X hx ht (hX ▸ hp)), hX⟩

theorem dim_bounds (rows : Theorem11) (cl : OnlyListed) :
    dimH (R 7) = 11 ∧ 7 ≤ dimH (R 8) ∧ dimH R8nontrivial ≤ 7 := by
  obtain ⟨a,b,c,e,g,h,i,j,k,l,m,_⟩ := rows
  have ub7 : dimH (Shapes Seven) ≤ ((11 : ℕ) : ENNReal) :=
    dim_or (a.bound (by decide)) (dim_or (b.bound (by decide))
      (dim_or (c.bound (by decide)) (dim_or (e.bound (by decide))
        (dim_or (g.bound (by decide)) (h.bound (by decide))))))
  have ub8 : dimH (Shapes Eight) ≤ ((7 : ℕ) : ENNReal) :=
    dim_or (i.bound (by decide)) (dim_or (j.bound (by decide))
      (dim_or (k.bound (by decide)) (dim_or (l.bound (by decide)) (m.bound (by decide)))))
  have h7 : R 7 ⊆ Shapes Seven := shapes_mono (fun X _ hx => cl.1 X hx)
  have h8 : R8nontrivial ⊆ Shapes Eight :=
    shapes_mono (fun X _ hx => cl.2 X hx.1 hx.2)
  have a7 := le_antisymm ((dimH_mono h7).trans ub7) (h.lower)
  have a8 := (dimH_mono h8).trans ub8
  have l8 := l.lower
  norm_num at a7 a8 l8
  exact ⟨a7,l8,a8⟩

theorem assemble13 (rows : Theorem11) (mir : Theorem12) (cand : Candidates)
    (four : NoFourPairs) (cs : SingleMirrorGeometry) (geo : EightGeometry)
    (ambient : dimH (Shapes (fun _ : Points 8 => True)) ≤ 13) :
    Theorem13 := by
  have cl := listed cand mir four cs
  obtain ⟨d7, lb, ub⟩ := dim_bounds rows cl
  refine ⟨all_occur rows, cl, ?_, d7, lb, ?_, ?_, ?_⟩
  · intro X hx hg
    obtain ⟨nt, sizes⟩ := geo.2.2 X hx.choose_spec.2.1 hg
    exact sizes (cl.2 X hx nt)
  · have sub : R 8 ⊆ Shapes (fun _ : Points 8 => True) :=
      shapes_mono (fun _ _ _ => trivial)
    exact (dimH_mono sub).trans ambient
  · exact ⟨fun hn X hx => geo.1 X hx.choose_spec.2.1 (cl.2 X hx (hn X hx)),
      fun hh X hx => geo.2.1 X hx.choose_spec.2.1 (hh X hx)⟩
  · intro hn
    have sub : R 8 ⊆ R8nontrivial := shapes_mono (fun X _ hx => ⟨hx, hn X hx⟩)
    exact le_antisymm ((dimH_mono sub).trans ub) lb

-- Section 11.1 also gives equality for the nontrivial part, unconditionally on C1.
theorem dim_nontrivial (rows : Theorem11) (cl : OnlyListed) (geo : EightGeometry) :
    dimH R8nontrivial = 7 := by
  have ub := (dim_bounds rows cl).2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_,_⟩ := rows
  obtain ⟨_,U,_,_,he,hs⟩ := h
  have sub : U ∩ Shapes (fun X : Points 8 => HasType X C2 [2,2,2,2]) ⊆ R8nontrivial := by
    rintro p ⟨hp, X, hx, ht, hX⟩
    have hr := finite_to_real (hs X hx ht (hX ▸ hp))
    have hh := geo.1 X hx (Or.inr (Or.inr (Or.inr (Or.inl ht))))
    exact ⟨X,hx,⟨hr,geo.2.1 X hx hh⟩,hX⟩
  have lb := he.ge.trans (dimH_mono sub)
  norm_num at lb
  exact le_antisymm ub lb

#print axioms Sphere.dim_nontrivial
#print axioms Sphere.assemble13
end Sphere
