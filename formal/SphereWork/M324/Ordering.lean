import SphereWork.M324.Matching

noncomputable section
namespace Sphere.Proofs.M324Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/- The unmatched vertex attaches to some endpoint of one matched edge.
Orient the resulting path and orient the other two pairs independently.
The choice of the pair listed first is immaterial. -/

def relabel (w : Table) (p : Equiv.Perm Vertex) : Table := fun i j => w (p i) (p j)

private def Covered (w : Table) := ∃ p : Equiv.Perm Vertex, PairCase (relabel w p)

variable {w : Table} {a b c d e f g : Vertex}

private lemma finish_order (hn : [a,b,c,d,e,f,g].Nodup)
    (ab : Strong w a b) (bc : Strong w b c) (de : Strong w d e) (fg : Strong w f g)
    (ac : w b c ≤ w a b) (ad : w a d ≤ w a e) (af : w a f ≤ w a g) : Covered w := by
  let v : Vertex → Vertex := [a,b,c,d,e,f,g].get
  have hv : Function.Injective v := List.nodup_iff_injective_get.mp hn
  let p := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
  exact ⟨p, ab, bc, de, fg, ac, ad, af⟩

private lemma order_last (h : Links w) (hn : [a,b,c,d,e,f,g].Nodup)
    (ab : Strong w a b) (bc : Strong w b c) (de : Strong w d e) (fg : Strong w f g)
    (ac : w b c ≤ w a b) (ad : w a d ≤ w a e) : Covered w := by
  rcases le_total (w a f) (w a g) with af | ag
  · exact finish_order hn ab bc de fg ac ad af
  · refine finish_order ?_ ab bc de (h.flip fg) ac ad ag
    simp [List.nodup_cons] at hn ⊢
    grind

private lemma order_pairs (h : Links w) (hn : [a,b,c,d,e,f,g].Nodup)
    (ab : Strong w a b) (bc : Strong w b c) (de : Strong w d e) (fg : Strong w f g)
    (ac : w b c ≤ w a b) : Covered w := by
  rcases le_total (w a d) (w a e) with ad | ae
  · exact order_last h hn ab bc de fg ac ad
  · refine order_last h ?_ ab bc (h.flip de) fg ac ae
    simp [List.nodup_cons] at hn ⊢
    grind

private lemma order_path (h : Links w) (hw : Moments w) (hn : [a,b,c,d,e,f,g].Nodup)
    (ab : Strong w a b) (bc : Strong w b c) (de : Strong w d e) (fg : Strong w f g) :
    Covered w := by
  rcases le_total (w b c) (w a b) with ac | ca
  · exact order_pairs h hn ab bc de fg ac
  · refine order_pairs h ?_ (h.flip bc) (h.flip ab) de fg ?_
    · simp [List.nodup_cons] at hn ⊢
      grind
    · rwa [hw.symm b a, hw.symm c b]

lemma cover (h : Links w) (hw : Moments w) :
    ∃ p : Equiv.Perm Vertex, PairCase (relabel w p) := by
  obtain ⟨a,b,c,d,e,f,hn,ab,cd,ef⟩ := three_edges h
  obtain ⟨g,hg⟩ := fresh [a,b,c,d,e,f] (by simp)
  obtain ⟨v,gv⟩ := h.next g
  have hv : v ∈ [a,b,c,d,e,f] := by
    by_contra no
    have nd : [v,g,a,b,c,d,e,f].Nodup :=
      List.nodup_cons.mpr ⟨fun m => (List.mem_cons.mp m).elim (h.ne gv).symm no,
          List.nodup_cons.mpr ⟨hg, hn⟩⟩
    have := nd.length_le_card
    simp [Vertex] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  change Covered w
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · refine order_path h hw ?_ gv ab cd ef
    exact List.nodup_cons.mpr ⟨hg,hn⟩
  · refine order_path h hw ?_ gv (h.flip ab) cd ef
    simp [List.nodup_cons] at hn hg ⊢
    grind
  · refine order_path h hw ?_ gv cd ab ef
    simp [List.nodup_cons] at hn hg ⊢
    grind
  · refine order_path h hw ?_ gv (h.flip cd) ab ef
    simp [List.nodup_cons] at hn hg ⊢
    grind
  · refine order_path h hw ?_ gv ef ab cd
    simp [List.nodup_cons] at hn hg ⊢
    grind
  · refine order_path h hw ?_ gv (h.flip ef) ab cd
    simp [List.nodup_cons] at hn hg ⊢
    grind

end Sphere.Proofs.M324Work
