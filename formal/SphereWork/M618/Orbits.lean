import SphereTasks.Part5
import SphereTasks.Part6

noncomputable section
open scoped RealInnerProductSpace
namespace Sphere.Proofs.M618Work
open Sphere.Tasks

/-- The poles are exchanged and the equator is reflected about vertex 2. -/
def flip7 : Fin 7 → Fin 7 := ![1, 0, 2, 6, 5, 4, 3]

/-- Pole edge, five spokes, three sides, three diagonals. -/
def reps : Fin 12 → Fin 7 × Fin 7 :=
  ![(0,1), (0,2), (0,3), (0,4), (0,5), (0,6),
    (2,3), (3,4), (4,5), (2,4), (3,5), (6,3)]

private theorem reps_ne : ∀ k, (reps k).1 ≠ (reps k).2 := by decide

private theorem cover : ∀ i j : Fin 7, i ≠ j → ∃ k : Fin 12,
    reps k = (i,j) ∨ reps k = (j,i) ∨
    reps k = (flip7 i,flip7 j) ∨ reps k = (flip7 j,flip7 i) := by
  decide

def values (X : Points 7) (σ : Equiv.Perm (Fin 7)) (k : Fin 12) : ℝ :=
  ⟪X (σ (reps k).1), X (σ (reps k).2)⟫

structure Frame (X : Points 7) where
  σ : Equiv.Perm (Fin 7)
  R : O
  invol : ∀ x, R (R x) = x
  acts : ∀ i, R (X (σ i)) = X (σ (flip7 i))

variable {X : Points 7}

theorem Frame.symm_mem (F : Frame X) : (F.R : E → E) ∈ FullGroup X := by
  have h (i : Fin 7) : F.R (X i) ∈ Set.range X := by
    obtain ⟨j,rfl⟩ := F.σ.surjective i
    exact ⟨_, (F.acts j).symm⟩
  refine ⟨⟨F.R,rfl⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact h i
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,h i,F.invol _⟩

private def swapPair (p : E × E) := p.swap
private def actPair (R : O) (p : E × E) := (R p.1, R p.2)

private def Same (R : O) (p q : E × E) : Prop :=
  q = p ∨ q = swapPair p ∨ q = actPair R p ∨ q = swapPair (actPair R p)

private theorem same_inner {p q : E × E} {R : O} (h : Same R p q) :
    ⟪q.1,q.2⟫ = ⟪p.1,p.2⟫ := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact real_inner_comm _ _
  · exact R.inner_map_map _ _
  · exact (real_inner_comm _ _).trans (R.inner_map_map _ _)

private theorem via_rep (F : Frame X) (i j : Fin 7) (h : i ≠ j) :
    ∃ k, Same F.R (X i, X j) (X (F.σ (reps k).1), X (F.σ (reps k).2)) := by
  obtain ⟨a,rfl⟩ := F.σ.surjective i
  obtain ⟨b,rfl⟩ := F.σ.surjective j
  obtain ⟨k,hk⟩ := cover a b (fun e => h (congrArg F.σ e))
  refine ⟨k, ?_⟩
  rcases hk with e | e | e | e <;> rw [e]
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl (by simp [actPair,F.acts])))
  · exact .inr (.inr (.inr (by simp [swapPair,actPair,F.acts])))

theorem Frame.range_eq (F : Frame X) : Set.range (values X F.σ) = InnerValues X := by
  ext t
  constructor
  · rintro ⟨k,rfl⟩
    rcases lt_or_gt_of_ne (F.σ.injective.ne (reps_ne k)) with h|h
    · exact ⟨_,_,h,rfl⟩
    · exact ⟨_,_,h,real_inner_comm _ _⟩
  · rintro ⟨i,j,h,rfl⟩
    obtain ⟨k,hk⟩ := via_rep F i j h.ne
    exact ⟨k,same_inner hk⟩

theorem Frame.count (F : Frame X) (h : Function.Injective (values X F.σ)) :
    (InnerValues X).ncard = 12 := by
  rw [← F.range_eq, Set.ncard_range_of_injective h]
  simp

private theorem same_via {R : O} (hi : ∀ x, R (R x) = x) {p q r : E × E}
    (h : Same R p r) (g : Same R q r) : Same R p q := by
  obtain ⟨p₁,p₂⟩ := p
  have aux {s : E × E} (hs : Same R s r) : Same R r s := by
    rcases hs with rfl|rfl|rfl|rfl <;> simp [Same,swapPair,actPair,hi]
  have h' := aux g
  clear aux g
  rcases h with rfl|rfl|rfl|rfl <;> rcases h' with rfl|rfl|rfl|rfl <;>
    simp [Same,swapPair,actPair,hi]

theorem Frame.grouped (F : Frame X) (h : Function.Injective (values X F.σ)) :
    groupedByOrbits X := by
  intro i j a b hij hab eq
  obtain ⟨k,hk⟩ := via_rep F i j hij.ne
  obtain ⟨l,hl⟩ := via_rep F a b hab.ne
  have e : k = l := h ((same_inner hk).trans (eq.trans (same_inner hl).symm))
  subst l
  have hid : id ∈ FullGroup X :=
    ⟨⟨LinearIsometryEquiv.refl ℝ E,rfl⟩,Set.image_id _⟩
  rcases same_via F.invol hk hl with he|he|he|he
  · exact ⟨_,hid,.inl ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩⟩
  · exact ⟨_,hid,.inr ⟨(congrArg Prod.snd he).symm,(congrArg Prod.fst he).symm⟩⟩
  · exact ⟨_,F.symm_mem,.inl ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩⟩
  · exact ⟨_,F.symm_mem,.inr ⟨(congrArg Prod.snd he).symm,(congrArg Prod.fst he).symm⟩⟩

end Sphere.Proofs.M618Work
