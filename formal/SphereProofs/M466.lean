import SphereTasks.Part4

namespace Sphere.Proofs
open Sphere.Tasks

namespace M466Work

/-- Change variables on both competitors, with no additive constant. -/
private lemma spectrum_min (X : Points 7) (hX : Realizable X) :
    ∃ f, Spectrum f ∧ Minimum (dot f) X := by
  obtain ⟨V,hV,h⟩ := hX
  let f : ℝ → ℝ := fun t => V (2-2*t)
  have eq (Y : Points 7) (hy : Configuration Y) :
      Energy (dot f) Y = Energy (chord V) Y := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold dot f chord
    rw [norm_sub_sq_real, hy.2 i, hy.2 j]
    congr 1
    ring
  refine ⟨f, ⟨V,hV,0,fun _ _ => (add_zero _).symm⟩, h.1, fun Y hy => ?_⟩
  rw [eq X h.1, eq Y hy]
  exact h.2 Y hy

end M466Work

theorem verifiedM466 (hM442 : M442) (hM443 : M443) (hM447 : M447) (hM452 : M452) (hM461 : M461) (hM462 : M462) (hM463 : M463) (hM464 : M464) (hM465 : M465) : M466 := by
  constructor
  · intro X hx
    by_cases h : hasHigh X
    · by_cases h5 : rotOrder X 5
      · exact .inl (.inl (hM442 X hx h5).2)
      · have h3 := (hM443.1 X hx h h5).1
        obtain ⟨f,hf,hm⟩ := M466Work.spectrum_min X hx
        exact .inl (.inr (.inl ((hM452 f hf).2 X hm h3).1))
    · rcases (hM461 7 (.inl rfl) X hx).2 h with h1 | h2 | hd
      · rcases hM462.1 X hx h1 with t | s | s
        · exact .inl (.inr (.inr (.inr (.inr (.inr t)))))
        · exact .inl (.inr (.inr (.inl s)))
        · exact .inr s
      · rcases hM463.1 X hx h2 with t | m
        · exact .inl (.inr (.inr (.inr (.inl t))))
        · exact .inl (.inr (.inr (.inr (.inr (.inl (hM464.1 X hx m))))))
      · exact (hM465.1 X hx hd).elim
  · intro X hx
    by_cases h : hasHigh X
    · exact .inl (.inl (hM447 X hx h).1)
    rcases (hM461 8 (.inr rfl) X hx).2 h with h1 | h2 | hd
    · rcases hM462.2 X hx h1 with t | s | s
      · exact .inr (.inr (.inr (.inr t)))
      · exact .inr (.inr (.inl s))
      · exact .inr (.inr (.inr (.inl s)))
    · rcases hM463.2 X hx h2 with t | m
      · exact .inl (.inr (.inr (.inr (.inl t))))
      · rcases hM464.2 X hx m with p | p
        · exact .inl (.inr (.inr (.inl p)))
        · exact .inr (.inl p)
    · rcases hM465.2 X hx hd with t | t
      · exact .inl (.inr (.inl t))
      · exact .inl (.inr (.inr (.inr (.inr t))))

end Sphere.Proofs
