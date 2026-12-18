import SphereWork.M625.Symmetry
import SphereWork.M625.Chart

/-!
# Twenty symmetries of the bipyramid

Read the pole swap at vertex 0 and the shift and orientation at vertices
2 and 3. This gives a left inverse for the family of permutations.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


def mirrorIndex : Equiv.Perm I where
  toFun i := if i.val < 2 then i else pentRingIndex (7-i.val)
  invFun i := if i.val < 2 then i else pentRingIndex (7-i.val)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def mirrorIso : O := turnIsometry 0 (-1) 1 (Or.inr rfl) (Or.inl rfl)

theorem mirrorFix : diagonalAction mirrorIso mirrorIndex bipyramid = bipyramid := by
  rw [bip_eq]
  funext i
  rw [diagonalAction_apply]
  change turn 0 (-1) 1 (B (mirrorIndex i)) = B i
  apply ext3 <;> fin_cases i <;>
    norm_num [mirrorIndex,pentRingIndex,turn,xyz,B]

def Fixes (σ : Equiv.Perm I) : Prop :=
  ∃ Q : O, diagonalAction Q σ bipyramid = bipyramid

theorem fixes_id : Fixes (Equiv.refl I) := ⟨LinearIsometryEquiv.refl ℝ E,rfl⟩

theorem Fixes.trans {σ τ : Equiv.Perm I} (hσ : Fixes σ) (hτ : Fixes τ) :
    Fixes (σ.trans τ) := by
  obtain ⟨Q,hQ⟩ := hσ
  obtain ⟨R,hR⟩ := hτ
  refine ⟨R.trans Q,?_⟩
  change diagonalAction Q σ (diagonalAction R τ bipyramid) = bipyramid
  rw [hR,hQ]

def spinPow : ℕ → Equiv.Perm I
  | 0 => Equiv.refl I
  | k+1 => (spinPow k).trans spinIndex

theorem spinPow_fixes (k : ℕ) : Fixes (spinPow k) := by
  induction k with
  | zero => exact fixes_id
  | succ _ ih => exact ih.trans ⟨spinIso,spinFix⟩

abbrev OrbitLabel := Fin 5 × Bool × Bool

def index (a : OrbitLabel) : Equiv.Perm I :=
  ((if a.2.1 then mirrorIndex else Equiv.refl I).trans (spinPow a.1.val)).trans
    (if a.2.2 then reflectIndex else Equiv.refl I)

theorem index_fixes (a : OrbitLabel) : Fixes (index a) := by
  unfold index
  apply Fixes.trans
  · refine Fixes.trans ?_ (spinPow_fixes _)
    split
    · exact ⟨mirrorIso,mirrorFix⟩
    · exact fixes_id
  · split
    · exact ⟨reflectIso,reflectFix⟩
    · exact fixes_id

def decode (σ : Equiv.Perm I) : OrbitLabel :=
  (⟨(7-(σ 2).val)%5,by omega⟩,decide (σ 3 = spinIndex (σ 2)),decide (σ 0 = 1))

theorem decode_index : ∀ a : OrbitLabel, decode (index a) = a := by decide

theorem index_injective : Function.Injective index :=
  Function.LeftInverse.injective decode_index

end
end Sphere.Proofs.M625
