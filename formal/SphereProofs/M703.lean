import SphereWork.M703.Tree

namespace Sphere.Proofs

open Sphere
open Sphere.Tasks
open Sphere.Work.M703

theorem verifiedM703 (hM701 : M701) : M703 := by
  intro a b c d hb0 hba hc0 hcd hda ha X hMax hDot
  have ha' : a ≤ (896 : ℝ) / 1000 := by norm_num at ha ⊢; linarith
  let x : Fin 4 → ℝ := ![a, b, c, d]
  have hx0 : x 0 = a := rfl
  have hx1 : x 1 = b := rfl
  have hx2 : x 2 = c := rfl
  have hx3 : x 3 = d := rfl
  have hdom : Dom x := by
    simpa only [Dom, hx0, hx1, hx2, hx3] using ⟨hb0, hba, hc0, hcd, hda, ha', hMax, hDot⟩
  have hx_start : InBox4 startBox4 x :=
    ⟨inDom_le_aMax (by linarith) ha', inDom_le_aMax hb0 (by linarith),
     inDom_le_aMax hc0 (by linarith), inDom_le_aMax (by linarith) (by linarith)⟩
  simpa only [Goal, X, hx0, hx1, hx2, hx3] using Sphere.Work.M703.root_sound hM701 hx_start hdom

end Sphere.Proofs
