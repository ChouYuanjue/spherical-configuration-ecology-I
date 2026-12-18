import SphereWork.M564.Strong

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Real

/-- Reconstruction is affine on the unit configurations. -/
def recQ (x : Vec 8) : Fin 3 → Fin 3 → ℝ :=
  let u := x 3 * √2
  let v := x 4 * √6
  ![![(16+3*u+v)/6,x 5/√2,x 6/√2],
    ![x 5/√2,(16-3*u+v)/6,x 7/√2],
    ![x 6/√2,x 7/√2,(8-v)/3]]

lemma recQ_reg (a b) : ContDiff ℝ 2 (fun x => recQ x a b) := by
  fin_cases a <;> fin_cases b <;> simp [recQ] <;> fun_prop

lemma reconstruct {X : Points 8} (u : UnitPoints X) (a b) :
    quad X a b = recQ (strong X) a b := by
  have cd : strong X 3 * √2 = quad X 0 0 - quad X 1 1 := div_mul_cancel₀ _ (by positivity)
  have ce : strong X 4 * √6 = quad X 0 0 + quad X 1 1 - 2*quad X 2 2 :=
    div_mul_cancel₀ _ (by positivity)
  have cf : strong X 5 / √2 = quad X 0 1 := mul_div_cancel_left₀ _ (by positivity)
  have cg : strong X 6 / √2 = quad X 0 2 := mul_div_cancel_left₀ _ (by positivity)
  have ch : strong X 7 / √2 = quad X 1 2 := mul_div_cancel_left₀ _ (by positivity)
  have h := trace_quad u
  fin_cases a <;> fin_cases b <;> simp only [recQ,cd,ce,cf,cg,ch]
  · change quad X 0 0 = (16+3*(quad X 0 0 - quad X 1 1)+(quad X 0 0 + quad X 1 1 - 2*quad X 2 2))/6
    linarith
  · rfl
  · rfl
  · exact quad_symm X _ _
  · change quad X 1 1 = (16-3*(quad X 0 0 - quad X 1 1)+(quad X 0 0 + quad X 1 1 - 2*quad X 2 2))/6
    linarith
  · rfl
  · exact quad_symm X _ _
  · exact quad_symm X _ _
  · change quad X 2 2 = (8-(quad X 0 0 + quad X 1 1 - 2*quad X 2 2))/3
    linarith

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

def Reads (F : Points 8 → W) (r : ℕ) :=
  ∀ a : Slot r, ∃ g : W → ℝ, ContDiff ℝ 2 g ∧
    ∀ X : Points 8, UnitPoints X → components X r a = g (F X)

lemma reads_zero (F : Points 8 → W) : Reads F 0 := by
  intro a
  exact ⟨fun _ => 8,contDiff_const,fun _ _ => by simp [components]⟩

lemma reads1 : Reads strong 1 := by
  intro a
  have h (X : Points 8) (i : Fin 3) : mu X i = strong X (Fin.castAdd 5 i) := by
    fin_cases i <;> rfl
  exact ⟨fun x => x (Fin.castAdd 5 (a 0)),by fun_prop,fun X _ => by rw [comp₁,h]⟩

lemma reads2 : Reads strong 2 := by
  intro a
  exact ⟨fun x => recQ x (a 0) (a 1),recQ_reg _ _,
    fun X u => by rw [comp₂,reconstruct u]⟩

lemma strong_reads (j : Fin 3) : Reads strong j.val := by
  fin_cases j
  · exact reads_zero _
  · exact reads1
  · exact reads2

lemma both_reads (j : Fin 4) : Reads both j.val := by
  by_cases e : j.val < 3
  · intro a
    obtain ⟨g,c,h⟩ := strong_reads ⟨j.val,e⟩ a
    exact ⟨fun p => g p.1,c.comp contDiff_fst,h⟩
  · have : j.val = 3 := by omega
    rw [this]
    intro a
    refine ⟨fun p => p.2 (Fintype.equivFin _ a),by fun_prop,fun X _ => ?_⟩
    simp [both,cub]

end Sphere.Proofs.M564Work
