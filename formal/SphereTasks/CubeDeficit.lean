import Mathlib.Analysis.Calculus.Deriv.Pow
import SphereTasks.Part5
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- §8.12.5–6. The three coordinates are the scaled deficits σᵢ = (q-tᵢ)/ε. -/
noncomputable section
open Filter
open scoped Topology
namespace Sphere.Tasks.CubeDeficit

/-- Inverse at n = (-1,-1,2)/√6, restricted to the j-th coordinate line. -/
def axis (j : Fin 3) (t : ℝ) : Fin 3 → ℝ :=
  ![-1 + (if j = 0 then t else 0) - 2*t/3,
    -1 + (if j = 1 then t else 0) - 2*t/3,
     2 + (if j = 2 then t else 0) + t/3]

def limitEnergy (j : Fin 3) (t : ℝ) : ℝ :=
  8 * ∑ i, (axis j t i)^2

def slope : Fin 3 → ℝ := ![16,16,64]

theorem limit_deriv (j : Fin 3) :
    HasDerivAt (limitEnergy j) (slope j) 0 := by
  have eq : limitEnergy j = fun t => 48 + slope j*t +
      (if j = 2 then 64/3 else 16/3)*t^2 := by
    funext t
    fin_cases j <;> norm_num [limitEnergy, Fin.sum_univ_succ, axis, slope] <;> ring
  rw [eq]
  simpa using! (((hasDerivAt_const (0 : ℝ) (48 : ℝ)).add
    ((hasDerivAt_id' (0 : ℝ)).const_mul (slope j))).add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (if j = 2 then (64:ℝ)/3 else 16/3)))

/-- Apply to the joint limit in ε, n and σ, not just the central ray. -/
theorem uniform_bounds {α : Type*} {l : Filter α} (D : α → Fin 3 → ℝ)
    (h : ∀ j, Tendsto (fun a => D a j) l (𝓝 (deriv (limitEnergy j) 0))) :
    ∀ᶠ a in l, ∀ j, 8 < D a j ∧ D a j < 72 := by
  apply eventually_all.mpr
  intro j
  have hj := h j
  rw [(limit_deriv j).deriv] at hj
  have hs : slope j ∈ Set.Ioo (8:ℝ) 72 := by
    fin_cases j <;> norm_num [slope, Set.mem_Ioo]
  exact hj.eventually (Ioo_mem_nhds hs.1 hs.2)

/-- D is the derivative after division by ε². Each group has four edges. -/
def weight (ε D : ℝ) := ε * D / 4

theorem multiplier {ε D : ℝ} (he : 0 < ε) (hd : 0 < D) :
    0 < weight ε D ∧ ε^2 * D = 4 * ε * weight ε D ∧
    Real.exp (-ε * (-Real.log (weight ε D) / ε)) = weight ε D := by
  have hw : 0 < weight ε D := by unfold weight; positivity
  refine ⟨hw, by unfold weight; ring, ?_⟩
  rw [show -ε * (-Real.log (weight ε D) / ε) = Real.log (weight ε D) by
    field_simp, Real.exp_log hw]

end Sphere.Tasks.CubeDeficit
