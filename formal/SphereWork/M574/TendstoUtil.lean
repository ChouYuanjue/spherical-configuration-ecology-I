import Mathlib.Topology.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

open scoped Topology
noncomputable section
open Filter
namespace Sphere.Work.M574

lemma tendsto_sum_finset {ι α β : Type*} [TopologicalSpace α] [NormedAddCommGroup β]
    (s : Finset ι) {f : ι → α → β} {l : Filter α} {a : ι → β}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (tendsto_const_nhds : Tendsto (fun _ : α => (0 : β)) l (𝓝 0))
  | insert j s hj ih =>
      have h1 := h j (Finset.mem_insert_self j s)
      have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have h12 := h1.add h2
      simpa [Finset.sum_insert hj] using h12

end Sphere.Work.M574
