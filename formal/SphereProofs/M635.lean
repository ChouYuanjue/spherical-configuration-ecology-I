import SphereTasks.Part2
import SphereTasks.Part5
import SphereTasks.Part6
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace Sphere.Proofs
open Sphere.Tasks

namespace M635Aux

abbrev P := Points 7
abbrev J := Fin 50
abbrev L := Option (Option J)

-- Fifty tiny atoms suffice for the crude bound of 7² labeled entries.
-- Weight each at t = 1, so the energy cost is uniform up to collisions.
def node : L → ℝ
  | none => 1/2
  | some none => 10^8
  | some (some i) => (i.val:ℝ)+1

def weight : L → ℝ
  | none => 2
  | some none => (1/10^8) * Real.exp (-(10^8)*(111/500))
  | some (some i) => (1/10^10) * Real.exp (-node (some (some i)))

lemma node_pos (i : L) : 0 < node i := by
  rcases i with _|(_|i) <;> simp [node]
  positivity

lemma wt_pos (i : L) : 0 < weight i := by
  rcases i with _|(_|i) <;> simp only [weight] <;> positivity

def μ : Measure ℝ := ∑ i, ENNReal.ofReal (weight i) • Measure.dirac (node i)

lemma mass (i : L) {s : Set ℝ} (hs : node i ∈ s) : μ s ≠ 0 := by
  rw [μ,sum_apply]
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => (bot_le : (0:ℝ≥0∞) ≤
    ((ENNReal.ofReal (weight j) • Measure.dirac (node j)) s))) (Finset.mem_univ i))
  rw [smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem hs,mul_one]
  exact ENNReal.ofReal_pos.mpr (wt_pos i)

lemma positive : PosMeasure μ := by
  refine ⟨?_,?_,?_⟩
  · intro he
    exact mass none (mem_univ _) (by simp [he])
  · rw [μ,sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have ha : node i ∉ Set.Iic (0:ℝ) := not_le.mpr (node_pos i)
    simp [smul_apply,ha]
  · intro t _
    exact integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

lemma nodes (X : P) : AtLeastNodes μ ((InnerValues X).ncard+1) := by
  have hs : InnerValues X ⊆ range (fun ij : Fin 7 × Fin 7 => ⟪X ij.1,X ij.2⟫) := by
    rintro t ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  have hn : (InnerValues X).ncard ≤ 49 := by
    refine (ncard_le_ncard hs (finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le).trans (by simp)
  let ι := fun i : Fin ((InnerValues X).ncard+1) => (⟨i.val,by omega⟩ : J)
  refine ⟨fun i => node (some (some (ι i))),?_,fun i => ⟨node_pos _,fun r hr =>
    mass _ (Metric.mem_ball_self hr)⟩⟩
  intro i j hij
  apply Fin.ext
  simpa [node,ι] using hij

def atomCost (X : P) (i : L) := weight i * Energy (dot (expPot (node i))) X
def bill (X : P) := ∑ i,atomCost X i
def energy : P → ℝ := Energy (dot explicitSeven)

lemma atom_nn (X : P) (i : L) : 0 ≤ atomCost X i := by
  exact mul_nonneg (wt_pos i).le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma value (X : P) : Extended μ X = ENNReal.ofReal (bill X) := by
  rw [Extended,μ,lintegral_finsetSum_measure,bill,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => atom_nn X i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,atomCost,ENNReal.ofReal_mul (wt_pos i).le]

lemma first_two (X : P) : atomCost X none + atomCost X (some none) = energy X := by
  simp only [atomCost,energy,Energy,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [dot,expPot,explicitSeven,node,weight]
  rw [mul_assoc,← Real.exp_add]
  ring_nf

lemma extra (X : P) : bill X = energy X + ∑ i : J,atomCost X (some (some i)) := by
  unfold bill L
  rw [Fintype.sum_option,Fintype.sum_option,← add_assoc,first_two]

lemma atom_le (X : P) (hx : Configuration X) (k : J) :
    atomCost X (some (some k)) ≤ 49*(1/10^10) := by
  let a := node (some (some k))
  have hn := node_pos (some (some k))
  have hb (i j : Fin 7) (hij : i < j) :
      weight (some (some k)) * expPot a ⟪X i,X j⟫ ≤ 1/10^10 := by
    have hu := (inner_lt_one_iff_real_of_norm_eq_one (hx.2 i) (hx.2 j)).mpr (hx.1.ne hij.ne)
    change 1/10^10 * Real.exp (-a) * Real.exp (a*⟪X i,X j⟫) ≤ _
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_of_le_one_right (by norm_num)
      (Real.exp_le_one_iff.mpr (by nlinarith [show 0 < a from hn]))
  simp only [atomCost,Energy,dot,Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin 7,∑ _j : Fin 7,(1/10^10:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (Finset.sum_le_sum fun j hj => hb i j (Finset.mem_filter.mp hj).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by norm_num))
    _ = _ := by norm_num

lemma low (hM628 : M628) {X : P} (hx : ClosedMin μ X) : energy X < sevenBudget := by
  obtain ⟨Y,hy,_,he⟩ := hM628.1
  have hc := hx.2 Y hy.2
  rw [value,value,ENNReal.ofReal_le_ofReal_iff (show 0 ≤ bill Y from Finset.sum_nonneg fun i _ => atom_nn Y i)] at hc
  have hb : ∑ i : J,atomCost Y (some (some i)) ≤ 50*(49*(1/10^10)) := by
    simpa [J] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => atom_le _ hy i)
  have hn : 0 ≤ ∑ i : J,atomCost X (some (some i)) := Finset.sum_nonneg (fun _ _ => atom_nn _ _)
  rw [extra,extra] at hc
  change energy Y < _ at he
  unfold sevenBudget
  linarith

lemma good (hM628 : M628) (hM629 : M629) (hM630 : M630) (hM631 : M631)
    {X : P} (hu : UnitPoints X) (he : energy X < sevenBudget) :
    Configuration X ∧ Trivial X ∧ MaxLt X sevenCut := by
  obtain ⟨hc,hm⟩ := hM628.2 X hu he.le
  refine ⟨hc,?_,hm⟩
  by_contra ht
  obtain ⟨Y,hy,hmax,hor,hle⟩ := hM629 X hc ht he.le
  have hl : MaxLe Y sevenCut := fun _ _ h => (hmax _ _ h).le
  have hsoft : Energy (dot softSeven) Y ≤ Energy (dot explicitSeven) Y := by
    refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  have hlow := hsoft.trans (hle.trans he.le)
  rcases hor with h|h
  · exact (hM630 _ hy hl h).not_ge hlow
  · exact (hM631 _ hy hl h).not_ge hlow

lemma full {X : P} (hx : Trivial X) : FullRank X := by
  let K := Submodule.span ℝ (range X)
  have hf : ∀ x ∈ range X,K.reflection x = x := fun _ hx =>
    Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span hx)
  have hg : (K.reflection : E → E) ∈ FullGroup X := by
    refine ⟨⟨K.reflection,rfl⟩,?_⟩
    change K.reflection '' range X = _
    exact (Set.image_congr (show Set.EqOn (K.reflection : E → E) id (range X) from
      fun _ hx => hf _ hx)).trans (Set.image_id _)
  rw [hx,Set.mem_singleton_iff] at hg
  exact top_unique fun x _ => (Submodule.reflection_eq_self_iff x).mp (congrFun hg x)

lemma doubled (X : P) :
    2*energy X = ∑ i,∑ j,if i = j then 0 else explicitSeven ⟪X i,X j⟫ := by
  let f (i j : Fin 7) := if i < j then explicitSeven ⟪X i,X j⟫ else 0
  have he : energy X = ∑ i,∑ j,f i j := by simp only [energy,Energy,dot,Finset.sum_filter,f]
  rw [two_mul,he]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [f,h,h.ne,not_lt.mpr h.le]
  · simp [f,h]
  · simp [f,h,h.ne',not_lt.mpr h.le,real_inner_comm]

lemma energy_copy (X : P) (Q : O) (σ : Equiv.Perm (Fin 7)) :
    energy (fun i => Q (X (σ i))) = energy X := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [doubled,doubled,← Equiv.sum_comp σ
    (fun i => ∑ j,if i = j then 0 else explicitSeven ⟪X i,X j⟫)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ (fun j => if σ i = j then 0 else explicitSeven ⟪X (σ i),X j⟫)]
  simp only [LinearIsometryEquiv.inner_map_map,Equiv.apply_eq_iff_eq]

lemma protect_one (X : P) (hx : energy X < sevenBudget) :
    ∃ ε : ℝ,0 < ε ∧ ∀ Y : P,dist (shape Y) (shape X) < ε → energy Y < sevenBudget := by
  have ho : IsOpen {Y : P | energy Y < sevenBudget} := by
    refine isOpen_lt ?_ continuous_const
    unfold energy Energy dot explicitSeven
    fun_prop
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp ho X hx
  refine ⟨ε,hε,fun Y hy => ?_⟩
  rw [dist_comm] at hy
  obtain ⟨Q,σ,hq⟩ := (shape_dist_le_iff X Y dist_nonneg).mp le_rfl
  let Z : P := fun i => Q (Y (σ i))
  have hz : dist X Z ≤ dist (shape X) (shape Y) := by
    rw [dist_pi_le_iff dist_nonneg]
    exact fun i => by rw [dist_eq_norm]; exact hq i
  rw [← energy_copy Y Q σ]
  exact hs (show Z ∈ Metric.ball X ε by rw [Metric.mem_ball,dist_comm]; exact hz.trans_lt hy)

lemma protect {A : Set (ShapeSpace 7)} (ha : A.Finite)
    (hb : ∀ x ∈ A,∃ X : P,x = shape X ∧ energy X < sevenBudget) :
    ∃ ε : ℝ,0 < ε ∧ ∀ x ∈ A,∀ Y : P,dist (shape Y) x < ε → energy Y < sevenBudget := by
  induction A,ha using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨X,rfl,hX⟩ := hb a (mem_insert _ _)
    obtain ⟨ε,hε,he⟩ := protect_one _ hX
    obtain ⟨δ,hδ,hd⟩ := ih (fun x hx => hb x (mem_insert_of_mem _ hx))
    refine ⟨min ε δ,lt_min hε hδ,fun x hx Y hy => ?_⟩
    rcases mem_insert_iff.mp hx with rfl|h
    · exact he Y (lt_min_iff.mp hy).1
    · exact hd _ h Y (lt_min_iff.mp hy).2

def coord (p : ℝ × ℝ) : Vec 2 := ![p.1,p.2]

lemma coord_surj : Function.Surjective coord := fun x =>
  ⟨(x 0,x 1),by funext i; fin_cases i <;> rfl⟩

lemma coord_dist : Isometry coord := by
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg,Prod.dist_eq]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rw [Prod.dist_eq]
    have hh := (dist_pi_le_iff (dist_nonneg : 0 ≤ dist (coord x) (coord y))).mp le_rfl
    exact max_le (hh 0) (hh 1)

end M635Aux

open M635Aux in
theorem verifiedM635 (hM628 : M628) (hM629 : M629) (hM630 : M630) (hM631 : M631)
    (hM634 : M634) (hM212 : M212) (hM506 : M506) (hM203 : M203) : M635 := by
  have ok (Y : P) (hy : ClosedMin μ Y) : Configuration Y ∧ Trivial Y ∧ MaxLt Y sevenCut :=
    good hM628 hM629 hM630 hM631 hy.1 (low hM628 hy)
  obtain ⟨X,hx⟩ := (hM203 7 (by decide) μ positive).1
  obtain ⟨w,a,hp,hmin,hfin,hkeep⟩ := hM212 7 X μ (by decide) (ok _ hx).1 positive hx
    (nodes _) (fun Y hy => ⟨(ok _ hy).1,full (ok _ hy).2.1⟩)
  let f := mixture w a
  let A := Shapes (fun Y : P => Minimum (dot f) Y)
  have hspec : FiniteSpectrum f (InnerValues X).ncard :=
    ⟨hp.1,w,a,0,hp.2.2,fun t _ => (zero_add _).symm⟩
  have hm (Y : P) (hy : Minimum (dot f) Y) : shape Y ∈ A := ⟨Y,hy.1,hy,rfl⟩
  have ha : A.Finite := by
    refine hfin.subset ?_
    rintro K ⟨Y,_,hy,rfl⟩
    exact ⟨Y,hy,rfl⟩
  have hr (Y : P) (hy : Minimum (dot f) Y) : Nondegenerate f Y ∧ EdgeRank Y 2 := by
    obtain ⟨hclosed,_,hnd⟩ := hkeep Y hy
    obtain ⟨hc,ht,hcut⟩ := ok Y hclosed
    exact ⟨hnd,(hM634 _ hc (fun i j hij => (hcut i j hij).le) ht).2.2⟩
  obtain ⟨ε,hε,hs⟩ := protect ha (by
    rintro K ⟨Y,_,hy,rfl⟩
    exact ⟨Y,rfl,low hM628 (hkeep _ hy).1⟩)
  obtain ⟨Y,p,U,hy,hu,⟨z,hz⟩,_,⟨c,C,hc,hC,hd⟩,_,_,hk⟩ :=
    hM506 7 _ 2 f (Or.inl rfl) hspec ⟨shape X,hm X hmin⟩ ha hr ε hε
  obtain ⟨q,rfl⟩ := coord_surj z
  refine ⟨coord ⁻¹' U,p ∘ coord,c,C,hu.preimage coord_dist.continuous,⟨q,hz⟩,hc,hC,?_,?_⟩
  · intro x hx'
    obtain ⟨hf,hdist,hRank,_⟩ := hk (coord x) hx'
    have hu' : UnitPoints (p (coord x)) := by
      obtain ⟨k,_,w',a',_,_,hh⟩ := hf
      exact hh.1.2
    obtain ⟨hcfg,ht,hcut⟩ := good hM628 hM629 hM630 hM631 hu' (hs _ (hm Y hy) _ hdist)
    exact ⟨hcfg,ht,hcut,hf,hRank⟩
  · intro x hx' y hy'
    simpa only [Function.comp_apply,coord_dist.dist_eq] using hd (coord x) hx' (coord y) hy'

end Sphere.Proofs
