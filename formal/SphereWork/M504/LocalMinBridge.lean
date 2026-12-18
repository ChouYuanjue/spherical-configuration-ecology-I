import SphereWork.M504.Atomic
import SphereWork.M504.Compact
import SphereWork.M504.AmbientChart
import SphereWork.M504.Objective
import SphereAudit

noncomputable section
open Filter Metric Set
open scoped Topology RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M504Work
open Sphere.Tasks
variable {n k m : ℕ}

theorem shape_lipschitz {n : ℕ} : LipschitzWith 1 (shape : Points n → ShapeSpace n) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  apply (shape_dist_le_iff X Y dist_nonneg).mpr
  refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, ?_⟩
  intro i
  have h := (dist_pi_le_iff (dist_nonneg : 0 ≤ dist X Y)).mp (le_refl _) i
  change ‖X i-Y i‖ ≤ dist X Y
  simpa only [dist_eq_norm] using h

private lemma atomEnergy_shape {X Y : Points n} (a w : Fin k → ℝ)
    (h : shape X = shape Y) : atomEnergy a w X = atomEnergy a w Y := by
  unfold atomEnergy
  refine Finset.sum_congr rfl fun i _ => congrArg (fun r => w i*r) ?_
  exact energy_eq_of_shape_eq (dot (expPot (a i)))
    (fun x y => by simp only [dot,real_inner_comm])
    (fun Q x y => by rw [dot,dot,Q.inner_map_map]) h

theorem objective_shape {X Y : Points n} (a w : Fin k → ℝ) (z : Vec m)
    (h : shape X = shape Y) : objective a w z X = objective a w z Y := by
  rw [objective,objective,atomEnergy_shape a w h,atomEnergy_shape (nodes m) z h]

theorem chart_for_close_shapes {X : Points n} (hX : UnitPoints X) (hR : FullRank X)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ Y : Points n, UnitPoints Y → dist (shape Y) (shape X) < ε →
      ∃ v : normalSpace X, ‖v‖ < ρ ∧ shape Y = shape (normalMap X v) := by
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp (near_normal_shape hX hR hρ)
  refine ⟨ε,hε,?_⟩
  intro Y hY hD
  let D := dist (shape X) (shape Y)
  obtain ⟨Q,σ,hQ⟩ := (shape_dist_le_iff X Y (r:=D) dist_nonneg).mp (le_refl _)
  let Z : Points n := fun i => Q (Y (σ i))
  have hZ : UnitPoints Z := fun i => (Q.norm_map _).trans (hY (σ i))
  have hZX : dist Z X ≤ D := by
    rw [dist_comm]
    refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
    rw [dist_eq_norm]
    exact hQ i
  have hlt : D < ε := by simpa only [D,dist_comm] using hD
  obtain ⟨v,hv,he⟩ := hnear (hZX.trans_lt hlt) hZ
  have hs : shape Z = shape Y := (shape_eq_iff _ _).mpr ⟨Q,σ,fun _ => rfl⟩
  exact ⟨v,hv,hs.symm.trans he⟩

theorem normal_configuration {X : Points n} (hX : Configuration X) :
    ∀ᶠ v : normalSpace X in 𝓝 0, Configuration (normalMap X v) := by
  have hinj : ∀ᶠ Y : Points n in 𝓝 X, ∀ i j : Fin n, i ≠ j → Y i ≠ Y j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall (fun _ h => absurd he h)
    · have hopen : IsOpen {Y : Points n | Y i ≠ Y j} :=
        (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl
      have hmem : X ∈ {Y : Points n | Y i ≠ Y j} := fun h => he (hX.1 h)
      filter_upwards [hopen.mem_nhds hmem] with Y hy _
      exact hy
  have hco : Tendsto (normalMap X) (𝓝 (0 : normalSpace X)) (𝓝 X) := by
    have ht := (normal_smooth hX.2).continuous.continuousAt (x:=(0 : normalSpace X))
    change Tendsto (normalMap X) (𝓝 (0 : normalSpace X)) (𝓝 (normalMap X 0)) at ht
    rwa [normal_zero] at ht
  filter_upwards [hco hinj] with v hv
  refine ⟨fun i j h => ?_,unit_normalMap hX.2 v⟩
  by_contra hne
  exact hv i j hne h

private lemma continuous_fixed {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B → ℝ) (hf : Continuous (fun p : A × B => f p.1 p.2)) (a : A) :
    Continuous (f a) :=
  hf.comp (show Continuous (fun b : B => (a,b)) from continuous_const.prodMk continuous_id)

theorem closed_min_exists {X : Points n} (hX : UnitPoints X)
    (a w : Fin k → ℝ) (z : Vec m) :
    ∃ Y : Points n, UnitPoints Y ∧
      ∀ Z : Points n, UnitPoints Z → objective a w z Y ≤ objective a w z Z := by
  have hc := continuous_fixed (objective (n:=n) (m:=m) a w)
    (objective_smooth (m:=m) (n:=n) a w).continuous z
  obtain ⟨Y,hY,hmin⟩ := (compact_unitPoints n).exists_isMinOn ⟨X,hX⟩ hc.continuousOn
  exact ⟨Y,hY,fun Z hZ => hmin hZ⟩

theorem localization {f : ℝ → ℝ} {X : Points n} {a w : Fin k → ℝ} {c : ℝ}
    (h203 : M203) (h204 : M204) (hn : n = 7 ∨ n = 8) (hk : 0 < k)
    (hw : ∀ i, 0 < w i ∧ 0 < a i) (hf : ∀ t < 1, f t = c + finitePot a w t)
    (hMin : UniqueMin f X) (hR : FullRank X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ z : Vec m in 𝓝 0, ∀ Y : Points n, UnitPoints Y →
      (∀ Z : Points n, UnitPoints Z → objective a w z Y ≤ objective a w z Z) →
      ∃ v : normalSpace X, ‖v‖ < ρ ∧ shape Y = shape (normalMap X v) ∧
        normalGrad a w (z,v) = 0 := by
  obtain ⟨ε,hε,hchart⟩ := chart_for_close_shapes hMin.1.1.2 hR hρ
  let T := {Y : Points n | UnitPoints Y}
  let V := shape ⁻¹' ball (shape X) ε
  have hV : IsOpen V := isOpen_ball.preimage shape_lipschitz.continuous
  have hT : IsCompact T := compact_unitPoints n
  have hx : X ∈ T := hMin.1.1.2
  have hbase (Y : Points n) (hY : Y ∈ T) (hy : objective a w (0:Vec m) Y ≤ objective a w (0:Vec m) X) :
      Y ∈ V := by
    rw [objective_zero,objective_zero] at hy
    have he := ((closed_minimum h203 h204 hn hk hw hf hMin).2 Y hY hy).2
    change shape Y ∈ ball (shape X) ε
    rw [he]
    exact mem_ball_self hε
  have hev := compact_min_stays hT hV hx (objective_smooth a w).continuous hbase
  filter_upwards [hev] with z hz
  intro Y hY hAll
  have hnear : Y ∈ V := hz Y hY (hAll X hx)
  obtain ⟨v,hv,he⟩ := hchart Y hY hnear
  refine ⟨v,hv,he,normalGrad_at_global hMin.1.1.2 a w z ?_⟩
  intro Z hZ
  rw [objective_shape a w z he.symm]
  exact hAll Z hZ

/-- A locally unique normal critical branch captures every compact minimum.
Existence turns the branch from a formal stationary curve into actual
global minima for all sufficiently small finite perturbations. -/
theorem branch_global_of_local {X : Points n} {a w : Fin k → ℝ} {p : Vec m → normalSpace X}
    (hX : UnitPoints X)
    (hgraph : ∀ᶠ u : Vec m × normalSpace X in 𝓝 (0,0), normalGrad a w u = 0 ↔ p u.1 = u.2)
    (hloc : ∀ ρ > 0, ∀ᶠ z : Vec m in 𝓝 0, ∀ Y : Points n, UnitPoints Y →
      (∀ Z : Points n, UnitPoints Z → objective a w z Y ≤ objective a w z Z) →
      ∃ v : normalSpace X, ‖v‖ < ρ ∧ shape Y = shape (normalMap X v) ∧
        normalGrad a w (z,v) = 0) :
    ∀ᶠ z : Vec m in 𝓝 0,
      (∀ Y : Points n, UnitPoints Y → objective a w z (normalMap X (p z)) ≤ objective a w z Y) ∧
      (∀ Y : Points n, UnitPoints Y →
        (∀ Z : Points n, UnitPoints Z → objective a w z Y ≤ objective a w z Z) →
        shape Y = shape (normalMap X (p z))) := by
  obtain ⟨ε,hε,hg⟩ := Metric.eventually_nhds_iff.mp hgraph
  filter_upwards [ball_mem_nhds (0 : Vec m) hε,hloc ε hε] with z hz hloc
  have hshape (Y : Points n) (hY : UnitPoints Y)
      (hmin : ∀ Z : Points n, UnitPoints Z → objective a w z Y ≤ objective a w z Z) :
      shape Y = shape (normalMap X (p z)) := by
    obtain ⟨v,hv,he,hG⟩ := hloc Y hY hmin
    have hdist : dist (z,v) ((0 : Vec m),(0 : normalSpace X)) < ε := by
      rw [Prod.dist_eq,dist_zero_right,dist_zero_right,max_lt_iff]
      exact ⟨by simpa only [mem_ball,dist_zero_right] using hz,hv⟩
    have hp := (hg hdist).mp hG
    exact he.trans (congrArg (shape ∘ normalMap X) hp.symm)
  obtain ⟨Y,hY,hmin⟩ := closed_min_exists hX a w z
  refine ⟨?_,hshape⟩
  intro Z hZ
  rw [objective_shape a w z (hshape Y hY hmin).symm]
  exact hmin Z hZ

end Sphere.Proofs.M504Work
