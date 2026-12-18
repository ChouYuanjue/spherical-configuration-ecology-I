import SphereWork.M584.Line

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/-- Uniform neighbourhood obtained by testing the product filter at every
point of a compact second factor. -/
lemma tube {P V : Type} [TopologicalSpace P] [TopologicalSpace V] {p : P} {K : Set V}
    (hk : IsCompact K) {R : P → V → Prop}
    (h : ∀ v ∈ K, ∀ᶠ z : P × V in 𝓝 (p,v), R z.1 z.2) :
    ∀ᶠ x in 𝓝 p, ∀ v ∈ K, R x v := by
  let W := {z : P × V | R z.1 z.2}
  have sub : ({p} : Set P) ×ˢ K ⊆ interior W := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    change x = p at hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr (h v hv)
  obtain ⟨U,V,hU,_,hu,hv,e⟩ := generalized_tube_lemma isCompact_singleton hk
    isOpen_interior sub
  filter_upwards [hU.mem_nhds (hu (mem_singleton _))] with x hx
  exact fun v hmem => interior_subset (e (show (x,v) ∈ U ×ˢ V from ⟨hx,hv hmem⟩))

variable {n : ℕ} {X v : Points n} {f : ℝ → ℝ}

lemma normal_closed :
    IsClosed {p : Points n × Points n | normalSlice p.1 p.2} := by
  have eq : {p : Points n × Points n | normalSlice p.1 p.2} =
      (⋂ i, {p | ⟪p.1 i,p.2 i⟫ = 0}) ∩
      ⋂ A : skew, {p | ∑ i, ⟪p.2 i,A.val (p.1 i)⟫ = 0} := by
    ext p
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq]
    constructor
    · exact fun h => ⟨h.1,fun A =>
        h.2 _ ⟨A.val.toLinearMap,A.property,fun _ => rfl⟩⟩
    · rintro ⟨t,h⟩
      refine ⟨t,?_⟩
      rintro w ⟨A,sk,e⟩
      simp only [e]
      exact h ⟨A.toContinuousLinearMap,sk⟩
  rw [eq]
  exact (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)

lemma second_cont (hf : ContDiff ℝ 3 f) :
    Continuous (fun p : Points n × Points n => secondVar f p.1 p.2) := by
  have hd : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have hdd : ContDiff ℝ 1 (deriv (deriv f)) := hd.deriv'
  have c := hd.continuous
  have c' := hdd.continuous
  simp only [secondVar,edgeD,iteratedDeriv_succ,iteratedDeriv_zero]
  fun_prop

lemma pos_by_scaling (f : ℝ → ℝ) (X : Points n)
    (h : ∀ v ∈ sphere (0 : Points n) 1, normalSlice X v → 0 < secondVar f X v)
    (w : Points n) (nw : normalSlice X w) (ne : w ≠ 0) :
    0 < secondVar f X w := by
  have pos := norm_pos_iff.mpr ne
  have c : ‖w‖⁻¹ • w ∈ sphere (0 : Points n) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  have hp := h _ c ((sectionSpace X).smul_mem _ nw)
  rw [second_smul] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

private lemma penalty_aux {V : Type} [TopologicalSpace V] {K : Set V}
    (hk : IsCompact K) (S Q : V → ℝ) (cs : Continuous S) (cq : Continuous Q)
    (nn : ∀ v, 0 ≤ S v) (pos : ∀ v ∈ K, S v = 0 → 0 < Q v) :
    ∃ D : ℝ, 0 < D ∧ ∀ v ∈ K, 0 < Q v + D*S v := by
  let R (h : ℝ) (v : V) := 0 < h → 0 < h * Q v + S v
  have he : ∀ᶠ h in 𝓝 (0:ℝ), ∀ v ∈ K, R h v := by
    apply tube hk
    intro v hv
    rcases (nn v).eq_or_lt with z|s
    · have hq : Continuous (fun z : ℝ × V => Q z.2) := cq.comp continuous_snd
      have h : ∀ᶠ p : ℝ × V in 𝓝 (0,v), 0 < Q p.2 :=
        (hq.tendsto (0,v)).eventually (lt_mem_nhds (pos v hv z.symm))
      filter_upwards [h] with p hp using fun a => add_pos_of_pos_of_nonneg (mul_pos a hp) (nn _)
    · have hc : Continuous (fun z : ℝ × V => z.1 * Q z.2 + S z.2) :=
        (continuous_fst.mul (cq.comp continuous_snd)).add (cs.comp continuous_snd)
      have h0 : 0 < (0:ℝ) * Q v + S v := by simpa using s
      have h : ∀ᶠ p : ℝ × V in 𝓝 (0,v), 0 < p.1 * Q p.2 + S p.2 :=
        (hc.tendsto (0,v)).eventually (lt_mem_nhds h0)
      filter_upwards [h] with p hp using fun _ => hp
  have hr : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,e⟩ := (hr.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨h⁻¹,inv_pos.mpr hh,fun v hv => ?_⟩
  apply pos_of_mul_pos_right _ hh.le
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]
  exact e v hv hh

/-- A fixed finite linear penalty makes the Hessian strictly positive
on the entire normal slice. Only velocities with zero sum need an input bound. -/
lemma fixed_penalty (hf : ContDiff ℝ 3 f) (cx : UnitPoints X) (sx : Centered X)
    (pos : ∀ v, Tangent X v → Centered v → ¬ Rotational X v → 0 < secondVar f X v) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : Points n, normalSlice X v → v ≠ 0 →
      0 < secondVar (addLine f D) X v := by
  let K := sphere (0 : Points n) 1 ∩ {v | normalSlice X v}
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right
    (normal_closed.preimage (show Continuous (fun v : Points n => (X,v))
      from continuous_const.prodMk continuous_id))
  let S (v : Points n) := ‖∑ i, v i‖^2
  have cs : Continuous S := by unfold S; fun_prop
  have cp : Continuous (fun v : Points n => (X,v)) := continuous_const.prodMk continuous_id
  have cq := (second_cont (n := n) hf).comp cp
  simp only [Function.comp_def] at cq
  have p (v) (hv : v ∈ K) (sv : S v = 0) : 0 < secondVar f X v := by
    have ne : v ≠ 0 := by
      intro h
      have z := hv.1
      simp [h] at z
    have nv : normalSlice X v := hv.2
    have zero : Centered v := norm_eq_zero.mp (sq_eq_zero_iff.mp sv)
    exact pos _ nv.1 zero (fun hr => ne (eq_zero_of_normal_rotational nv hr))
  obtain ⟨D,d,e⟩ := penalty_aux hk S (secondVar f X) cs cq (fun _ => sq_nonneg _) p
  refine ⟨D,d,pos_by_scaling _ _ ?_⟩
  intro v hv nv
  rw [second_line hf cx sx]
  exact e v ⟨hv,nv⟩

end Sphere.Proofs.M584Work
