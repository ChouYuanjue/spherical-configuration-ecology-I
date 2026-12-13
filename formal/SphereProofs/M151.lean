import SphereTasks.Part1TamBase

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace

theorem verifiedM151 (hM150 : M150) : M151 := by
  intro n hn q X hX hq
  -- 只取递增标号，这样峰值的见证可直接用于 MaxEq 和 MaxLt。
  let I : Finset (Fin n × Fin n) := Finset.univ.filter fun e => e.1 < e.2
  have hI : I.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Nat.zero_lt_one
  let edge (e : Fin n × Fin n) (W : Points n) : ℝ := ⟪W e.1, W e.2⟫
  let peak (W : Points n) : ℝ := I.sup' hI (fun e => edge e W)
  have hcont : Continuous peak :=
    Continuous.finset_sup'_apply (f := edge) hI fun e _ =>
      (continuous_apply e.1).inner (continuous_apply e.2)
  have hpeak (W : Points n) : MaxEq W (peak W) := by
    constructor
    · intro i j hij
      have hmem : (i, j) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      exact Finset.le_sup' (fun e => edge e W) hmem
    · obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup' hI (fun e => edge e W)
      exact ⟨e.1, e.2, (Finset.mem_filter.mp he).2, heq⟩

  -- 在允许重合的单位球面乘积上取最小值。
  have hcompact : IsCompact {W : Points n | UnitPoints W} := by
    have hs : IsCompact {x : E | ‖x‖ = 1} := by
      simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1
    exact isCompact_pi_infinite (s := fun _ : Fin n => {x : E | ‖x‖ = 1}) (fun _ => hs)
  obtain ⟨Y, hY, hmin⟩ := hcompact.exists_isMinOn ⟨X, hX.2⟩ hcont.continuousOn
  change UnitPoints Y at hY
  have hYX : peak Y ≤ peak X := hmin hX.2

  -- q 可能大于等于 1。用 X 上实际达到峰值的边排除 Y 中的重合。
  obtain ⟨i, j, hij, heq⟩ := (hpeak X).2
  have hlt : peak Y < 1 := by
    apply lt_of_le_of_lt hYX
    have hpos := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hX.1.ne hij.ne)))
    rw [norm_sub_sq_real, hX.2 i, hX.2 j] at hpos
    rw [heq]
    linarith
  have hsep (a b : Fin n) (hab : a < b) : Y a ≠ Y b := by
    intro he
    have hle := (hpeak Y).1 a b hab
    rw [he, real_inner_self_eq_norm_sq, hY b, one_pow] at hle
    exact hlt.not_ge hle
  have hcfg : Configuration Y := by
    refine ⟨?_, hY⟩
    intro a b he
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (hsep a b hab he).elim
    · exact hab
    · exact (hsep b a hab he.symm).elim
  have hpos := (hM150 hn Y (peak Y) hcfg (hpeak Y).1).1
  refine ⟨peak Y, hpos, hYX.trans (heq.le.trans (hq i j hij)), ⟨Y, hcfg, hpeak Y⟩, ?_⟩
  intro Z hZ hstrict
  obtain ⟨a, b, hab, habEq⟩ := (hpeak Z).2
  have hYZ : peak Y ≤ peak Z := hmin hZ.2
  exact (hstrict a b hab).not_ge (hYZ.trans habEq.le)

end Sphere.Proofs
