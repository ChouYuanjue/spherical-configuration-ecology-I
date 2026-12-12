import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Prod
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import SphereAssembly
import SphereFinite
import SphereSpace


run_cmd Lean.logInfo "DECL AnalyticAt.comp"
#check AnalyticAt.comp
run_cmd Lean.logInfo "DECL AnalyticAt.contDiffAt"
#check AnalyticAt.contDiffAt
run_cmd Lean.logInfo "DECL AnalyticAt.continuousAt"
#check AnalyticAt.continuousAt
run_cmd Lean.logInfo "DECL And.intro"
#check And.intro
run_cmd Lean.logInfo "DECL And.left"
#check And.left
run_cmd Lean.logInfo "DECL And.right"
#check And.right
run_cmd Lean.logInfo "DECL Complex.mul_im"
#check Complex.mul_im
run_cmd Lean.logInfo "DECL Complex.mul_re"
#check Complex.mul_re
run_cmd Lean.logInfo "DECL Complex.sq_norm"
#check Complex.sq_norm
run_cmd Lean.logInfo "DECL ContDiff.contDiffOn"
#check ContDiff.contDiffOn
run_cmd Lean.logInfo "DECL ContDiffOn.comp"
#check ContDiffOn.comp
run_cmd Lean.logInfo "DECL Equiv.Perm.mul_apply"
#check Equiv.Perm.mul_apply
run_cmd Lean.logInfo "DECL Equiv.apply_symm_apply"
#check Equiv.apply_symm_apply
run_cmd Lean.logInfo "DECL Equiv.sum_comp"
#check Equiv.sum_comp
run_cmd Lean.logInfo "DECL Equiv.symm_apply_apply"
#check Equiv.symm_apply_apply
run_cmd Lean.logInfo "DECL Equiv.trans"
#check Equiv.trans
run_cmd Lean.logInfo "DECL Exists.elim"
#check Exists.elim
run_cmd Lean.logInfo "DECL Exists.intro"
#check Exists.intro
run_cmd Lean.logInfo "DECL False.elim"
#check False.elim
run_cmd Lean.logInfo "DECL Filter.Eventually.and"
#check Filter.Eventually.and
run_cmd Lean.logInfo "DECL Filter.Eventually.exists"
#check Filter.Eventually.exists
run_cmd Lean.logInfo "DECL Filter.Tendsto.comp"
#check Filter.Tendsto.comp
run_cmd Lean.logInfo "DECL Filter.Tendsto.div"
#check Filter.Tendsto.div
run_cmd Lean.logInfo "DECL Filter.Tendsto.eventually"
#check Filter.Tendsto.eventually
run_cmd Lean.logInfo "DECL Filter.Tendsto.norm"
#check Filter.Tendsto.norm
run_cmd Lean.logInfo "DECL Filter.Tendsto.prodMk"
#check Filter.Tendsto.prodMk
run_cmd Lean.logInfo "DECL Filter.eventually_all"
#check Filter.eventually_all
run_cmd Lean.logInfo "DECL Fin.sum_univ_succ"
#check Fin.sum_univ_succ
run_cmd Lean.logInfo "DECL Finite.injective_iff_surjective"
#check Finite.injective_iff_surjective
run_cmd Lean.logInfo "DECL Finset.abs_sum_le_sum_abs"
#check Finset.abs_sum_le_sum_abs
run_cmd Lean.logInfo "DECL Finset.card_compl"
#check Finset.card_compl
run_cmd Lean.logInfo "DECL Finset.card_filter"
#check Finset.card_filter
run_cmd Lean.logInfo "DECL Finset.card_filter_le"
#check Finset.card_filter_le
run_cmd Lean.logInfo "DECL Finset.card_insert_of_notMem"
#check Finset.card_insert_of_notMem
run_cmd Lean.logInfo "DECL Finset.card_le_card"
#check Finset.card_le_card
run_cmd Lean.logInfo "DECL Finset.card_le_univ"
#check Finset.card_le_univ
run_cmd Lean.logInfo "DECL Finset.card_lt_card"
#check Finset.card_lt_card
run_cmd Lean.logInfo "DECL Finset.card_union_of_disjoint"
#check Finset.card_union_of_disjoint
run_cmd Lean.logInfo "DECL Finset.centerMass_mem_convexHull"
#check Finset.centerMass_mem_convexHull
run_cmd Lean.logInfo "DECL Finset.eventually_all"
#check Finset.eventually_all
run_cmd Lean.logInfo "DECL Finset.exists_max_image"
#check Finset.exists_max_image
run_cmd Lean.logInfo "DECL Finset.exists_mem_eq_sup'"
#check Finset.exists_mem_eq_sup'
run_cmd Lean.logInfo "DECL Finset.exists_min_image"
#check Finset.exists_min_image
run_cmd Lean.logInfo "DECL Finset.finite_toSet"
#check Finset.finite_toSet
run_cmd Lean.logInfo "DECL Finset.mem_filter"
#check Finset.mem_filter
run_cmd Lean.logInfo "DECL Finset.mem_powersetCard"
#check Finset.mem_powersetCard
run_cmd Lean.logInfo "DECL Finset.mul_sum"
#check Finset.mul_sum
run_cmd Lean.logInfo "DECL Finset.prod_congr"
#check Finset.prod_congr
run_cmd Lean.logInfo "DECL Finset.prod_mul_distrib"
#check Finset.prod_mul_distrib
run_cmd Lean.logInfo "DECL Finset.prod_ne_zero_iff"
#check Finset.prod_ne_zero_iff
run_cmd Lean.logInfo "DECL Finset.prod_nonneg"
#check Finset.prod_nonneg
run_cmd Lean.logInfo "DECL Finset.prod_pos"
#check Finset.prod_pos
run_cmd Lean.logInfo "DECL Finset.single_le_sum"
#check Finset.single_le_sum
run_cmd Lean.logInfo "DECL Finset.sum_add_distrib"
#check Finset.sum_add_distrib
run_cmd Lean.logInfo "DECL Finset.sum_bij"
#check Finset.sum_bij
run_cmd Lean.logInfo "DECL Finset.sum_comm"
#check Finset.sum_comm
run_cmd Lean.logInfo "DECL Finset.sum_congr"
#check Finset.sum_congr
run_cmd Lean.logInfo "DECL Finset.sum_eq_card_nsmul"
#check Finset.sum_eq_card_nsmul
run_cmd Lean.logInfo "DECL Finset.sum_eq_single"
#check Finset.sum_eq_single
run_cmd Lean.logInfo "DECL Finset.sum_eq_zero"
#check Finset.sum_eq_zero
run_cmd Lean.logInfo "DECL Finset.sum_eq_zero_iff_of_nonneg"
#check Finset.sum_eq_zero_iff_of_nonneg
run_cmd Lean.logInfo "DECL Finset.sum_fiberwise"
#check Finset.sum_fiberwise
run_cmd Lean.logInfo "DECL Finset.sum_filter"
#check Finset.sum_filter
run_cmd Lean.logInfo "DECL Finset.sum_le_sum"
#check Finset.sum_le_sum
run_cmd Lean.logInfo "DECL Finset.sum_le_sum_of_subset_of_nonneg"
#check Finset.sum_le_sum_of_subset_of_nonneg
run_cmd Lean.logInfo "DECL Finset.sum_lt_sum"
#check Finset.sum_lt_sum
run_cmd Lean.logInfo "DECL Finset.sum_lt_sum_of_nonempty"
#check Finset.sum_lt_sum_of_nonempty
run_cmd Lean.logInfo "DECL Finset.sum_mul"
#check Finset.sum_mul
run_cmd Lean.logInfo "DECL Finset.sum_neg"
#check Finset.sum_neg
run_cmd Lean.logInfo "DECL Finset.sum_nonneg"
#check Finset.sum_nonneg
run_cmd Lean.logInfo "DECL Finset.sum_nonpos"
#check Finset.sum_nonpos
run_cmd Lean.logInfo "DECL Finset.sum_pos"
#check Finset.sum_pos
run_cmd Lean.logInfo "DECL Finset.sum_pos'"
#check Finset.sum_pos'
run_cmd Lean.logInfo "DECL Finset.sum_singleton"
#check Finset.sum_singleton
run_cmd Lean.logInfo "DECL Finset.sum_sub_distrib"
#check Finset.sum_sub_distrib
run_cmd Lean.logInfo "DECL Finset.sum_subset"
#check Finset.sum_subset
run_cmd Lean.logInfo "DECL Function.Injective.ne"
#check Function.Injective.ne
run_cmd Lean.logInfo "DECL Function.Involutive.bijective"
#check Function.Involutive.bijective
run_cmd Lean.logInfo "DECL Function.Involutive.toPerm"
#check Function.Involutive.toPerm
run_cmd Lean.logInfo "DECL Function.comp_apply"
#check Function.comp_apply
run_cmd Lean.logInfo "DECL HasDerivAt.add"
#check HasDerivAt.add
run_cmd Lean.logInfo "DECL HasDerivAt.comp"
#check HasDerivAt.comp
run_cmd Lean.logInfo "DECL HasDerivAt.const_mul"
#check HasDerivAt.const_mul
run_cmd Lean.logInfo "DECL HasDerivAt.div"
#check HasDerivAt.div
run_cmd Lean.logInfo "DECL HasDerivAt.exp"
#check HasDerivAt.exp
run_cmd Lean.logInfo "DECL HasDerivAt.fun_sum"
#check HasDerivAt.fun_sum
run_cmd Lean.logInfo "DECL HasDerivAt.mul"
#check HasDerivAt.mul
run_cmd Lean.logInfo "DECL HasDerivAt.pow"
#check HasDerivAt.pow
run_cmd Lean.logInfo "DECL HasDerivAt.sub"
#check HasDerivAt.sub
run_cmd Lean.logInfo "DECL HasDerivAt.unique"
#check HasDerivAt.unique
run_cmd Lean.logInfo "DECL HasFDerivAt.comp"
#check HasFDerivAt.comp
run_cmd Lean.logInfo "DECL HasSum.add"
#check HasSum.add
run_cmd Lean.logInfo "DECL HasSum.mul_left"
#check HasSum.mul_left
run_cmd Lean.logInfo "DECL HasSum.sub"
#check HasSum.sub
run_cmd Lean.logInfo "DECL Int.emod_add_mul_ediv"
#check Int.emod_add_mul_ediv
run_cmd Lean.logInfo "DECL Int.emod_nonneg"
#check Int.emod_nonneg
run_cmd Lean.logInfo "DECL Int.floor_le"
#check Int.floor_le
run_cmd Lean.logInfo "DECL Int.le_ceil"
#check Int.le_ceil
run_cmd Lean.logInfo "DECL IsClosed.inter"
#check IsClosed.inter
run_cmd Lean.logInfo "DECL IsClosed.mem_of_tendsto"
#check IsClosed.mem_of_tendsto
run_cmd Lean.logInfo "DECL IsCompact.elim_finite_subcover"
#check IsCompact.elim_finite_subcover
run_cmd Lean.logInfo "DECL IsCompact.exists_isMaxOn"
#check IsCompact.exists_isMaxOn
run_cmd Lean.logInfo "DECL IsCompact.exists_isMinOn"
#check IsCompact.exists_isMinOn
run_cmd Lean.logInfo "DECL IsCompact.image"
#check IsCompact.image
run_cmd Lean.logInfo "DECL IsCompact.inter_right"
#check IsCompact.inter_right
run_cmd Lean.logInfo "DECL IsCompact.isClosed"
#check IsCompact.isClosed
run_cmd Lean.logInfo "DECL IsCompact.tendsto_subseq"
#check IsCompact.tendsto_subseq
run_cmd Lean.logInfo "DECL IsLocalMin.hasDerivAt_eq_zero"
#check IsLocalMin.hasDerivAt_eq_zero
run_cmd Lean.logInfo "DECL IsOpen.inter"
#check IsOpen.inter
run_cmd Lean.logInfo "DECL LinearIndependent.comp"
#check LinearIndependent.comp
run_cmd Lean.logInfo "DECL LinearIndependent.fintype_card_le_finrank"
#check LinearIndependent.fintype_card_le_finrank
run_cmd Lean.logInfo "DECL LinearIndependent.map'"
#check LinearIndependent.map'
run_cmd Lean.logInfo "DECL LinearIndependent.of_comp"
#check LinearIndependent.of_comp
run_cmd Lean.logInfo "DECL LinearIsometryEquiv.inner_map_map"
#check LinearIsometryEquiv.inner_map_map
run_cmd Lean.logInfo "DECL LinearIsometryEquiv.norm_map"
#check LinearIsometryEquiv.norm_map
run_cmd Lean.logInfo "DECL LinearIsometryEquiv.refl"
#check LinearIsometryEquiv.refl
run_cmd Lean.logInfo "DECL LinearMap.IsSymmetric"
#check LinearMap.IsSymmetric
run_cmd Lean.logInfo "DECL LinearMap.det_comp"
#check LinearMap.det_comp
run_cmd Lean.logInfo "DECL LinearMap.finrank_le_finrank_of_injective"
#check LinearMap.finrank_le_finrank_of_injective
run_cmd Lean.logInfo "DECL LinearMap.finrank_range_add_finrank_ker"
#check LinearMap.finrank_range_add_finrank_ker
run_cmd Lean.logInfo "DECL LinearMap.ker"
#check LinearMap.ker
run_cmd Lean.logInfo "DECL LinearMap.ker_eq_bot"
#check LinearMap.ker_eq_bot
run_cmd Lean.logInfo "DECL LinearMap.mem_range"
#check LinearMap.mem_range
run_cmd Lean.logInfo "DECL LipschitzWith.dimH_image_le"
#check LipschitzWith.dimH_image_le
run_cmd Lean.logInfo "DECL Matrix.adjugate_mul"
#check Matrix.adjugate_mul
run_cmd Lean.logInfo "DECL Matrix.det_apply"
#check Matrix.det_apply
run_cmd Lean.logInfo "DECL Matrix.det_mul"
#check Matrix.det_mul
run_cmd Lean.logInfo "DECL Matrix.det_transpose"
#check Matrix.det_transpose
run_cmd Lean.logInfo "DECL Matrix.det_vandermonde"
#check Matrix.det_vandermonde
run_cmd Lean.logInfo "DECL Matrix.mulVec"
#check Matrix.mulVec
run_cmd Lean.logInfo "DECL Matrix.mul_adjugate"
#check Matrix.mul_adjugate
run_cmd Lean.logInfo "DECL Matrix.mul_apply"
#check Matrix.mul_apply
run_cmd Lean.logInfo "DECL Matrix.trace_mul_comm"
#check Matrix.trace_mul_comm
run_cmd Lean.logInfo "DECL MeasureTheory.integral_add"
#check MeasureTheory.integral_add
run_cmd Lean.logInfo "DECL MeasureTheory.integral_add_measure"
#check MeasureTheory.integral_add_measure
run_cmd Lean.logInfo "DECL MeasureTheory.integral_const_mul"
#check MeasureTheory.integral_const_mul
run_cmd Lean.logInfo "DECL MeasureTheory.integral_dirac"
#check MeasureTheory.integral_dirac
run_cmd Lean.logInfo "DECL MeasureTheory.integral_finsetSum"
#check MeasureTheory.integral_finsetSum
run_cmd Lean.logInfo "DECL MeasureTheory.integral_finset_sum_measure"
#check MeasureTheory.integral_finset_sum_measure
run_cmd Lean.logInfo "DECL MeasureTheory.integral_map"
#check MeasureTheory.integral_map
run_cmd Lean.logInfo "DECL MeasureTheory.integral_mono_ae"
#check MeasureTheory.integral_mono_ae
run_cmd Lean.logInfo "DECL MeasureTheory.integral_nonneg"
#check MeasureTheory.integral_nonneg
run_cmd Lean.logInfo "DECL MeasureTheory.integral_nonneg_of_ae"
#check MeasureTheory.integral_nonneg_of_ae
run_cmd Lean.logInfo "DECL MeasureTheory.integral_pos_iff_support_of_nonneg_ae"
#check MeasureTheory.integral_pos_iff_support_of_nonneg_ae
run_cmd Lean.logInfo "DECL MeasureTheory.integral_sub"
#check MeasureTheory.integral_sub
run_cmd Lean.logInfo "DECL MeasureTheory.lintegral_finset_sum"
#check MeasureTheory.lintegral_finset_sum
run_cmd Lean.logInfo "DECL MeasureTheory.lintegral_iSup"
#check MeasureTheory.lintegral_iSup
run_cmd Lean.logInfo "DECL MeasureTheory.measure_iUnion_null"
#check MeasureTheory.measure_iUnion_null
run_cmd Lean.logInfo "DECL MeasureTheory.norm_integral_le_integral_norm"
#check MeasureTheory.norm_integral_le_integral_norm
run_cmd Lean.logInfo "DECL MeasureTheory.ofReal_integral_eq_lintegral_ofReal"
#check MeasureTheory.ofReal_integral_eq_lintegral_ofReal
run_cmd Lean.logInfo "DECL Metric.mem_nhds_iff"
#check Metric.mem_nhds_iff
run_cmd Lean.logInfo "DECL Module.finrank_prod"
#check Module.finrank_prod
run_cmd Lean.logInfo "DECL Nat.ceil_le"
#check Nat.ceil_le
run_cmd Lean.logInfo "DECL Nat.choose_le_pow"
#check Nat.choose_le_pow
run_cmd Lean.logInfo "DECL Nat.choose_succ_succ"
#check Nat.choose_succ_succ
run_cmd Lean.logInfo "DECL Nat.choose_two_right"
#check Nat.choose_two_right
run_cmd Lean.logInfo "DECL Nat.exists_prime_and_dvd"
#check Nat.exists_prime_and_dvd
run_cmd Lean.logInfo "DECL Nat.factorial_pos"
#check Nat.factorial_pos
run_cmd Lean.logInfo "DECL Nat.factorial_succ"
#check Nat.factorial_succ
run_cmd Lean.logInfo "DECL Nat.find_min"
#check Nat.find_min
run_cmd Lean.logInfo "DECL Nat.find_spec"
#check Nat.find_spec
run_cmd Lean.logInfo "DECL Nat.strong_induction_on"
#check Nat.strong_induction_on
run_cmd Lean.logInfo "DECL Nat.sub_eq_zero_of_le"
#check Nat.sub_eq_zero_of_le
run_cmd Lean.logInfo "DECL Nat.twoStepInduction"
#check Nat.twoStepInduction
run_cmd Lean.logInfo "DECL Or.elim"
#check Or.elim
run_cmd Lean.logInfo "DECL Or.inl"
#check Or.inl
run_cmd Lean.logInfo "DECL Polynomial.card_roots'"
#check Polynomial.card_roots'
run_cmd Lean.logInfo "DECL Polynomial.coeff_mul"
#check Polynomial.coeff_mul
run_cmd Lean.logInfo "DECL Polynomial.derivative_mul"
#check Polynomial.derivative_mul
run_cmd Lean.logInfo "DECL Polynomial.ext"
#check Polynomial.ext
run_cmd Lean.logInfo "DECL Real.abs_cos_le_one"
#check Real.abs_cos_le_one
run_cmd Lean.logInfo "DECL Real.add_one_le_exp"
#check Real.add_one_le_exp
run_cmd Lean.logInfo "DECL Real.continuousAt_rpow_const"
#check Real.continuousAt_rpow_const
run_cmd Lean.logInfo "DECL Real.cos_add"
#check Real.cos_add
run_cmd Lean.logInfo "DECL Real.cos_arccos"
#check Real.cos_arccos
run_cmd Lean.logInfo "DECL Real.cos_le_one"
#check Real.cos_le_one
run_cmd Lean.logInfo "DECL Real.cos_neg"
#check Real.cos_neg
run_cmd Lean.logInfo "DECL Real.cos_pi"
#check Real.cos_pi
run_cmd Lean.logInfo "DECL Real.cos_pi_div_four"
#check Real.cos_pi_div_four
run_cmd Lean.logInfo "DECL Real.cos_pi_div_three"
#check Real.cos_pi_div_three
run_cmd Lean.logInfo "DECL Real.cos_pi_div_two"
#check Real.cos_pi_div_two
run_cmd Lean.logInfo "DECL Real.cos_pos_of_mem_Ioo"
#check Real.cos_pos_of_mem_Ioo
run_cmd Lean.logInfo "DECL Real.cos_sq_add_sin_sq"
#check Real.cos_sq_add_sin_sq
run_cmd Lean.logInfo "DECL Real.cos_sub"
#check Real.cos_sub
run_cmd Lean.logInfo "DECL Real.cos_three_mul"
#check Real.cos_three_mul
run_cmd Lean.logInfo "DECL Real.cos_two_mul"
#check Real.cos_two_mul
run_cmd Lean.logInfo "DECL Real.cos_zero"
#check Real.cos_zero
run_cmd Lean.logInfo "DECL Real.exp_add"
#check Real.exp_add
run_cmd Lean.logInfo "DECL Real.exp_le_exp"
#check Real.exp_le_exp
run_cmd Lean.logInfo "DECL Real.exp_le_one_iff"
#check Real.exp_le_one_iff
run_cmd Lean.logInfo "DECL Real.exp_log"
#check Real.exp_log
run_cmd Lean.logInfo "DECL Real.exp_lt_exp"
#check Real.exp_lt_exp
run_cmd Lean.logInfo "DECL Real.exp_neg"
#check Real.exp_neg
run_cmd Lean.logInfo "DECL Real.exp_pos"
#check Real.exp_pos
run_cmd Lean.logInfo "DECL Real.exp_sub"
#check Real.exp_sub
run_cmd Lean.logInfo "DECL Real.hasDerivAt_log"
#check Real.hasDerivAt_log
run_cmd Lean.logInfo "DECL Real.hasDerivAt_sin"
#check Real.hasDerivAt_sin
run_cmd Lean.logInfo "DECL Real.log_mul"
#check Real.log_mul
run_cmd Lean.logInfo "DECL Real.log_pos"
#check Real.log_pos
run_cmd Lean.logInfo "DECL Real.log_pow"
#check Real.log_pow
run_cmd Lean.logInfo "DECL Real.mul_rpow"
#check Real.mul_rpow
run_cmd Lean.logInfo "DECL Real.pi_pos"
#check Real.pi_pos
run_cmd Lean.logInfo "DECL Real.rpow_add"
#check Real.rpow_add
run_cmd Lean.logInfo "DECL Real.rpow_mul"
#check Real.rpow_mul
run_cmd Lean.logInfo "DECL Real.rpow_natCast"
#check Real.rpow_natCast
run_cmd Lean.logInfo "DECL Real.rpow_nonneg"
#check Real.rpow_nonneg
run_cmd Lean.logInfo "DECL Real.rpow_pos_of_pos"
#check Real.rpow_pos_of_pos
run_cmd Lean.logInfo "DECL Real.sin_add"
#check Real.sin_add
run_cmd Lean.logInfo "DECL Real.sin_arcsin"
#check Real.sin_arcsin
run_cmd Lean.logInfo "DECL Real.sin_neg"
#check Real.sin_neg
run_cmd Lean.logInfo "DECL Real.sin_nonneg_of_nonneg_of_le_pi"
#check Real.sin_nonneg_of_nonneg_of_le_pi
run_cmd Lean.logInfo "DECL Real.sin_pi"
#check Real.sin_pi
run_cmd Lean.logInfo "DECL Real.sin_pi_div_three"
#check Real.sin_pi_div_three
run_cmd Lean.logInfo "DECL Real.sin_pi_div_two"
#check Real.sin_pi_div_two
run_cmd Lean.logInfo "DECL Real.sin_sq_add_cos_sq"
#check Real.sin_sq_add_cos_sq
run_cmd Lean.logInfo "DECL Real.sin_sub"
#check Real.sin_sub
run_cmd Lean.logInfo "DECL Real.sin_two_mul"
#check Real.sin_two_mul
run_cmd Lean.logInfo "DECL Real.sin_zero"
#check Real.sin_zero
run_cmd Lean.logInfo "DECL Real.sq_sqrt"
#check Real.sq_sqrt
run_cmd Lean.logInfo "DECL Real.sqrt_le_sqrt"
#check Real.sqrt_le_sqrt
run_cmd Lean.logInfo "DECL Real.sqrt_mul"
#check Real.sqrt_mul
run_cmd Lean.logInfo "DECL Real.sqrt_nonneg"
#check Real.sqrt_nonneg
run_cmd Lean.logInfo "DECL Real.sqrt_pos_of_pos"
#check Real.sqrt_pos_of_pos
run_cmd Lean.logInfo "DECL Real.sqrt_sq"
#check Real.sqrt_sq
run_cmd Lean.logInfo "DECL Real.sqrt_sq_eq_abs"
#check Real.sqrt_sq_eq_abs
run_cmd Lean.logInfo "DECL Real.tan_eq_sin_div_cos"
#check Real.tan_eq_sin_div_cos
run_cmd Lean.logInfo "DECL Set.Finite.image"
#check Set.Finite.image
run_cmd Lean.logInfo "DECL Set.Finite.isCompact"
#check Set.Finite.isCompact
run_cmd Lean.logInfo "DECL Set.Finite.isCompact_convexHull"
#check Set.Finite.isCompact_convexHull
run_cmd Lean.logInfo "DECL Set.Finite.subset"
#check Set.Finite.subset
run_cmd Lean.logInfo "DECL Set.Nonempty.ne_empty"
#check Set.Nonempty.ne_empty
run_cmd Lean.logInfo "DECL Set.Subset.antisymm"
#check Set.Subset.antisymm
run_cmd Lean.logInfo "DECL Set.Subset.trans"
#check Set.Subset.trans
run_cmd Lean.logInfo "DECL Set.disjoint_left"
#check Set.disjoint_left
run_cmd Lean.logInfo "DECL Set.eq_of_subset_of_ncard_le"
#check Set.eq_of_subset_of_ncard_le
run_cmd Lean.logInfo "DECL Set.exists_max_image"
#check Set.exists_max_image
run_cmd Lean.logInfo "DECL Set.exists_min_image"
#check Set.exists_min_image
run_cmd Lean.logInfo "DECL Set.ext"
#check Set.ext
run_cmd Lean.logInfo "DECL Set.finite_range"
#check Set.finite_range
run_cmd Lean.logInfo "DECL Set.inter_subset_right"
#check Set.inter_subset_right
run_cmd Lean.logInfo "DECL Set.ncard_congr"
#check Set.ncard_congr
run_cmd Lean.logInfo "DECL Set.ncard_image_of_injective"
#check Set.ncard_image_of_injective
run_cmd Lean.logInfo "DECL Set.ncard_le_ncard"
#check Set.ncard_le_ncard
run_cmd Lean.logInfo "DECL Set.ncard_pair"
#check Set.ncard_pair
run_cmd Lean.logInfo "DECL Set.ncard_range_of_injective"
#check Set.ncard_range_of_injective
run_cmd Lean.logInfo "DECL Sphere.assemble13"
#check Sphere.assemble13
run_cmd Lean.logInfo "DECL Sphere.chord_energy_eq"
#check Sphere.chord_energy_eq
run_cmd Lean.logInfo "DECL Sphere.dim_bounds"
#check Sphere.dim_bounds
run_cmd Lean.logInfo "DECL Sphere.dim_nontrivial"
#check Sphere.dim_nontrivial
run_cmd Lean.logInfo "DECL Sphere.finite_sound"
#check Sphere.finite_sound
run_cmd Lean.logInfo "DECL Sphere.shape_dist_le_iff"
#check Sphere.shape_dist_le_iff
run_cmd Lean.logInfo "DECL Sphere.shape_eq_iff"
#check Sphere.shape_eq_iff
run_cmd Lean.logInfo "DECL Sphere.shapes_mono"
#check Sphere.shapes_mono
run_cmd Lean.logInfo "DECL StrictMonoOn.injOn"
#check StrictMonoOn.injOn
run_cmd Lean.logInfo "DECL Submodule.Quotient.mk"
#check Submodule.Quotient.mk
run_cmd Lean.logInfo "DECL Submodule.finrank_add_finrank_orthogonal"
#check Submodule.finrank_add_finrank_orthogonal
run_cmd Lean.logInfo "DECL Submodule.finrank_le"
#check Submodule.finrank_le
run_cmd Lean.logInfo "DECL Submodule.span_induction"
#check Submodule.span_induction
run_cmd Lean.logInfo "DECL Submodule.span_le"
#check Submodule.span_le
run_cmd Lean.logInfo "DECL Submodule.subset_span"
#check Submodule.subset_span
run_cmd Lean.logInfo "DECL abs_add_le"
#check abs_add_le
run_cmd Lean.logInfo "DECL abs_le"
#check abs_le
run_cmd Lean.logInfo "DECL abs_mul"
#check abs_mul
run_cmd Lean.logInfo "DECL abs_of_neg"
#check abs_of_neg
run_cmd Lean.logInfo "DECL abs_of_nonneg"
#check abs_of_nonneg
run_cmd Lean.logInfo "DECL abs_real_inner_le_norm"
#check abs_real_inner_le_norm
run_cmd Lean.logInfo "DECL add_pow"
#check add_pow
run_cmd Lean.logInfo "DECL add_zero"
#check add_zero
run_cmd Lean.logInfo "DECL csInf_singleton"
#check csInf_singleton
run_cmd Lean.logInfo "DECL csSup_le"
#check csSup_le
run_cmd Lean.logInfo "DECL dimH_iUnion"
#check dimH_iUnion
run_cmd Lean.logInfo "DECL dimH_mono"
#check dimH_mono
run_cmd Lean.logInfo "DECL dimH_singleton"
#check dimH_singleton
run_cmd Lean.logInfo "DECL dist_comm"
#check dist_comm
run_cmd Lean.logInfo "DECL div_le_div_iff₀"
#check div_le_div_iff₀
run_cmd Lean.logInfo "DECL div_pos"
#check div_pos
run_cmd Lean.logInfo "DECL exists_hasDerivAt_eq_zero"
#check exists_hasDerivAt_eq_zero
run_cmd Lean.logInfo "DECL fderiv_comp"
#check fderiv_comp
run_cmd Lean.logInfo "DECL hasDerivAt_integral_of_dominated_loc_of_deriv_le"
#check hasDerivAt_integral_of_dominated_loc_of_deriv_le
run_cmd Lean.logInfo "DECL inner_add_left"
#check inner_add_left
run_cmd Lean.logInfo "DECL inner_add_right"
#check inner_add_right
run_cmd Lean.logInfo "DECL inner_sub_left"
#check inner_sub_left
run_cmd Lean.logInfo "DECL inner_sub_right"
#check inner_sub_right
run_cmd Lean.logInfo "DECL inner_sum"
#check inner_sum
run_cmd Lean.logInfo "DECL intermediate_value_Icc"
#check intermediate_value_Icc
run_cmd Lean.logInfo "DECL inv_anti₀"
#check inv_anti₀
run_cmd Lean.logInfo "DECL isClosed_iInter"
#check isClosed_iInter
run_cmd Lean.logInfo "DECL isCompact_setOf_finiteMeasure_le_of_compactSpace"
#check isCompact_setOf_finiteMeasure_le_of_compactSpace
run_cmd Lean.logInfo "DECL isOpen_univ"
#check isOpen_univ
run_cmd Lean.logInfo "DECL iteratedDeriv_succ"
#check iteratedDeriv_succ
run_cmd Lean.logInfo "DECL iteratedFDeriv_zero_apply"
#check iteratedFDeriv_zero_apply
run_cmd Lean.logInfo "DECL le_antisymm"
#check le_antisymm
run_cmd Lean.logInfo "DECL le_csSup"
#check le_csSup
run_cmd Lean.logInfo "DECL le_of_tendsto"
#check le_of_tendsto
run_cmd Lean.logInfo "DECL le_or_gt"
#check le_or_gt
run_cmd Lean.logInfo "DECL le_trans"
#check le_trans
run_cmd Lean.logInfo "DECL lt_of_le_of_lt"
#check lt_of_le_of_lt
run_cmd Lean.logInfo "DECL lt_of_lt_of_le"
#check lt_of_lt_of_le
run_cmd Lean.logInfo "DECL lt_of_not_ge"
#check lt_of_not_ge
run_cmd Lean.logInfo "DECL lt_or_eq_of_le"
#check lt_or_eq_of_le
run_cmd Lean.logInfo "DECL lt_or_ge"
#check lt_or_ge
run_cmd Lean.logInfo "DECL max_eq_left"
#check max_eq_left
run_cmd Lean.logInfo "DECL max_eq_right"
#check max_eq_right
run_cmd Lean.logInfo "DECL max_le"
#check max_le
run_cmd Lean.logInfo "DECL max_lt_iff"
#check max_lt_iff
run_cmd Lean.logInfo "DECL mem_closure_iff"
#check mem_closure_iff
run_cmd Lean.logInfo "DECL mem_convexHull_iff"
#check mem_convexHull_iff
run_cmd Lean.logInfo "DECL mul_eq_zero"
#check mul_eq_zero
run_cmd Lean.logInfo "DECL mul_le_mul_of_nonneg_left"
#check mul_le_mul_of_nonneg_left
run_cmd Lean.logInfo "DECL mul_nonneg"
#check mul_nonneg
run_cmd Lean.logInfo "DECL mul_pos"
#check mul_pos
run_cmd Lean.logInfo "DECL norm_add_sq_real"
#check norm_add_sq_real
run_cmd Lean.logInfo "DECL norm_mul"
#check norm_mul
run_cmd Lean.logInfo "DECL norm_smul"
#check norm_smul
run_cmd Lean.logInfo "DECL norm_sub_le"
#check norm_sub_le
run_cmd Lean.logInfo "DECL norm_sub_sq_real"
#check norm_sub_sq_real
run_cmd Lean.logInfo "DECL norm_sum_le"
#check norm_sum_le
run_cmd Lean.logInfo "DECL not_forall"
#check not_forall
run_cmd Lean.logInfo "DECL not_lt_of_ge"
#check not_lt_of_ge
run_cmd Lean.logInfo "DECL pow_eq_zero_iff"
#check pow_eq_zero_iff
run_cmd Lean.logInfo "DECL pow_le_one₀"
#check pow_le_one₀
run_cmd Lean.logInfo "DECL pow_le_pow_left₀"
#check pow_le_pow_left₀
run_cmd Lean.logInfo "DECL pow_mul"
#check pow_mul
run_cmd Lean.logInfo "DECL real_inner_comm"
#check real_inner_comm
run_cmd Lean.logInfo "DECL real_inner_le_norm"
#check real_inner_le_norm
run_cmd Lean.logInfo "DECL real_inner_self_eq_norm_sq"
#check real_inner_self_eq_norm_sq
run_cmd Lean.logInfo "DECL real_inner_smul_right"
#check real_inner_smul_right
run_cmd Lean.logInfo "DECL sq_nonneg"
#check sq_nonneg
run_cmd Lean.logInfo "DECL strictAntiOn_of_deriv_neg"
#check strictAntiOn_of_deriv_neg
run_cmd Lean.logInfo "DECL sub_le_iff_le_add"
#check sub_le_iff_le_add
run_cmd Lean.logInfo "DECL sub_pos"
#check sub_pos
run_cmd Lean.logInfo "DECL sum_inner"
#check sum_inner
run_cmd Lean.logInfo "DECL tendsto_const_nhds"
#check tendsto_const_nhds
