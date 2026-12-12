# Lean 声明索引

下列 333 个声明在本项目工具链中逐个通过了 `#check`。按名称查找可见完整类型、核验时使用的导入模块和引用它的任务。类型保留 Lean 的输出记号。`Init` 中的名称无需额外导入。其余模块可在文件开头按需补入，若已经间接导入则可省略。

只核对声明的存在和类型。应用前仍须实例化参数，核对定义域、可测性、光滑性等条件。一次导入全部模块的复核文件为 [GuideNames.lean](SphereChecks/GuideNames.lean)，不作为交付文件的依赖。

<a id="decl-001"></a>
## `AnalyticAt.comp`

`import Mathlib.Analysis.Analytic.Composition`

```text
AnalyticAt.comp.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} {G : Type u_4}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {g : F → G} {f : E → F} {x : E} (hg : AnalyticAt 𝕜 g (f x))
  (hf : AnalyticAt 𝕜 f x) : AnalyticAt 𝕜 (g ∘ f) x
```

相关任务　[M612](任务卡/M612.md)

<a id="decl-002"></a>
## `AnalyticAt.contDiffAt`

`import Mathlib.Analysis.Calculus.ContDiff.Defs`

```text
AnalyticAt.contDiffAt.{u, uE, uF} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {n : WithTop ℕ∞}
  [CompleteSpace F] (h : AnalyticAt 𝕜 f x) : ContDiffAt 𝕜 n f x
```

相关任务　[M854](任务卡/M854.md)

<a id="decl-003"></a>
## `AnalyticAt.continuousAt`

`import Mathlib.Analysis.Analytic.Basic`

```text
AnalyticAt.continuousAt.{u_1, u_2, u_3} {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
  (hf : AnalyticAt 𝕜 f x) : ContinuousAt f x
```

相关任务　[M612](任务卡/M612.md)、[M851](任务卡/M851.md)

<a id="decl-004"></a>
## `And.intro`

随 Lean 默认环境提供。

```text
And.intro {a b : Prop} (left : a) (right : b) : a ∧ b
```

相关任务　[M186](任务卡/M186.md)、[M466](任务卡/M466.md)、[M620](任务卡/M620.md)、[M719](任务卡/M719.md)、[M901](任务卡/M901.md)、[M902](任务卡/M902.md)

<a id="decl-005"></a>
## `And.left`

随 Lean 默认环境提供。

```text
And.left {a b : Prop} (self : a ∧ b) : a
```

相关任务　[M189](任务卡/M189.md)、[M586](任务卡/M586.md)、[M590](任务卡/M590.md)、[M718](任务卡/M718.md)、[M726](任务卡/M726.md)

<a id="decl-006"></a>
## `And.right`

随 Lean 默认环境提供。

```text
And.right {a b : Prop} (self : a ∧ b) : b
```

相关任务　[M177](任务卡/M177.md)、[M188](任务卡/M188.md)、[M587](任务卡/M587.md)、[M591](任务卡/M591.md)、[M726](任务卡/M726.md)

<a id="decl-007"></a>
## `Complex.mul_im`

`import Mathlib.Basic.Complex.Basic`

```text
Complex.mul_im (z w : ℂ) : (z * w).im = z.re * w.im + z.im * w.re
```

相关任务　[M317](任务卡/M317.md)、[M319](任务卡/M319.md)、[M326](任务卡/M326.md)、[M601](任务卡/M601.md)

<a id="decl-008"></a>
## `Complex.mul_re`

`import Mathlib.Basic.Complex.Basic`

```text
Complex.mul_re (z w : ℂ) : (z * w).re = z.re * w.re - z.im * w.im
```

相关任务　[M317](任务卡/M317.md)、[M319](任务卡/M319.md)、[M326](任务卡/M326.md)、[M601](任务卡/M601.md)

<a id="decl-009"></a>
## `Complex.sq_norm`

`import Mathlib.Analysis.Complex.Norm`

```text
Complex.sq_norm (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z
```

相关任务　[M317](任务卡/M317.md)、[M328](任务卡/M328.md)

<a id="decl-010"></a>
## `ContDiff.contDiffOn`

`import Mathlib.Analysis.Calculus.ContDiff.Defs`

```text
ContDiff.contDiffOn.{u, uE, uF} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {n : WithTop ℕ∞}
  (h : ContDiff 𝕜 n f) : ContDiffOn 𝕜 n f s
```

相关任务　[M830](任务卡/M830.md)

<a id="decl-011"></a>
## `ContDiffOn.comp`

`import Mathlib.Analysis.Calculus.ContDiff.Comp`

```text
ContDiffOn.comp.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} {G : Type u_4}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : WithTop ℕ∞} {s : Set E} {t : Set F} {g : F → G} {f : E → F}
  (hg : ContDiffOn 𝕜 n g t) (hf : ContDiffOn 𝕜 n f s) (st : Set.MapsTo f s t) : ContDiffOn 𝕜 n (g ∘ f) s
```

相关任务　[M310](任务卡/M310.md)

<a id="decl-012"></a>
## `Equiv.Perm.mul_apply`

`import Mathlib.Algebra.Group.End`

```text
Equiv.Perm.mul_apply.{u_4} {α : Type u_4} (f g : Equiv.Perm α) (x : α) : (f * g) x = f (g x)
```

相关任务　[M710](任务卡/M710.md)

<a id="decl-013"></a>
## `Equiv.apply_symm_apply`

`import Mathlib.Logic.Equiv.Defs`

```text
Equiv.apply_symm_apply.{u, v} {α : Sort u} {β : Sort v} (e : α ≃ β) (x : β) : e (e.symm x) = x
```

相关任务　[M158](任务卡/M158.md)、[M160](任务卡/M160.md)、[M164](任务卡/M164.md)、[M165](任务卡/M165.md)、[M166](任务卡/M166.md)、[M167](任务卡/M167.md)、[M168](任务卡/M168.md)、[M187](任务卡/M187.md)、[M192](任务卡/M192.md)、[M588](任务卡/M588.md)、[M595](任务卡/M595.md)

<a id="decl-014"></a>
## `Equiv.sum_comp`

`import Mathlib.Algebra.BigOperators.Group.Finset.Defs`

```text
Equiv.sum_comp.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} {M : Type u_3} [Fintype ι] [Fintype κ] [AddCommMonoid M]
  (e : ι ≃ κ) (g : κ → M) : ∑ i, g (e i) = ∑ i, g i
```

相关任务　[M315](任务卡/M315.md)、[M332](任务卡/M332.md)、[M336](任务卡/M336.md)、[M423](任务卡/M423.md)、[M425](任务卡/M425.md)

<a id="decl-015"></a>
## `Equiv.symm_apply_apply`

`import Mathlib.Logic.Equiv.Defs`

```text
Equiv.symm_apply_apply.{u, v} {α : Sort u} {β : Sort v} (e : α ≃ β) (x : α) : e.symm (e x) = x
```

相关任务　[M163](任务卡/M163.md)、[M164](任务卡/M164.md)、[M165](任务卡/M165.md)、[M166](任务卡/M166.md)、[M167](任务卡/M167.md)、[M168](任务卡/M168.md)、[M588](任务卡/M588.md)、[M716](任务卡/M716.md)、[M724](任务卡/M724.md)、[M735](任务卡/M735.md)

<a id="decl-016"></a>
## `Equiv.trans`

`import Mathlib.Logic.Equiv.Defs`

```text
Equiv.trans.{u, v, w} {α : Sort u} {β : Sort v} {γ : Sort w} (e₁ : α ≃ β) (e₂ : β ≃ γ) : α ≃ γ
```

相关任务　[M161](任务卡/M161.md)、[M163](任务卡/M163.md)、[M169](任务卡/M169.md)、[M187](任务卡/M187.md)、[M595](任务卡/M595.md)

<a id="decl-017"></a>
## `Exists.elim`

随 Lean 默认环境提供。

```text
Exists.elim.{u} {α : Sort u} {p : α → Prop} {b : Prop} (h₁ : ∃ x, p x) (h₂ : ∀ (a : α), p a → b) : b
```

相关任务　[M186](任务卡/M186.md)、[M187](任务卡/M187.md)、[M586](任务卡/M586.md)、[M590](任务卡/M590.md)、[M591](任务卡/M591.md)、[M620](任务卡/M620.md)

<a id="decl-018"></a>
## `Exists.intro`

随 Lean 默认环境提供。

```text
Exists.intro.{u} {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p
```

相关任务　[M587](任务卡/M587.md)、[M726](任务卡/M726.md)、[M885](任务卡/M885.md)

<a id="decl-019"></a>
## `False.elim`

随 Lean 默认环境提供。

```text
False.elim.{u} {C : Sort u} (h : False) : C
```

相关任务　[M185](任务卡/M185.md)、[M186](任务卡/M186.md)、[M188](任务卡/M188.md)、[M608](任务卡/M608.md)

<a id="decl-020"></a>
## `Filter.Eventually.and`

`import Mathlib.Order.Filter.Basic`

```text
Filter.Eventually.and.{u} {α : Type u} {p q : α → Prop} {f : Filter α} :
  Filter.Eventually p f → Filter.Eventually q f → ∀ᶠ (x : α) in f, p x ∧ q x
```

相关任务　[M516](任务卡/M516.md)、[M528](任务卡/M528.md)、[M529](任务卡/M529.md)、[M530](任务卡/M530.md)、[M531](任务卡/M531.md)、[M532](任务卡/M532.md)、[M533](任务卡/M533.md)、[M543](任务卡/M543.md)、[M544](任务卡/M544.md)、[M549](任务卡/M549.md)、[M550](任务卡/M550.md)、[M552](任务卡/M552.md)、[M553](任务卡/M553.md)、[M554](任务卡/M554.md)、[M555](任务卡/M555.md)、[M567](任务卡/M567.md)、[M578](任务卡/M578.md)、[M579](任务卡/M579.md)、[M582](任务卡/M582.md)、[M584](任务卡/M584.md)、[M612](任务卡/M612.md)、[M618](任务卡/M618.md)、[M623](任务卡/M623.md)、[M715](任务卡/M715.md)、[M867](任务卡/M867.md)

<a id="decl-021"></a>
## `Filter.Eventually.exists`

`import Mathlib.Order.Filter.Basic`

```text
Filter.Eventually.exists.{u} {α : Type u} {p : α → Prop} {f : Filter α} [f.NeBot] (hp : ∀ᶠ (x : α) in f, p x) : ∃ x, p x
```

相关任务　[M152](任务卡/M152.md)、[M505](任务卡/M505.md)、[M506](任务卡/M506.md)、[M532](任务卡/M532.md)、[M533](任务卡/M533.md)、[M543](任务卡/M543.md)、[M551](任务卡/M551.md)、[M552](任务卡/M552.md)、[M553](任务卡/M553.md)、[M554](任务卡/M554.md)、[M555](任务卡/M555.md)、[M564](任务卡/M564.md)、[M568](任务卡/M568.md)、[M585](任务卡/M585.md)

<a id="decl-022"></a>
## `Filter.Tendsto.comp`

`import Mathlib.Order.Filter.Tendsto`

```text
Filter.Tendsto.comp.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3} {f : α → β} {g : β → γ} {x : Filter α}
  {y : Filter β} {z : Filter γ} (hg : Filter.Tendsto g y z) (hf : Filter.Tendsto f x y) : Filter.Tendsto (g ∘ f) x z
```

相关任务　[M508](任务卡/M508.md)、[M513](任务卡/M513.md)、[M526](任务卡/M526.md)、[M527](任务卡/M527.md)

<a id="decl-023"></a>
## `Filter.Tendsto.div`

`import Mathlib.Topology.Algebra.GroupWithZero`

```text
Filter.Tendsto.div.{u_1, u_3} {α : Type u_1} {G₀ : Type u_3} [GroupWithZero G₀] [TopologicalSpace G₀]
  [ContinuousInv₀ G₀] [ContinuousMul G₀] {f g : α → G₀} {l : Filter α} {a b : G₀} (hf : Filter.Tendsto f l (nhds a))
  (hg : Filter.Tendsto g l (nhds b)) (hy : b ≠ 0) : Filter.Tendsto (f / g) l (nhds (a / b))
```

相关任务　[M541](任务卡/M541.md)、[M564](任务卡/M564.md)、[M573](任务卡/M573.md)

<a id="decl-024"></a>
## `Filter.Tendsto.eventually`

`import Mathlib.Order.Filter.Tendsto`

```text
Filter.Tendsto.eventually.{u_1, u_2} {α : Type u_1} {β : Type u_2} {f : α → β} {l₁ : Filter α} {l₂ : Filter β}
  {p : β → Prop} (hf : Filter.Tendsto f l₁ l₂) (h : ∀ᶠ (y : β) in l₂, p y) : ∀ᶠ (x : α) in l₁, p (f x)
```

相关任务　[M507](任务卡/M507.md)、[M511](任务卡/M511.md)、[M516](任务卡/M516.md)、[M539](任务卡/M539.md)、[M541](任务卡/M541.md)、[M542](任务卡/M542.md)、[M549](任务卡/M549.md)、[M569](任务卡/M569.md)、[M576](任务卡/M576.md)、[M577](任务卡/M577.md)

<a id="decl-025"></a>
## `Filter.Tendsto.norm`

`import Mathlib.Analysis.Normed.Group.Continuity`

```text
Filter.Tendsto.norm.{u_1, u_4} {α : Type u_1} {E : Type u_4} [SeminormedAddGroup E] {a : E} {l : Filter α} {f : α → E}
  (h : Filter.Tendsto f l (nhds a)) : Filter.Tendsto (fun x => ‖f x‖) l (nhds ‖a‖)
```

相关任务　[M508](任务卡/M508.md)

<a id="decl-026"></a>
## `Filter.Tendsto.prodMk`

`import Mathlib.Order.Filter.Prod`

```text
Filter.Tendsto.prodMk.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3} {f : Filter α} {g : Filter β}
  {h : Filter γ} {m₁ : α → β} {m₂ : α → γ} (h₁ : Filter.Tendsto m₁ f g) (h₂ : Filter.Tendsto m₂ f h) :
  Filter.Tendsto (fun x => (m₁ x, m₂ x)) f (g ×ˢ h)
```

相关任务　[M514](任务卡/M514.md)

<a id="decl-027"></a>
## `Filter.eventually_all`

`import Mathlib.Order.Filter.Finite`

```text
Filter.eventually_all.{u, u_1} {α : Type u} {ι : Sort u_1} [Finite ι] {l : Filter α} {p : ι → α → Prop} :
  (∀ᶠ (x : α) in l, ∀ (i : ι), p i x) ↔ ∀ (i : ι), ∀ᶠ (x : α) in l, p i x
```

相关任务　[M110](任务卡/M110.md)、[M152](任务卡/M152.md)

<a id="decl-028"></a>
## `Fin.sum_univ_succ`

`import Mathlib.Algebra.BigOperators.Fin`

```text
Fin.sum_univ_succ.{u_2} {M : Type u_2} [AddCommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) : ∑ i, f i = f 0 + ∑ i, f i.succ
```

相关任务　[M176](任务卡/M176.md)、[M180](任务卡/M180.md)、[M183](任务卡/M183.md)、[M184](任务卡/M184.md)、[M307](任务卡/M307.md)、[M314](任务卡/M314.md)、[M320](任务卡/M320.md)、[M331](任务卡/M331.md)、[M337](任务卡/M337.md)、[M350](任务卡/M350.md)、[M351](任务卡/M351.md)、[M353](任务卡/M353.md)、[M354](任务卡/M354.md)

<a id="decl-029"></a>
## `Finite.injective_iff_surjective`

`import Mathlib.Data.Fintype.Card`

```text
Finite.injective_iff_surjective.{u_1} {α : Type u_1} [Finite α] {f : α → α} :
  Function.Injective f ↔ Function.Surjective f
```

相关任务　[M154](任务卡/M154.md)

<a id="decl-030"></a>
## `Finset.abs_sum_le_sum_abs`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.abs_sum_le_sum_abs.{u_1, u_8} {ι : Type u_1} {G : Type u_8} [AddCommGroup G] [LinearOrder G]
  [IsOrderedAddMonoid G] (f : ι → G) (s : Finset ι) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i|
```

相关任务　[M323](任务卡/M323.md)

<a id="decl-031"></a>
## `Finset.card_compl`

`import Mathlib.Data.Fintype.Card`

```text
Finset.card_compl.{u_1} {α : Type u_1} [DecidableEq α] [Fintype α] (s : Finset α) : sᶜ.card = Fintype.card α - s.card
```

相关任务　[M336](任务卡/M336.md)

<a id="decl-032"></a>
## `Finset.card_filter`

`import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise`

```text
Finset.card_filter.{u_1} {ι : Type u_1} (p : ι → Prop) [DecidablePred p] (s : Finset ι) :
  {i ∈ s | p i}.card = ∑ i ∈ s, if p i then 1 else 0
```

相关任务　[M104](任务卡/M104.md)

<a id="decl-033"></a>
## `Finset.card_filter_le`

`import Mathlib.Data.Finset.Card`

```text
Finset.card_filter_le.{u_1} {α : Type u_1} (s : Finset α) (p : α → Prop) [DecidablePred p] :
  (Finset.filter p s).card ≤ s.card
```

相关任务　[M156](任务卡/M156.md)

<a id="decl-034"></a>
## `Finset.card_insert_of_notMem`

`import Mathlib.Data.Finset.Card`

```text
Finset.card_insert_of_notMem.{u_1} {α : Type u_1} {s : Finset α} {a : α} [DecidableEq α] (h : a ∉ s) :
  (insert a s).card = s.card + 1
```

相关任务　[M152](任务卡/M152.md)

<a id="decl-035"></a>
## `Finset.card_le_card`

`import Mathlib.Data.Finset.Card`

```text
Finset.card_le_card.{u_1} {α : Type u_1} {s t : Finset α} : s ⊆ t → s.card ≤ t.card
```

相关任务　[M162](任务卡/M162.md)、[M308](任务卡/M308.md)、[M316](任务卡/M316.md)、[M441](任务卡/M441.md)、[M860](任务卡/M860.md)、[M861](任务卡/M861.md)

<a id="decl-036"></a>
## `Finset.card_le_univ`

`import Mathlib.Data.Fintype.Card`

```text
Finset.card_le_univ.{u_1} {α : Type u_1} [Fintype α] (s : Finset α) : s.card ≤ Fintype.card α
```

相关任务　[M306](任务卡/M306.md)、[M464](任务卡/M464.md)、[M465](任务卡/M465.md)

<a id="decl-037"></a>
## `Finset.card_lt_card`

`import Mathlib.Data.Finset.Card`

```text
Finset.card_lt_card.{u_1} {α : Type u_1} {s t : Finset α} (h : s ⊂ t) : s.card < t.card
```

相关任务　[M853](任务卡/M853.md)

<a id="decl-038"></a>
## `Finset.card_union_of_disjoint`

`import Mathlib.Data.Finset.Card`

```text
Finset.card_union_of_disjoint.{u_1} {α : Type u_1} {s t : Finset α} [DecidableEq α] :
  Disjoint s t → (s ∪ t).card = s.card + t.card
```

相关任务　[M160](任务卡/M160.md)、[M306](任务卡/M306.md)、[M464](任务卡/M464.md)

<a id="decl-039"></a>
## `Finset.centerMass_mem_convexHull`

`import Mathlib.Analysis.Convex.Combination`

```text
Finset.centerMass_mem_convexHull.{u_1, u_3, u_5} {R : Type u_1} {E : Type u_3} {ι : Type u_5} [Field R] [AddCommGroup E]
  [Module R E] {s : Set E} [LinearOrder R] [IsStrictOrderedRing R] (t : Finset ι) {w : ι → R} (hw₀ : ∀ i ∈ t, 0 ≤ w i)
  (hws : 0 < ∑ i ∈ t, w i) {z : ι → E} (hz : ∀ i ∈ t, z i ∈ s) : t.centerMass w z ∈ (convexHull R) s
```

相关任务　[M208](任务卡/M208.md)

<a id="decl-040"></a>
## `Finset.eventually_all`

`import Mathlib.Order.Filter.Finite`

```text
Finset.eventually_all.{u, u_1} {α : Type u} {ι : Type u_1} (I : Finset ι) {l : Filter α} {p : ι → α → Prop} :
  (∀ᶠ (x : α) in l, ∀ i ∈ I, p i x) ↔ ∀ i ∈ I, ∀ᶠ (x : α) in l, p i x
```

相关任务　[M618](任务卡/M618.md)

<a id="decl-041"></a>
## `Finset.exists_max_image`

`import Mathlib.Data.Finset.Max`

```text
Finset.exists_max_image.{u_1, u_2} {α : Type u_1} {β : Type u_2} [LinearOrder α] (s : Finset β) (f : β → α)
  (h : s.Nonempty) : ∃ x ∈ s, ∀ x' ∈ s, f x' ≤ f x
```

相关任务　[M131](任务卡/M131.md)、[M145](任务卡/M145.md)、[M161](任务卡/M161.md)、[M334](任务卡/M334.md)

<a id="decl-042"></a>
## `Finset.exists_mem_eq_sup'`

`import Mathlib.Data.Finset.Lattice.Fold`

```text
Finset.exists_mem_eq_sup'.{u_2, u_5} {α : Type u_2} {ι : Type u_5} [LinearOrder α] {s : Finset ι} (H : s.Nonempty)
  (f : ι → α) : ∃ i ∈ s, s.sup' H f = f i
```

相关任务　[M144](任务卡/M144.md)、[M151](任务卡/M151.md)

<a id="decl-043"></a>
## `Finset.exists_min_image`

`import Mathlib.Data.Finset.Max`

```text
Finset.exists_min_image.{u_1, u_2} {α : Type u_1} {β : Type u_2} [LinearOrder α] (s : Finset β) (f : β → α)
  (h : s.Nonempty) : ∃ x ∈ s, ∀ x' ∈ s, f x ≤ f x'
```

相关任务　[M138](任务卡/M138.md)、[M141](任务卡/M141.md)、[M145](任务卡/M145.md)

<a id="decl-044"></a>
## `Finset.finite_toSet`

`import Mathlib.Data.Set.Finite.Basic`

```text
Finset.finite_toSet.{u} {α : Type u} (s : Finset α) : (↑s).Finite
```

相关任务　[M617](任务卡/M617.md)

<a id="decl-045"></a>
## `Finset.mem_filter`

`import Mathlib.Data.Finset.Filter`

```text
Finset.mem_filter.{u_1} {α : Type u_1} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α} :
  a ∈ Finset.filter p s ↔ a ∈ s ∧ p a
```

相关任务　[M162](任务卡/M162.md)、[M163](任务卡/M163.md)、[M810](任务卡/M810.md)

<a id="decl-046"></a>
## `Finset.mem_powersetCard`

`import Mathlib.Data.Finset.Powerset`

```text
Finset.mem_powersetCard.{u_1} {α : Type u_1} {n : ℕ} {s t : Finset α} : s ∈ Finset.powersetCard n t ↔ s ⊆ t ∧ s.card = n
```

相关任务　[M334](任务卡/M334.md)

<a id="decl-047"></a>
## `Finset.mul_sum`

`import Mathlib.Algebra.BigOperators.Ring.Finset`

```text
Finset.mul_sum.{u_1, u_4} {ι : Type u_1} {R : Type u_4} [NonUnitalNonAssocSemiring R] (s : Finset ι) (f : ι → R)
  (a : R) : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i
```

相关任务　[M123](任务卡/M123.md)、[M142](任务卡/M142.md)、[M143](任务卡/M143.md)、[M427](任务卡/M427.md)、[M602](任务卡/M602.md)、[M606](任务卡/M606.md)、[M733](任务卡/M733.md)、[M856](任务卡/M856.md)、[M862](任务卡/M862.md)、[M871](任务卡/M871.md)、[M872](任务卡/M872.md)

<a id="decl-048"></a>
## `Finset.prod_congr`

`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

```text
Finset.prod_congr.{u_1, u_4} {ι : Type u_1} {M : Type u_4} {s₁ s₂ : Finset ι} [CommMonoid M] {f g : ι → M}
  (h : s₁ = s₂) : (∀ x ∈ s₂, f x = g x) → s₁.prod f = s₂.prod g
```

相关任务　[M331](任务卡/M331.md)

<a id="decl-049"></a>
## `Finset.prod_mul_distrib`

`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

```text
Finset.prod_mul_distrib.{u_1, u_4} {ι : Type u_1} {M : Type u_4} {s : Finset ι} [CommMonoid M] {f g : ι → M} :
  ∏ x ∈ s, f x * g x = (∏ x ∈ s, f x) * ∏ x ∈ s, g x
```

相关任务　[M121](任务卡/M121.md)

<a id="decl-050"></a>
## `Finset.prod_ne_zero_iff`

`import Mathlib.Algebra.BigOperators.GroupWithZero.Finset`

```text
Finset.prod_ne_zero_iff.{u_1, u_4} {ι : Type u_1} {M₀ : Type u_4} [CommMonoidWithZero M₀] {f : ι → M₀} {s : Finset ι}
  [Nontrivial M₀] [NoZeroDivisors M₀] : ∏ x ∈ s, f x ≠ 0 ↔ ∀ a ∈ s, f a ≠ 0
```

相关任务　[M329](任务卡/M329.md)、[M330](任务卡/M330.md)、[M406](任务卡/M406.md)、[M459](任务卡/M459.md)

<a id="decl-051"></a>
## `Finset.prod_nonneg`

`import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset`

```text
Finset.prod_nonneg.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R]
  [PosMulMono R] {f : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i
```

相关任务　[M225](任务卡/M225.md)

<a id="decl-052"></a>
## `Finset.prod_pos`

`import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset`

```text
Finset.prod_pos.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
  [PosMulStrictMono R] [Nontrivial R] {f : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i
```

相关任务　[M209](任务卡/M209.md)、[M214](任务卡/M214.md)

<a id="decl-053"></a>
## `Finset.single_le_sum`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.single_le_sum.{u_1, u_5} {ι : Type u_1} {N : Type u_5} [AddCommMonoid N] [Preorder N] {f : ι → N} {s : Finset ι}
  [AddLeftMono N] (hf : ∀ i ∈ s, 0 ≤ f i) {a : ι} (h : a ∈ s) : f a ≤ ∑ x ∈ s, f x
```

相关任务　[M210](任务卡/M210.md)、[M628](任务卡/M628.md)、[M638](任务卡/M638.md)、[M807](任务卡/M807.md)、[M810](任务卡/M810.md)

<a id="decl-054"></a>
## `Finset.sum_add_distrib`

`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

```text
Finset.sum_add_distrib.{u_1, u_4} {ι : Type u_1} {M : Type u_4} {s : Finset ι} [AddCommMonoid M] {f g : ι → M} :
  ∑ x ∈ s, (f x + g x) = ∑ x ∈ s, f x + ∑ x ∈ s, g x
```

相关任务　[M126](任务卡/M126.md)、[M211](任务卡/M211.md)、[M215](任务卡/M215.md)、[M216](任务卡/M216.md)、[M311](任务卡/M311.md)、[M314](任务卡/M314.md)、[M335](任务卡/M335.md)、[M418](任务卡/M418.md)、[M427](任务卡/M427.md)、[M437](任务卡/M437.md)、[M511](任务卡/M511.md)、[M534](任务卡/M534.md)、[M542](任务卡/M542.md)、[M547](任务卡/M547.md)、[M559](任务卡/M559.md)、[M570](任务卡/M570.md)、[M610](任务卡/M610.md)、[M613](任务卡/M613.md)、[M701](任务卡/M701.md)、[M714](任务卡/M714.md)、[M728](任务卡/M728.md)、[M823](任务卡/M823.md)

<a id="decl-055"></a>
## `Finset.sum_bij`

`import Mathlib.Algebra.BigOperators.Group.Finset.Defs`

```text
Finset.sum_bij.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} {M : Type u_3} [AddCommMonoid M] {s : Finset ι}
  {t : Finset κ} {f : ι → M} {g : κ → M} (i : (a : ι) → a ∈ s → κ) (hi : ∀ (a : ι) (ha : a ∈ s), i a ha ∈ t)
  (i_inj : ∀ (a₁ : ι) (ha₁ : a₁ ∈ s) (a₂ : ι) (ha₂ : a₂ ∈ s), i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂)
  (i_surj : ∀ b ∈ t, ∃ a, ∃ (ha : a ∈ s), i a ha = b) (h : ∀ (a : ι) (ha : a ∈ s), f a = g (i a ha)) :
  ∑ x ∈ s, f x = ∑ x ∈ t, g x
```

相关任务　[M154](任务卡/M154.md)、[M160](任务卡/M160.md)、[M604](任务卡/M604.md)、[M636](任务卡/M636.md)、[M637](任务卡/M637.md)、[M868](任务卡/M868.md)

<a id="decl-056"></a>
## `Finset.sum_comm`

`import Mathlib.Algebra.BigOperators.Group.Finset.Sigma`

```text
Finset.sum_comm.{u_3, u_4, u_5} {α : Type u_3} {β : Type u_4} {γ : Type u_5} [AddCommMonoid β] {s : Finset γ}
  {t : Finset α} {f : γ → α → β} : ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y
```

相关任务　[M121](任务卡/M121.md)、[M122](任务卡/M122.md)、[M123](任务卡/M123.md)、[M127](任务卡/M127.md)、[M128](任务卡/M128.md)、[M134](任务卡/M134.md)、[M139](任务卡/M139.md)、[M143](任务卡/M143.md)、[M150](任务卡/M150.md)、[M184](任务卡/M184.md)、[M213](任务卡/M213.md)、[M226](任务卡/M226.md)、[M301](任务卡/M301.md)、[M304](任务卡/M304.md)、[M309](任务卡/M309.md)、[M311](任务卡/M311.md)、[M319](任务卡/M319.md)、[M322](任务卡/M322.md)、[M333](任务卡/M333.md)、[M334](任务卡/M334.md)、[M338](任务卡/M338.md)、[M339](任务卡/M339.md)、[M352](任务卡/M352.md)、[M403](任务卡/M403.md)、[M417](任务卡/M417.md)、[M418](任务卡/M418.md)、[M421](任务卡/M421.md)、[M434](任务卡/M434.md)、[M452](任务卡/M452.md)、[M460](任务卡/M460.md)、[M502](任务卡/M502.md)、[M572](任务卡/M572.md)、[M575](任务卡/M575.md)、[M601](任务卡/M601.md)、[M602](任务卡/M602.md)、[M631](任务卡/M631.md)、[M802](任务卡/M802.md)、[M818](任务卡/M818.md)、[M824](任务卡/M824.md)、[M856](任务卡/M856.md)、[M858](任务卡/M858.md)、[M859](任务卡/M859.md)、[M862](任务卡/M862.md)、[M871](任务卡/M871.md)、[M872](任务卡/M872.md)、[M875](任务卡/M875.md)

<a id="decl-057"></a>
## `Finset.sum_congr`

`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

```text
Finset.sum_congr.{u_1, u_4} {ι : Type u_1} {M : Type u_4} {s₁ s₂ : Finset ι} [AddCommMonoid M] {f g : ι → M}
  (h : s₁ = s₂) : (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g
```

相关任务　[M121](任务卡/M121.md)、[M123](任务卡/M123.md)、[M139](任务卡/M139.md)、[M206](任务卡/M206.md)、[M218](任务卡/M218.md)、[M220](任务卡/M220.md)、[M325](任务卡/M325.md)、[M404](任务卡/M404.md)、[M521](任务卡/M521.md)、[M525](任务卡/M525.md)、[M540](任务卡/M540.md)、[M544](任务卡/M544.md)、[M566](任务卡/M566.md)、[M572](任务卡/M572.md)、[M719](任务卡/M719.md)、[M805](任务卡/M805.md)、[M869](任务卡/M869.md)、[M876](任务卡/M876.md)

<a id="decl-058"></a>
## `Finset.sum_eq_card_nsmul`

`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

```text
Finset.sum_eq_card_nsmul.{u_1, u_4} {ι : Type u_1} {M : Type u_4} {s : Finset ι} [AddCommMonoid M] {f : ι → M} {b : M}
  (hf : ∀ a ∈ s, f a = b) : ∑ a ∈ s, f a = s.card • b
```

相关任务　[M177](任务卡/M177.md)、[M503](任务卡/M503.md)、[M530](任务卡/M530.md)、[M550](任务卡/M550.md)、[M551](任务卡/M551.md)、[M583](任务卡/M583.md)

<a id="decl-059"></a>
## `Finset.sum_eq_single`

`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

```text
Finset.sum_eq_single.{u_1, u_4} {ι : Type u_1} {M : Type u_4} [AddCommMonoid M] {s : Finset ι} {f : ι → M} (a : ι)
  (h₀ : ∀ b ∈ s, b ≠ a → f b = 0) (h₁ : a ∉ s → f a = 0) : ∑ x ∈ s, f x = f a
```

相关任务　[M309](任务卡/M309.md)

<a id="decl-060"></a>
## `Finset.sum_eq_zero`

`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

```text
Finset.sum_eq_zero.{u_1, u_4} {ι : Type u_1} {M : Type u_4} {s : Finset ι} [AddCommMonoid M] {f : ι → M}
  (h : ∀ x ∈ s, f x = 0) : ∑ x ∈ s, f x = 0
```

相关任务　[M634](任务卡/M634.md)、[M801](任务卡/M801.md)

<a id="decl-061"></a>
## `Finset.sum_eq_zero_iff_of_nonneg`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.sum_eq_zero_iff_of_nonneg.{u_1, u_5} {ι : Type u_1} {N : Type u_5} [AddCommMonoid N] [PartialOrder N] {f : ι → N}
  {s : Finset ι} [IsOrderedAddMonoid N] : (∀ i ∈ s, 0 ≤ f i) → (∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0)
```

相关任务　[M312](任务卡/M312.md)、[M346](任务卡/M346.md)、[M355](任务卡/M355.md)、[M520](任务卡/M520.md)、[M605](任务卡/M605.md)、[M874](任务卡/M874.md)

<a id="decl-062"></a>
## `Finset.sum_fiberwise`

`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

```text
Finset.sum_fiberwise.{u_1, u_2, u_4} {ι : Type u_1} {κ : Type u_2} {M : Type u_4} [AddCommMonoid M] [DecidableEq κ]
  [Fintype κ] (s : Finset ι) (g : ι → κ) (f : ι → M) : ∑ j, ∑ i ∈ s with g i = j, f i = ∑ i ∈ s, f i
```

相关任务　[M218](任务卡/M218.md)

<a id="decl-063"></a>
## `Finset.sum_filter`

`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

```text
Finset.sum_filter.{u_1, u_4} {ι : Type u_1} {M : Type u_4} {s : Finset ι} [AddCommMonoid M] (p : ι → Prop)
  [DecidablePred p] (f : ι → M) : ∑ a ∈ s with p a, f a = ∑ a ∈ s, if p a then f a else 0
```

相关任务　[M137](任务卡/M137.md)、[M327](任务卡/M327.md)、[M502](任务卡/M502.md)、[M803](任务卡/M803.md)

<a id="decl-064"></a>
## `Finset.sum_le_sum`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.sum_le_sum.{u_1, u_5} {ι : Type u_1} {N : Type u_5} [AddCommMonoid N] [Preorder N] {f g : ι → N} {s : Finset ι}
  [AddLeftMono N] (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i
```

相关任务　[M131](任务卡/M131.md)、[M150](任务卡/M150.md)、[M210](任务卡/M210.md)、[M213](任务卡/M213.md)、[M215](任务卡/M215.md)、[M224](任务卡/M224.md)、[M316](任务卡/M316.md)、[M321](任务卡/M321.md)、[M323](任务卡/M323.md)、[M324](任务卡/M324.md)、[M404](任务卡/M404.md)、[M408](任务卡/M408.md)、[M409](任务卡/M409.md)、[M414](任务卡/M414.md)、[M429](任务卡/M429.md)、[M430](任务卡/M430.md)、[M440](任务卡/M440.md)、[M448](任务卡/M448.md)、[M507](任务卡/M507.md)、[M545](任务卡/M545.md)、[M603](任务卡/M603.md)、[M630](任务卡/M630.md)、[M632](任务卡/M632.md)、[M703](任务卡/M703.md)、[M704](任务卡/M704.md)、[M712](任务卡/M712.md)、[M722](任务卡/M722.md)、[M723](任务卡/M723.md)、[M730](任务卡/M730.md)、[M803](任务卡/M803.md)、[M804](任务卡/M804.md)、[M806](任务卡/M806.md)、[M809](任务卡/M809.md)、[M812](任务卡/M812.md)、[M813](任务卡/M813.md)、[M820](任务卡/M820.md)、[M859](任务卡/M859.md)

<a id="decl-065"></a>
## `Finset.sum_le_sum_of_subset_of_nonneg`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.sum_le_sum_of_subset_of_nonneg.{u_1, u_5} {ι : Type u_1} {N : Type u_5} [AddCommMonoid N] [Preorder N]
  {f : ι → N} {s t : Finset ι} [AddLeftMono N] (h : s ⊆ t) (hf : ∀ i ∈ t, i ∉ s → 0 ≤ f i) : ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i
```

相关任务　[M321](任务卡/M321.md)

<a id="decl-066"></a>
## `Finset.sum_lt_sum`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.sum_lt_sum.{u_1, u_4} {ι : Type u_1} {M : Type u_4} [AddCommMonoid M] [Preorder M] [IsOrderedCancelAddMonoid M]
  {f g : ι → M} {s : Finset ι} [AddLeftStrictMono M] (hle : ∀ i ∈ s, f i ≤ g i) (hlt : ∃ i ∈ s, f i < g i) :
  ∑ i ∈ s, f i < ∑ i ∈ s, g i
```

相关任务　[M133](任务卡/M133.md)

<a id="decl-067"></a>
## `Finset.sum_lt_sum_of_nonempty`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.sum_lt_sum_of_nonempty.{u_1, u_4} {ι : Type u_1} {M : Type u_4} [AddCommMonoid M] [Preorder M]
  [IsOrderedCancelAddMonoid M] {f g : ι → M} {s : Finset ι} [AddLeftStrictMono M] (hs : s.Nonempty)
  (hlt : ∀ i ∈ s, f i < g i) : ∑ i ∈ s, f i < ∑ i ∈ s, g i
```

相关任务　[M154](任务卡/M154.md)、[M184](任务卡/M184.md)、[M427](任务卡/M427.md)

<a id="decl-068"></a>
## `Finset.sum_mul`

`import Mathlib.Algebra.BigOperators.Ring.Finset`

```text
Finset.sum_mul.{u_1, u_4} {ι : Type u_1} {R : Type u_4} [NonUnitalNonAssocSemiring R] (s : Finset ι) (f : ι → R)
  (a : R) : (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a
```

相关任务　[M123](任务卡/M123.md)、[M142](任务卡/M142.md)、[M143](任务卡/M143.md)、[M214](任务卡/M214.md)、[M302](任务卡/M302.md)、[M581](任务卡/M581.md)、[M602](任务卡/M602.md)、[M732](任务卡/M732.md)、[M733](任务卡/M733.md)

<a id="decl-069"></a>
## `Finset.sum_neg`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.sum_neg.{u_1, u_4} {ι : Type u_1} {M : Type u_4} [AddCommMonoid M] [Preorder M] [IsOrderedCancelAddMonoid M]
  {f : ι → M} {s : Finset ι} [AddLeftStrictMono M] (h : ∀ i ∈ s, f i < 0) (hs : s.Nonempty) : ∑ i ∈ s, f i < 0
```

相关任务　[M633](任务卡/M633.md)

<a id="decl-070"></a>
## `Finset.sum_nonneg`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.sum_nonneg.{u_1, u_5} {ι : Type u_1} {N : Type u_5} [AddCommMonoid N] [Preorder N] {f : ι → N} {s : Finset ι}
  [AddLeftMono N] (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i
```

相关任务　[M135](任务卡/M135.md)、[M137](任务卡/M137.md)、[M150](任务卡/M150.md)、[M219](任务卡/M219.md)、[M312](任务卡/M312.md)、[M335](任务卡/M335.md)、[M339](任务卡/M339.md)、[M352](任务卡/M352.md)、[M407](任务卡/M407.md)、[M408](任务卡/M408.md)、[M412](任务卡/M412.md)、[M413](任务卡/M413.md)、[M414](任务卡/M414.md)、[M435](任务卡/M435.md)、[M438](任务卡/M438.md)、[M440](任务卡/M440.md)、[M449](任务卡/M449.md)、[M512](任务卡/M512.md)、[M514](任务卡/M514.md)、[M525](任务卡/M525.md)、[M563](任务卡/M563.md)、[M574](任务卡/M574.md)、[M576](任务卡/M576.md)、[M603](任务卡/M603.md)、[M604](任务卡/M604.md)、[M633](任务卡/M633.md)、[M810](任务卡/M810.md)、[M872](任务卡/M872.md)、[M873](任务卡/M873.md)、[M875](任务卡/M875.md)

<a id="decl-071"></a>
## `Finset.sum_nonpos`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.sum_nonpos.{u_1, u_5} {ι : Type u_1} {N : Type u_5} [AddCommMonoid N] [Preorder N] {f : ι → N} {s : Finset ι}
  [AddLeftMono N] (h : ∀ i ∈ s, f i ≤ 0) : ∑ i ∈ s, f i ≤ 0
```

相关任务　[M402](任务卡/M402.md)、[M411](任务卡/M411.md)

<a id="decl-072"></a>
## `Finset.sum_pos`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.sum_pos.{u_1, u_4} {ι : Type u_1} {M : Type u_4} [AddCommMonoid M] [Preorder M] [IsOrderedCancelAddMonoid M]
  {f : ι → M} {s : Finset ι} [AddLeftStrictMono M] (h : ∀ i ∈ s, 0 < f i) (hs : s.Nonempty) : 0 < ∑ i ∈ s, f i
```

相关任务　[M138](任务卡/M138.md)、[M226](任务卡/M226.md)、[M537](任务卡/M537.md)

<a id="decl-073"></a>
## `Finset.sum_pos'`

`import Mathlib.Algebra.Order.BigOperators.Group.Finset`

```text
Finset.sum_pos'.{u_1, u_4} {ι : Type u_1} {M : Type u_4} [AddCommMonoid M] [Preorder M] [IsOrderedCancelAddMonoid M]
  {f : ι → M} {s : Finset ι} [AddLeftStrictMono M] (h : ∀ i ∈ s, 0 ≤ f i) (hs : ∃ i ∈ s, 0 < f i) : 0 < ∑ i ∈ s, f i
```

相关任务　[M212](任务卡/M212.md)、[M215](任务卡/M215.md)

<a id="decl-074"></a>
## `Finset.sum_singleton`

`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

```text
Finset.sum_singleton.{u_1, u_4} {ι : Type u_1} {M : Type u_4} [AddCommMonoid M] (f : ι → M) (a : ι) :
  ∑ x ∈ {a}, f x = f a
```

相关任务　[M410](任务卡/M410.md)、[M426](任务卡/M426.md)

<a id="decl-075"></a>
## `Finset.sum_sub_distrib`

`import Mathlib.Algebra.BigOperators.Group.Finset.Defs`

```text
Finset.sum_sub_distrib.{u_1, u_5} {ι : Type u_1} {G : Type u_5} {s : Finset ι} [SubtractionCommMonoid G] (f g : ι → G) :
  ∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x
```

相关任务　[M212](任务卡/M212.md)、[M302](任务卡/M302.md)、[M339](任务卡/M339.md)、[M580](任务卡/M580.md)、[M814](任务卡/M814.md)

<a id="decl-076"></a>
## `Finset.sum_subset`

`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

```text
Finset.sum_subset.{u_1, u_4} {ι : Type u_1} {M : Type u_4} {s₁ s₂ : Finset ι} [AddCommMonoid M] {f : ι → M}
  (h : s₁ ⊆ s₂) (hf : ∀ x ∈ s₂, x ∉ s₁ → f x = 0) : ∑ x ∈ s₁, f x = ∑ x ∈ s₂, f x
```

相关任务　[M876](任务卡/M876.md)

<a id="decl-077"></a>
## `Function.Injective.ne`

随 Lean 默认环境提供。

```text
Function.Injective.ne.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} {f : α → β} (hf : Function.Injective f) {a₁ a₂ : α} :
  a₁ ≠ a₂ → f a₁ ≠ f a₂
```

相关任务　[M164](任务卡/M164.md)、[M173](任务卡/M173.md)、[M185](任务卡/M185.md)、[M861](任务卡/M861.md)

<a id="decl-078"></a>
## `Function.Involutive.bijective`

`import Mathlib.Logic.Function.Basic`

```text
Function.Involutive.bijective.{u} {α : Sort u} {f : α → α} (h : Function.Involutive f) : Function.Bijective f
```

相关任务　[M868](任务卡/M868.md)

<a id="decl-079"></a>
## `Function.Involutive.toPerm`

`import Mathlib.Logic.Equiv.Basic`

```text
Function.Involutive.toPerm.{u_1} {α : Sort u_1} (f : α → α) (h : Function.Involutive f) : Equiv.Perm α
```

相关任务　[M161](任务卡/M161.md)、[M717](任务卡/M717.md)

<a id="decl-080"></a>
## `Function.comp_apply`

随 Lean 默认环境提供。

```text
Function.comp_apply.{u_1, u_2, u_3} {β : Sort u_1} {δ : Sort u_2} {α : Sort u_3} {f : β → δ} {g : α → β} {x : α} :
  (f ∘ g) x = f (g x)
```

相关任务　[M169](任务卡/M169.md)、[M588](任务卡/M588.md)、[M709](任务卡/M709.md)

<a id="decl-081"></a>
## `HasDerivAt.add`

`import Mathlib.Analysis.Calculus.Deriv.Add`

```text
HasDerivAt.add.{u, v} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f g : 𝕜 → F} {f' g' : F} {x : 𝕜} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) : HasDerivAt (f + g) (f' + g') x
```

相关任务　[M424](任务卡/M424.md)、[M556](任务卡/M556.md)、[M715](任务卡/M715.md)、[M821](任务卡/M821.md)、[M856](任务卡/M856.md)

<a id="decl-082"></a>
## `HasDerivAt.comp`

`import Mathlib.Analysis.Calculus.Deriv.Comp`

```text
HasDerivAt.comp.{u, u_1} {𝕜 : Type u} [NontriviallyNormedField 𝕜] (x : 𝕜) {𝕜' : Type u_1} [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {h : 𝕜 → 𝕜'} {h₂ : 𝕜' → 𝕜'} {h' h₂' : 𝕜'} (hh₂ : HasDerivAt h₂ h₂' (h x))
  (hh : HasDerivAt h h' x) : HasDerivAt (h₂ ∘ h) (h₂' * h') x
```

相关任务　[M125](任务卡/M125.md)、[M145](任务卡/M145.md)、[M171](任务卡/M171.md)、[M201](任务卡/M201.md)、[M406](任务卡/M406.md)、[M446](任务卡/M446.md)、[M449](任务卡/M449.md)、[M451](任务卡/M451.md)、[M452](任务卡/M452.md)、[M453](任务卡/M453.md)、[M456](任务卡/M456.md)、[M457](任务卡/M457.md)、[M512](任务卡/M512.md)、[M515](任务卡/M515.md)、[M539](任务卡/M539.md)、[M541](任务卡/M541.md)、[M577](任务卡/M577.md)、[M802](任务卡/M802.md)、[M816](任务卡/M816.md)、[M822](任务卡/M822.md)、[M824](任务卡/M824.md)、[M854](任务卡/M854.md)

<a id="decl-083"></a>
## `HasDerivAt.const_mul`

`import Mathlib.Analysis.Calculus.Deriv.Mul`

```text
HasDerivAt.const_mul.{u, u_3} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {x : 𝕜} {𝔸 : Type u_3} [NormedRing 𝔸]
  [NormedAlgebra 𝕜 𝔸] {d : 𝕜 → 𝔸} {d' : 𝔸} (c : 𝔸) (hd : HasDerivAt d d' x) : HasDerivAt (fun y => c * d y) (c * d') x
```

相关任务　[M621](任务卡/M621.md)、[M823](任务卡/M823.md)

<a id="decl-084"></a>
## `HasDerivAt.div`

`import Mathlib.Analysis.Calculus.Deriv.Inv`

```text
HasDerivAt.div.{u, u_1} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {x : 𝕜} {𝕜' : Type u_1} [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {c d : 𝕜 → 𝕜'} {c' d' : 𝕜'} (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) (hx : d x ≠ 0) :
  HasDerivAt (c / d) ((c' * d x - c x * d') / d x ^ 2) x
```

相关任务　[M171](任务卡/M171.md)、[M524](任务卡/M524.md)、[M546](任务卡/M546.md)、[M559](任务卡/M559.md)、[M614](任务卡/M614.md)

<a id="decl-085"></a>
## `HasDerivAt.exp`

`import Mathlib.Analysis.SpecialFunctions.ExpDeriv`

```text
HasDerivAt.exp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
  HasDerivAt (fun x => Real.exp (f x)) (Real.exp (f x) * f') x
```

相关任务　[M202](任务卡/M202.md)、[M205](任务卡/M205.md)、[M621](任务卡/M621.md)、[M826](任务卡/M826.md)

<a id="decl-086"></a>
## `HasDerivAt.fun_sum`

`import Mathlib.Analysis.Calculus.Deriv.Add`

```text
HasDerivAt.fun_sum.{u, v, u_1} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {x : 𝕜} {ι : Type u_1} {u : Finset ι} {A : ι → 𝕜 → F} {A' : ι → F}
  (h : ∀ i ∈ u, HasDerivAt (A i) (A' i) x) : HasDerivAt (fun y => ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x
```

相关任务　[M125](任务卡/M125.md)、[M137](任务卡/M137.md)、[M139](任务卡/M139.md)、[M509](任务卡/M509.md)、[M515](任务卡/M515.md)、[M545](任务卡/M545.md)、[M562](任务卡/M562.md)、[M717](任务卡/M717.md)、[M862](任务卡/M862.md)

<a id="decl-087"></a>
## `HasDerivAt.mul`

`import Mathlib.Analysis.Calculus.Deriv.Mul`

```text
HasDerivAt.mul.{u, u_3} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {x : 𝕜} {𝔸 : Type u_3} [NormedRing 𝔸]
  [NormedAlgebra 𝕜 𝔸] {c d : 𝕜 → 𝔸} {c' d' : 𝔸} (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) :
  HasDerivAt (c * d) (c' * d x + c x * d') x
```

相关任务　[M125](任务卡/M125.md)、[M205](任务卡/M205.md)、[M206](任务卡/M206.md)、[M406](任务卡/M406.md)、[M407](任务卡/M407.md)、[M449](任务卡/M449.md)、[M451](任务卡/M451.md)、[M452](任务卡/M452.md)、[M457](任务卡/M457.md)、[M458](任务卡/M458.md)、[M524](任务卡/M524.md)、[M546](任务卡/M546.md)、[M562](任务卡/M562.md)、[M812](任务卡/M812.md)、[M826](任务卡/M826.md)

<a id="decl-088"></a>
## `HasDerivAt.pow`

`import Mathlib.Analysis.Calculus.Deriv.Pow`

```text
HasDerivAt.pow.{u_1, u_2} {𝕜 : Type u_1} {𝔸 : Type u_2} [NontriviallyNormedField 𝕜] [NormedCommRing 𝔸]
  [NormedAlgebra 𝕜 𝔸] {f : 𝕜 → 𝔸} {f' : 𝔸} {x : 𝕜} (h : HasDerivAt f f' x) (n : ℕ) :
  HasDerivAt (f ^ n) (↑n * f x ^ (n - 1) * f') x
```

相关任务　[M171](任务卡/M171.md)、[M404](任务卡/M404.md)、[M416](任务卡/M416.md)、[M424](任务卡/M424.md)、[M428](任务卡/M428.md)、[M450](任务卡/M450.md)、[M705](任务卡/M705.md)、[M821](任务卡/M821.md)、[M825](任务卡/M825.md)、[M830](任务卡/M830.md)

<a id="decl-089"></a>
## `HasDerivAt.sub`

`import Mathlib.Analysis.Calculus.Deriv.Add`

```text
HasDerivAt.sub.{u, v} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f g : 𝕜 → F} {f' g' : F} {x : 𝕜} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) : HasDerivAt (f - g) (f' - g') x
```

相关任务　[M228](任务卡/M228.md)、[M516](任务卡/M516.md)

<a id="decl-090"></a>
## `HasDerivAt.unique`

`import Mathlib.Analysis.Calculus.Deriv.Basic`

```text
HasDerivAt.unique.{u, v} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : 𝕜 → F} {f₀' f₁' : F} {x : 𝕜} (h₀ : HasDerivAt f f₀' x) (h₁ : HasDerivAt f f₁' x) : f₀' = f₁'
```

相关任务　[M171](任务卡/M171.md)、[M706](任务卡/M706.md)、[M707](任务卡/M707.md)、[M709](任务卡/M709.md)、[M711](任务卡/M711.md)、[M713](任务卡/M713.md)、[M714](任务卡/M714.md)、[M716](任务卡/M716.md)、[M732](任务卡/M732.md)、[M733](任务卡/M733.md)

<a id="decl-091"></a>
## `HasFDerivAt.comp`

`import Mathlib.Analysis.Calculus.FDeriv.Comp`

```text
HasFDerivAt.comp.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type u_4} [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {f : E → F} {f' : E →L[𝕜] F} (x : E) {g : F → G} {g' : F →L[𝕜] G} (hg : HasFDerivAt g g' (f x))
  (hf : HasFDerivAt f f' x) : HasFDerivAt (g ∘ f) (g' ∘SL f') x
```

相关任务　[M325](任务卡/M325.md)

<a id="decl-092"></a>
## `HasSum.add`

`import Mathlib.Topology.Algebra.InfiniteSum.Basic`

```text
HasSum.add.{u_1, u_2} {α : Type u_1} {β : Type u_2} [AddCommMonoid α] [TopologicalSpace α] {f g : β → α} {a b : α}
  {L : SummationFilter β} [ContinuousAdd α] (hf : HasSum f a L) (hg : HasSum g b L) :
  HasSum (fun b => f b + g b) (a + b) L
```

相关任务　[M402](任务卡/M402.md)、[M707](任务卡/M707.md)、[M712](任务卡/M712.md)、[M721](任务卡/M721.md)、[M732](任务卡/M732.md)

<a id="decl-093"></a>
## `HasSum.mul_left`

`import Mathlib.Topology.Algebra.InfiniteSum.Ring`

```text
HasSum.mul_left.{u_1, u_3} {ι : Type u_1} {α : Type u_3} {L : SummationFilter ι} [NonUnitalNonAssocSemiring α]
  [TopologicalSpace α] [IsTopologicalSemiring α] {f : ι → α} {a₁ : α} (a₂ : α) (h : HasSum f a₁ L) :
  HasSum (fun i => a₂ * f i) (a₂ * a₁) L
```

相关任务　[M401](任务卡/M401.md)、[M402](任务卡/M402.md)、[M410](任务卡/M410.md)、[M707](任务卡/M707.md)

<a id="decl-094"></a>
## `HasSum.sub`

`import Mathlib.Topology.Algebra.InfiniteSum.Group`

```text
HasSum.sub.{u_1, u_2} {α : Type u_1} {β : Type u_2} {L : SummationFilter β} [AddCommGroup α] [TopologicalSpace α]
  [IsTopologicalAddGroup α] {f g : β → α} {a₁ a₂ : α} (hf : HasSum f a₁ L) (hg : HasSum g a₂ L) :
  HasSum (fun b => f b - g b) (a₁ - a₂) L
```

相关任务　[M402](任务卡/M402.md)、[M410](任务卡/M410.md)

<a id="decl-095"></a>
## `Int.emod_add_mul_ediv`

随 Lean 默认环境提供。

```text
Int.emod_add_mul_ediv (a b : ℤ) : a % b + b * (a / b) = a
```

相关任务　[M881](任务卡/M881.md)

<a id="decl-096"></a>
## `Int.emod_nonneg`

随 Lean 默认环境提供。

```text
Int.emod_nonneg (a : ℤ) {b : ℤ} : b ≠ 0 → 0 ≤ a % b
```

相关任务　[M881](任务卡/M881.md)

<a id="decl-097"></a>
## `Int.floor_le`

`import Mathlib.Algebra.Order.Floor.Defs`

```text
Int.floor_le.{u_1} {α : Type u_1} [Ring α] [LinearOrder α] [FloorRing α] (a : α) : ↑⌊a⌋ ≤ a
```

相关任务　[M341](任务卡/M341.md)、[M342](任务卡/M342.md)

<a id="decl-098"></a>
## `Int.le_ceil`

`import Mathlib.Algebra.Order.Floor.Defs`

```text
Int.le_ceil.{u_1} {α : Type u_1} [Ring α] [LinearOrder α] [FloorRing α] (a : α) : a ≤ ↑⌈a⌉
```

相关任务　[M341](任务卡/M341.md)、[M342](任务卡/M342.md)

<a id="decl-099"></a>
## `IsClosed.inter`

`import Mathlib.Topology.Basic`

```text
IsClosed.inter.{u} {X : Type u} {s₁ s₂ : Set X} [TopologicalSpace X] (h₁ : IsClosed s₁) (h₂ : IsClosed s₂) :
  IsClosed (s₁ ∩ s₂)
```

相关任务　[M506](任务卡/M506.md)

<a id="decl-100"></a>
## `IsClosed.mem_of_tendsto`

`import Mathlib.Topology.Neighborhoods`

```text
IsClosed.mem_of_tendsto.{u, u_1} {X : Type u} [TopologicalSpace X] {α : Type u_1} {x : X} {s : Set X} {f : α → X}
  {b : Filter α} [b.NeBot] (hs : IsClosed s) (hf : Filter.Tendsto f b (nhds x)) (h : ∀ᶠ (x : α) in b, f x ∈ s) : x ∈ s
```

相关任务　[M507](任务卡/M507.md)

<a id="decl-101"></a>
## `IsCompact.elim_finite_subcover`

`import Mathlib.Topology.Compactness.Compact`

```text
IsCompact.elim_finite_subcover.{u, v} {X : Type u} [TopologicalSpace X] {s : Set X} {ι : Type v} (hs : IsCompact s)
  (U : ι → Set X) (hUo : ∀ (i : ι), IsOpen (U i)) (hsU : s ⊆ ⋃ i, U i) : ∃ t, s ⊆ ⋃ i ∈ t, U i
```

相关任务　[M207](任务卡/M207.md)、[M622](任务卡/M622.md)

<a id="decl-102"></a>
## `IsCompact.exists_isMaxOn`

`import Mathlib.Topology.Order.Compact`

```text
IsCompact.exists_isMaxOn.{u_2, u_3} {α : Type u_2} {β : Type u_3} [LinearOrder α] [TopologicalSpace α]
  [TopologicalSpace β] [ClosedIciTopology α] {s : Set β} (hs : IsCompact s) (ne_s : s.Nonempty) {f : β → α}
  (hf : ContinuousOn f s) : ∃ x ∈ s, IsMaxOn f s x
```

相关任务　[M208](任务卡/M208.md)、[M217](任务卡/M217.md)、[M221](任务卡/M221.md)、[M222](任务卡/M222.md)

<a id="decl-103"></a>
## `IsCompact.exists_isMinOn`

`import Mathlib.Topology.Order.Compact`

```text
IsCompact.exists_isMinOn.{u_2, u_3} {α : Type u_2} {β : Type u_3} [LinearOrder α] [TopologicalSpace α]
  [TopologicalSpace β] [ClosedIicTopology α] {s : Set β} (hs : IsCompact s) (ne_s : s.Nonempty) {f : β → α}
  (hf : ContinuousOn f s) : ∃ x ∈ s, IsMinOn f s x
```

相关任务　[M133](任务卡/M133.md)、[M144](任务卡/M144.md)、[M151](任务卡/M151.md)、[M203](任务卡/M203.md)、[M216](任务卡/M216.md)、[M221](任务卡/M221.md)、[M504](任务卡/M504.md)、[M509](任务卡/M509.md)、[M512](任务卡/M512.md)、[M526](任务卡/M526.md)、[M566](任务卡/M566.md)、[M569](任务卡/M569.md)、[M624](任务卡/M624.md)、[M629](任务卡/M629.md)、[M635](任务卡/M635.md)、[M819](任务卡/M819.md)、[M830](任务卡/M830.md)

<a id="decl-104"></a>
## `IsCompact.image`

`import Mathlib.Topology.Compactness.Compact`

```text
IsCompact.image.{u, v} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {f : X → Y}
  (hs : IsCompact s) (hf : Continuous f) : IsCompact (f '' s)
```

相关任务　[M227](任务卡/M227.md)、[M310](任务卡/M310.md)、[M325](任务卡/M325.md)

<a id="decl-105"></a>
## `IsCompact.inter_right`

`import Mathlib.Topology.Compactness.Compact`

```text
IsCompact.inter_right.{u} {X : Type u} [TopologicalSpace X] {s t : Set X} (hs : IsCompact s) (ht : IsClosed t) :
  IsCompact (s ∩ t)
```

相关任务　[M227](任务卡/M227.md)

<a id="decl-106"></a>
## `IsCompact.isClosed`

`import Mathlib.Topology.Separation.Hausdorff`

```text
IsCompact.isClosed.{u_1} {X : Type u_1} [TopologicalSpace X] [T2Space X] {s : Set X} (hs : IsCompact s) : IsClosed s
```

相关任务　[M310](任务卡/M310.md)、[M507](任务卡/M507.md)

<a id="decl-107"></a>
## `IsCompact.tendsto_subseq`

`import Mathlib.Topology.Sequences`

```text
IsCompact.tendsto_subseq.{u_1} {X : Type u_1} [TopologicalSpace X] [FirstCountableTopology X] {s : Set X} {x : ℕ → X}
  (hs : IsCompact s) (hx : ∀ (n : ℕ), x n ∈ s) :
  ∃ a ∈ s, ∃ φ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a)
```

相关任务　[M226](任务卡/M226.md)、[M501](任务卡/M501.md)、[M508](任务卡/M508.md)、[M514](任务卡/M514.md)、[M522](任务卡/M522.md)、[M526](任务卡/M526.md)、[M527](任务卡/M527.md)、[M528](任务卡/M528.md)、[M529](任务卡/M529.md)、[M537](任务卡/M537.md)、[M543](任务卡/M543.md)、[M552](任务卡/M552.md)、[M553](任务卡/M553.md)、[M555](任务卡/M555.md)、[M558](任务卡/M558.md)、[M563](任务卡/M563.md)、[M564](任务卡/M564.md)、[M566](任务卡/M566.md)、[M567](任务卡/M567.md)、[M569](任务卡/M569.md)、[M571](任务卡/M571.md)、[M573](任务卡/M573.md)、[M574](任务卡/M574.md)、[M575](任务卡/M575.md)、[M582](任务卡/M582.md)、[M584](任务卡/M584.md)、[M609](任务卡/M609.md)、[M815](任务卡/M815.md)、[M819](任务卡/M819.md)

<a id="decl-108"></a>
## `IsLocalMin.hasDerivAt_eq_zero`

`import Mathlib.Analysis.Calculus.LocalExtr.Basic`

```text
IsLocalMin.hasDerivAt_eq_zero {f : ℝ → ℝ} {f' a : ℝ} (h : IsLocalMin f a) (hf : HasDerivAt f f' a) : f' = 0
```

相关任务　[M126](任务卡/M126.md)、[M717](任务卡/M717.md)

<a id="decl-109"></a>
## `IsOpen.inter`

`import Mathlib.Topology.Defs.Basic`

```text
IsOpen.inter.{u} {X : Type u} [TopologicalSpace X] {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∩ t)
```

相关任务　[M505](任务卡/M505.md)、[M506](任务卡/M506.md)、[M851](任务卡/M851.md)

<a id="decl-110"></a>
## `LinearIndependent.comp`

`import Mathlib.LinearAlgebra.LinearIndependent.Defs`

```text
LinearIndependent.comp.{u', u_1, u_2, u_4} {ι : Type u'} {ι' : Type u_1} {R : Type u_2} {M : Type u_4} {v : ι → M}
  [Semiring R] [AddCommMonoid M] [Module R M] (h : LinearIndependent R v) (f : ι' → ι) (hf : Function.Injective f) :
  LinearIndependent R (v ∘ f)
```

相关任务　[M503](任务卡/M503.md)、[M530](任务卡/M530.md)

<a id="decl-111"></a>
## `LinearIndependent.fintype_card_le_finrank`

`import Mathlib.LinearAlgebra.Dimension.Finite`

```text
LinearIndependent.fintype_card_le_finrank.{u, v, u_1} {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M]
  [Module R M] [StrongRankCondition R] [Module.Finite R M] {ι : Type u_1} [Fintype ι] {b : ι → M}
  (h : LinearIndependent R b) : Fintype.card ι ≤ Module.finrank R M
```

相关任务　[M855](任务卡/M855.md)、[M857](任务卡/M857.md)

<a id="decl-112"></a>
## `LinearIndependent.map'`

`import Mathlib.LinearAlgebra.LinearIndependent.Basic`

```text
LinearIndependent.map'.{u', u_2, u_4, u_5} {ι : Type u'} {R : Type u_2} {M : Type u_4} {M' : Type u_5} {v : ι → M}
  [Ring R] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M'] (hv : LinearIndependent R v) (f : M →ₗ[R] M')
  (hf_inj : f.ker = ⊥) : LinearIndependent R (⇑f ∘ v)
```

相关任务　[M304](任务卡/M304.md)

<a id="decl-113"></a>
## `LinearIndependent.of_comp`

`import Mathlib.LinearAlgebra.LinearIndependent.Defs`

```text
LinearIndependent.of_comp.{u', u_2, u_4, u_5} {ι : Type u'} {R : Type u_2} {M : Type u_4} {M' : Type u_5} {v : ι → M}
  [Semiring R] [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M'] (f : M →ₗ[R] M')
  (hfv : LinearIndependent R (⇑f ∘ v)) : LinearIndependent R v
```

相关任务　[M634](任务卡/M634.md)

<a id="decl-114"></a>
## `LinearIsometryEquiv.inner_map_map`

`import Mathlib.Analysis.InnerProductSpace.LinearMap`

```text
LinearIsometryEquiv.inner_map_map.{u_1, u_2, u_4} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [SeminormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] {E' : Type u_4} [SeminormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] (f : E ≃ₗᵢ[𝕜] E')
  (x y : E) : inner 𝕜 (f x) (f y) = inner 𝕜 x y
```

相关任务　[M101](任务卡/M101.md)

<a id="decl-115"></a>
## `LinearIsometryEquiv.norm_map`

`import Mathlib.Analysis.Normed.Operator.LinearIsometry`

```text
LinearIsometryEquiv.norm_map.{u_1, u_2, u_4, u_5} {R : Type u_1} {R₂ : Type u_2} {E : Type u_4} {E₂ : Type u_5}
  [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] (e : E ≃ₛₗᵢ[σ₁₂] E₂) (x : E) :
  ‖e x‖ = ‖x‖
```

相关任务　[M104](任务卡/M104.md)、[M501](任务卡/M501.md)

<a id="decl-116"></a>
## `LinearIsometryEquiv.refl`

`import Mathlib.Analysis.Normed.Operator.LinearIsometry`

```text
LinearIsometryEquiv.refl.{u_1, u_4} (R : Type u_1) (E : Type u_4) [Semiring R] [SeminormedAddCommGroup E] [Module R E] :
  E ≃ₗᵢ[R] E
```

相关任务　[M519](任务卡/M519.md)

<a id="decl-117"></a>
## `LinearMap.IsSymmetric`

`import Mathlib.Analysis.InnerProductSpace.Symmetric`

```text
LinearMap.IsSymmetric.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [SeminormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] (T : E →ₗ[𝕜] E) : Prop
```

相关任务　[M219](任务卡/M219.md)

<a id="decl-118"></a>
## `LinearMap.det_comp`

`import Mathlib.LinearAlgebra.Determinant`

```text
LinearMap.det_comp.{u_2, u_5} {M : Type u_2} [AddCommGroup M] {A : Type u_5} [CommRing A] [Module A M]
  (f g : M →ₗ[A] M) : LinearMap.det (f ∘ₗ g) = LinearMap.det f * LinearMap.det g
```

相关任务　[M316](任务卡/M316.md)、[M461](任务卡/M461.md)、[M462](任务卡/M462.md)、[M463](任务卡/M463.md)、[M465](任务卡/M465.md)

<a id="decl-119"></a>
## `LinearMap.finrank_le_finrank_of_injective`

`import Mathlib.LinearAlgebra.Dimension.StrongRankCondition`

```text
LinearMap.finrank_le_finrank_of_injective.{u, v, u_2} {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M]
  [Module R M] [StrongRankCondition R] {M' : Type u_2} [AddCommMonoid M'] [Module R M'] [Module.Finite R M']
  {f : M →ₗ[R] M'} (hf : Function.Injective ⇑f) : Module.finrank R M ≤ Module.finrank R M'
```

相关任务　[M222](任务卡/M222.md)、[M864](任务卡/M864.md)

<a id="decl-120"></a>
## `LinearMap.finrank_range_add_finrank_ker`

`import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`

```text
LinearMap.finrank_range_add_finrank_ker.{u, v, v'} {K : Type u} {V : Type v} [Ring K] [HasRankNullity.{v, u} K]
  [StrongRankCondition K] [AddCommGroup V] [Module K V] {V₂ : Type v'} [AddCommGroup V₂] [Module K V₂]
  [Module.Finite K V] (f : V →ₗ[K] V₂) : Module.finrank K ↥f.range + Module.finrank K ↥f.ker = Module.finrank K V
```

相关任务　[M138](任务卡/M138.md)、[M148](任务卡/M148.md)、[M304](任务卡/M304.md)、[M311](任务卡/M311.md)、[M322](任务卡/M322.md)、[M534](任务卡/M534.md)、[M562](任务卡/M562.md)、[M572](任务卡/M572.md)、[M580](任务卡/M580.md)、[M852](任务卡/M852.md)、[M857](任务卡/M857.md)、[M859](任务卡/M859.md)、[M860](任务卡/M860.md)、[M863](任务卡/M863.md)、[M864](任务卡/M864.md)、[M865](任务卡/M865.md)、[M866](任务卡/M866.md)

<a id="decl-121"></a>
## `LinearMap.ker`

`import Mathlib.Algebra.Module.Submodule.Ker`

```text
LinearMap.ker.{u_1, u_2, u_5, u_6} {R : Type u_1} {R₂ : Type u_2} {M : Type u_5} {M₂ : Type u_6} [Semiring R]
  [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {τ₁₂ : R →+* R₂} (f : M →ₛₗ[τ₁₂] M₂) :
  Submodule R M
```

相关任务　[M148](任务卡/M148.md)

<a id="decl-122"></a>
## `LinearMap.ker_eq_bot`

`import Mathlib.Algebra.Module.Submodule.Ker`

```text
LinearMap.ker_eq_bot.{u_1, u_2, u_5, u_6} {R : Type u_1} {R₂ : Type u_2} {M : Type u_5} {M₂ : Type u_6} [Ring R]
  [Ring R₂] [AddCommGroup M] [AddCommGroup M₂] [Module R M] [Module R₂ M₂] {τ₁₂ : R →+* R₂} {f : M →ₛₗ[τ₁₂] M₂} :
  f.ker = ⊥ ↔ Function.Injective ⇑f
```

相关任务　[M129](任务卡/M129.md)、[M130](任务卡/M130.md)、[M141](任务卡/M141.md)、[M504](任务卡/M504.md)、[M513](任务卡/M513.md)

<a id="decl-123"></a>
## `LinearMap.mem_range`

`import Mathlib.Algebra.Module.Submodule.Range`

```text
LinearMap.mem_range.{u_1, u_2, u_5, u_6} {R : Type u_1} {R₂ : Type u_2} {M : Type u_5} {M₂ : Type u_6} [Semiring R]
  [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {τ₁₂ : R →+* R₂}
  [RingHomSurjective τ₁₂] {f : M →ₛₗ[τ₁₂] M₂} {x : M₂} : x ∈ f.range ↔ ∃ y, f y = x
```

相关任务　[M852](任务卡/M852.md)、[M854](任务卡/M854.md)

<a id="decl-124"></a>
## `LipschitzWith.dimH_image_le`

`import Mathlib.Topology.MetricSpace.HausdorffDimension`

```text
LipschitzWith.dimH_image_le.{u_2, u_3} {X : Type u_2} {Y : Type u_3} [EMetricSpace X] [EMetricSpace Y] {K : NNReal}
  {f : X → Y} (h : LipschitzWith K f) (s : Set X) : dimH (f '' s) ≤ dimH s
```

相关任务　[M103](任务卡/M103.md)、[M107](任务卡/M107.md)、[M111](任务卡/M111.md)、[M112](任务卡/M112.md)

<a id="decl-125"></a>
## `Matrix.adjugate_mul`

`import Mathlib.LinearAlgebra.Matrix.Adjugate`

```text
Matrix.adjugate_mul.{v, w} {n : Type v} {α : Type w} [DecidableEq n] [Fintype n] [CommRing α] (A : Matrix n n α) :
  A.adjugate * A = A.det • 1
```

相关任务　[M147](任务卡/M147.md)

<a id="decl-126"></a>
## `Matrix.det_apply`

`import Mathlib.LinearAlgebra.Matrix.Determinant.Basic`

```text
Matrix.det_apply.{v, u_2} {n : Type u_2} [DecidableEq n] [Fintype n] {R : Type v} [CommRing R] (M : Matrix n n R) :
  M.det = ∑ σ, Equiv.Perm.sign σ • ∏ i, M (σ i) i
```

相关任务　[M337](任务卡/M337.md)

<a id="decl-127"></a>
## `Matrix.det_mul`

`import Mathlib.LinearAlgebra.Matrix.Determinant.Basic`

```text
Matrix.det_mul.{v, u_2} {n : Type u_2} [DecidableEq n] [Fintype n] {R : Type v} [CommRing R] (M N : Matrix n n R) :
  (M * N).det = M.det * N.det
```

相关任务　[M131](任务卡/M131.md)、[M531](任务卡/M531.md)

<a id="decl-128"></a>
## `Matrix.det_transpose`

`import Mathlib.LinearAlgebra.Matrix.Determinant.Basic`

```text
Matrix.det_transpose.{v, u_2} {n : Type u_2} [DecidableEq n] [Fintype n] {R : Type v} [CommRing R] (M : Matrix n n R) :
  M.transpose.det = M.det
```

相关任务　[M131](任务卡/M131.md)、[M863](任务卡/M863.md)

<a id="decl-129"></a>
## `Matrix.det_vandermonde`

`import Mathlib.LinearAlgebra.Vandermonde`

```text
Matrix.det_vandermonde.{u_1} {R : Type u_1} [CommRing R] {n : ℕ} (v : Fin n → R) :
  (Matrix.vandermonde v).det = ∏ i, ∏ j > i, (v j - v i)
```

相关任务　[M502](任务卡/M502.md)

<a id="decl-130"></a>
## `Matrix.mulVec`

`import Mathlib.Data.Matrix.Mul`

```text
Matrix.mulVec.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} [NonUnitalNonAssocSemiring α] [Fintype n]
  (M : Matrix m n α) (v : n → α) : m → α
```

相关任务　[M127](任务卡/M127.md)、[M141](任务卡/M141.md)

<a id="decl-131"></a>
## `Matrix.mul_adjugate`

`import Mathlib.LinearAlgebra.Matrix.Adjugate`

```text
Matrix.mul_adjugate.{v, w} {n : Type v} {α : Type w} [DecidableEq n] [Fintype n] [CommRing α] (A : Matrix n n α) :
  A * A.adjugate = A.det • 1
```

相关任务　[M147](任务卡/M147.md)

<a id="decl-132"></a>
## `Matrix.mul_apply`

`import Mathlib.Data.Matrix.Mul`

```text
Matrix.mul_apply.{v, u_1, u_2, u_3} {l : Type u_1} {m : Type u_2} {n : Type u_3} {α : Type v} [Fintype m] [Mul α]
  [AddCommMonoid α] {M : Matrix l m α} {N : Matrix m n α} {i : l} {k : n} : (M * N) i k = ∑ j, M i j * N j k
```

相关任务　[M127](任务卡/M127.md)、[M128](任务卡/M128.md)、[M133](任务卡/M133.md)、[M134](任务卡/M134.md)、[M135](任务卡/M135.md)、[M141](任务卡/M141.md)、[M147](任务卡/M147.md)、[M301](任务卡/M301.md)、[M302](任务卡/M302.md)、[M322](任务卡/M322.md)、[M338](任务卡/M338.md)、[M352](任务卡/M352.md)、[M355](任务卡/M355.md)、[M461](任务卡/M461.md)、[M542](任务卡/M542.md)、[M559](任务卡/M559.md)、[M874](任务卡/M874.md)、[M875](任务卡/M875.md)

<a id="decl-133"></a>
## `Matrix.trace_mul_comm`

`import Mathlib.LinearAlgebra.Matrix.Trace`

```text
Matrix.trace_mul_comm.{u_2, u_3, u_6} {m : Type u_2} {n : Type u_3} {R : Type u_6} [Fintype m] [Fintype n]
  [AddCommMonoid R] [CommMagma R] (A : Matrix m n R) (B : Matrix n m R) : (A * B).trace = (B * A).trace
```

相关任务　[M135](任务卡/M135.md)

<a id="decl-134"></a>
## `MeasureTheory.integral_add`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_add.{u_1, u_5} {α : Type u_1} {G : Type u_5} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {f g : α → G} (hf : MeasureTheory.Integrable f μ)
  (hg : MeasureTheory.Integrable g μ) : ∫ (a : α), f a + g a ∂μ = ∫ (a : α), f a ∂μ + ∫ (a : α), g a ∂μ
```

相关任务　[M220](任务卡/M220.md)

<a id="decl-135"></a>
## `MeasureTheory.integral_add_measure`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_add_measure.{u_1, u_5} {α : Type u_1} {G : Type u_5} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : MeasurableSpace α} {μ ν : MeasureTheory.Measure α} {f : α → G} (hμ : MeasureTheory.Integrable f μ)
  (hν : MeasureTheory.Integrable f ν) : ∫ (x : α), f x ∂(μ + ν) = ∫ (x : α), f x ∂μ + ∫ (x : α), f x ∂ν
```

相关任务　[M619](任务卡/M619.md)

<a id="decl-136"></a>
## `MeasureTheory.integral_const_mul`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_const_mul.{u_1, u_6} {α : Type u_1} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α}
  {L : Type u_6} [RCLike L] (r : L) (f : α → L) : ∫ (a : α), r * f a ∂μ = r * ∫ (a : α), f a ∂μ
```

相关任务　[M228](任务卡/M228.md)、[M403](任务卡/M403.md)

<a id="decl-137"></a>
## `MeasureTheory.integral_dirac`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_dirac.{u_1, u_2} {α : Type u_1} {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [hE : CompleteSpace E] [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → E) (a : α) :
  ∫ (x : α), f x ∂MeasureTheory.Measure.dirac a = f a
```

相关任务　[M565](任务卡/M565.md)、[M619](任务卡/M619.md)、[M626](任务卡/M626.md)

<a id="decl-138"></a>
## `MeasureTheory.integral_finsetSum`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_finsetSum.{u_1, u_5, u_6} {α : Type u_1} {G : Type u_5} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {ι : Type u_6} (s : Finset ι) {f : ι → α → G}
  (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) : ∫ (a : α), ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ (a : α), f i a ∂μ
```

相关任务　[M206](任务卡/M206.md)、[M210](任务卡/M210.md)、[M217](任务卡/M217.md)、[M222](任务卡/M222.md)、[M225](任务卡/M225.md)、[M403](任务卡/M403.md)、[M415](任务卡/M415.md)、[M829](任务卡/M829.md)

<a id="decl-139"></a>
## `MeasureTheory.integral_finset_sum_measure`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_finset_sum_measure.{u_1, u_5, u_6} {α : Type u_1} {G : Type u_5} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {ι : Type u_6} {m : MeasurableSpace α} {f : α → G} {μ : ι → MeasureTheory.Measure α} {s : Finset ι}
  (hf : ∀ i ∈ s, MeasureTheory.Integrable f (μ i)) : ∫ (a : α), f a ∂∑ i ∈ s, μ i = ∑ i ∈ s, ∫ (a : α), f a ∂μ i
```

相关任务　[M213](任务卡/M213.md)

<a id="decl-140"></a>
## `MeasureTheory.integral_map`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_map.{u_1, u_5, u_6} {α : Type u_1} {G : Type u_5} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {β : Type u_6} [MeasurableSpace β] {φ : α → β}
  (hφ : AEMeasurable φ μ) {f : β → G} (hfm : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.Measure.map φ μ)) :
  ∫ (y : β), f y ∂MeasureTheory.Measure.map φ μ = ∫ (x : α), f (φ x) ∂μ
```

相关任务　[M200](任务卡/M200.md)、[M201](任务卡/M201.md)、[M209](任务卡/M209.md)、[M217](任务卡/M217.md)

<a id="decl-141"></a>
## `MeasureTheory.integral_mono_ae`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_mono_ae.{u_1, u_2} {α : Type u_1} {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [ClosedIciTopology E] {f g : α → E} (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ)
  (h : f ≤ᵐ[μ] g) : ∫ (x : α), f x ∂μ ≤ ∫ (x : α), g x ∂μ
```

相关任务　[M221](任务卡/M221.md)、[M223](任务卡/M223.md)、[M561](任务卡/M561.md)、[M814](任务卡/M814.md)

<a id="decl-142"></a>
## `MeasureTheory.integral_nonneg`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_nonneg.{u_1, u_2} {α : Type u_1} {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [ClosedIciTopology E] {f : α → E} (hf : 0 ≤ f) : 0 ≤ ∫ (x : α), f x ∂μ
```

相关任务　[M456](任务卡/M456.md)

<a id="decl-143"></a>
## `MeasureTheory.integral_nonneg_of_ae`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_nonneg_of_ae.{u_1, u_2} {α : Type u_1} {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [ClosedIciTopology E] {f : α → E} (hf : 0 ≤ᵐ[μ] f) : 0 ≤ ∫ (x : α), f x ∂μ
```

相关任务　[M207](任务卡/M207.md)、[M220](任务卡/M220.md)、[M225](任务卡/M225.md)

<a id="decl-144"></a>
## `MeasureTheory.integral_pos_iff_support_of_nonneg_ae`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_pos_iff_support_of_nonneg_ae.{u_1} {α : Type u_1} {m : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f) (hfi : MeasureTheory.Integrable f μ) :
  0 < ∫ (x : α), f x ∂μ ↔ 0 < μ (Function.support f)
```

相关任务　[M202](任务卡/M202.md)、[M807](任务卡/M807.md)

<a id="decl-145"></a>
## `MeasureTheory.integral_sub`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.integral_sub.{u_1, u_5} {α : Type u_1} {G : Type u_5} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {f g : α → G} (hf : MeasureTheory.Integrable f μ)
  (hg : MeasureTheory.Integrable g μ) : ∫ (a : α), f a - g a ∂μ = ∫ (a : α), f a ∂μ - ∫ (a : α), g a ∂μ
```

相关任务　[M228](任务卡/M228.md)、[M829](任务卡/M829.md)

<a id="decl-146"></a>
## `MeasureTheory.lintegral_finset_sum`

`import Mathlib.MeasureTheory.Integral.Lebesgue.Add`

```text
MeasureTheory.lintegral_finset_sum.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} (s : Finset β) {f : β → α → ENNReal} (hf : ∀ b ∈ s, Measurable (f b)) :
  ∫⁻ (a : α), ∑ b ∈ s, f b a ∂μ = ∑ b ∈ s, ∫⁻ (a : α), f b a ∂μ
```

相关任务　[M203](任务卡/M203.md)

<a id="decl-147"></a>
## `MeasureTheory.lintegral_iSup`

`import Mathlib.MeasureTheory.Integral.Lebesgue.Add`

```text
MeasureTheory.lintegral_iSup.{u_1} {α : Type u_1} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α}
  {f : ℕ → α → ENNReal} (hf : ∀ (n : ℕ), Measurable (f n)) (h_mono : Monotone f) :
  ∫⁻ (a : α), ⨆ n, f n a ∂μ = ⨆ n, ∫⁻ (a : α), f n a ∂μ
```

相关任务　[M204](任务卡/M204.md)

<a id="decl-148"></a>
## `MeasureTheory.measure_iUnion_null`

`import Mathlib.MeasureTheory.OuterMeasure.Basic`

```text
MeasureTheory.measure_iUnion_null.{u_1, u_3, u_4} {α : Type u_1} {F : Type u_3} [FunLike F (Set α) ENNReal]
  [MeasureTheory.OuterMeasureClass F α] {μ : F} {ι : Sort u_4} [Countable ι] {s : ι → Set α} :
  (∀ (i : ι), μ (s i) = 0) → μ (⋃ i, s i) = 0
```

相关任务　[M224](任务卡/M224.md)

<a id="decl-149"></a>
## `MeasureTheory.norm_integral_le_integral_norm`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.norm_integral_le_integral_norm.{u_1, u_5} {α : Type u_1} {G : Type u_5} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} (f : α → G) :
  ‖∫ (a : α), f a ∂μ‖ ≤ ∫ (a : α), ‖f a‖ ∂μ
```

相关任务　[M561](任务卡/M561.md)

<a id="decl-150"></a>
## `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`

`import Mathlib.MeasureTheory.Integral.Bochner.Basic`

```text
MeasureTheory.ofReal_integral_eq_lintegral_ofReal.{u_1} {α : Type u_1} {m : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {f : α → ℝ} (hfi : MeasureTheory.Integrable f μ) (f_nn : 0 ≤ᵐ[μ] f) :
  ENNReal.ofReal (∫ (x : α), f x ∂μ) = ∫⁻ (x : α), ENNReal.ofReal (f x) ∂μ
```

相关任务　[M203](任务卡/M203.md)

<a id="decl-151"></a>
## `Metric.mem_nhds_iff`

`import Mathlib.Topology.MetricSpace.Pseudo.Defs`

```text
Metric.mem_nhds_iff.{u} {α : Type u} [PseudoMetricSpace α] {x : α} {s : Set α} :
  s ∈ nhds x ↔ ∃ ε > 0, Metric.ball x ε ⊆ s
```

相关任务　[M110](任务卡/M110.md)、[M815](任务卡/M815.md)、[M819](任务卡/M819.md)

<a id="decl-152"></a>
## `Module.finrank_prod`

`import Mathlib.LinearAlgebra.Dimension.Constructions`

```text
Module.finrank_prod.{u, v, v'} {R : Type u} {M : Type v} {M' : Type v'} [Semiring R] [AddCommMonoid M]
  [AddCommMonoid M'] [Module R M] [Module R M'] [StrongRankCondition R] [Module.Free R M] [Module.Free R M']
  [Module.Finite R M] [Module.Finite R M'] : Module.finrank R (M × M') = Module.finrank R M + Module.finrank R M'
```

相关任务　[M130](任务卡/M130.md)

<a id="decl-153"></a>
## `Nat.ceil_le`

`import Mathlib.Algebra.Order.Floor.Defs`

```text
Nat.ceil_le.{u_1} {α : Type u_1} [Semiring α] [PartialOrder α] [FloorSemiring α] {a : α} {n : ℕ} : ⌈a⌉₊ ≤ n ↔ a ≤ ↑n
```

相关任务　[M860](任务卡/M860.md)

<a id="decl-154"></a>
## `Nat.choose_le_pow`

`import Mathlib.Data.Nat.Choose.Bounds`

```text
Nat.choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k
```

相关任务　[M633](任务卡/M633.md)

<a id="decl-155"></a>
## `Nat.choose_succ_succ`

`import Mathlib.Data.Nat.Choose.Basic`

```text
Nat.choose_succ_succ (n k : ℕ) : n.succ.choose k.succ = n.choose k + n.choose k.succ
```

相关任务　[M200](任务卡/M200.md)

<a id="decl-156"></a>
## `Nat.choose_two_right`

`import Mathlib.Data.Nat.Choose.Basic`

```text
Nat.choose_two_right (n : ℕ) : n.choose 2 = n * (n - 1) / 2
```

相关任务　[M626](任务卡/M626.md)

<a id="decl-157"></a>
## `Nat.exists_prime_and_dvd`

`import Mathlib.Data.Nat.Prime.Defs`

```text
Nat.exists_prime_and_dvd {n : ℕ} (hn : n ≠ 1) : ∃ p, Nat.Prime p ∧ p ∣ n
```

相关任务　[M629](任务卡/M629.md)

<a id="decl-158"></a>
## `Nat.factorial_pos`

`import Mathlib.Data.Nat.Factorial.Basic`

```text
Nat.factorial_pos (n : ℕ) : 0 < n.factorial
```

相关任务　[M413](任务卡/M413.md)、[M415](任务卡/M415.md)

<a id="decl-159"></a>
## `Nat.factorial_succ`

`import Mathlib.Data.Nat.Factorial.Basic`

```text
Nat.factorial_succ (n : ℕ) : (n + 1).factorial = (n + 1) * n.factorial
```

相关任务　[M401](任务卡/M401.md)、[M561](任务卡/M561.md)、[M883](任务卡/M883.md)

<a id="decl-160"></a>
## `Nat.find_min`

`import Mathlib.Data.Nat.Find`

```text
Nat.find_min {p : ℕ → Prop} [DecidablePred p] (H : ∃ n, p n) {m : ℕ} : m < Nat.find H → ¬p m
```

相关任务　[M159](任务卡/M159.md)、[M884](任务卡/M884.md)

<a id="decl-161"></a>
## `Nat.find_spec`

`import Mathlib.Data.Nat.Find`

```text
Nat.find_spec {p : ℕ → Prop} [DecidablePred p] (H : ∃ n, p n) : p (Nat.find H)
```

相关任务　[M159](任务卡/M159.md)、[M884](任务卡/M884.md)

<a id="decl-162"></a>
## `Nat.strong_induction_on`

`import Mathlib.Data.Nat.Init`

```text
Nat.strong_induction_on {p : ℕ → Prop} (n : ℕ) (h : ∀ (n : ℕ), (∀ m < n, p m) → p n) : p n
```

相关任务　[M162](任务卡/M162.md)、[M723](任务卡/M723.md)、[M853](任务卡/M853.md)

<a id="decl-163"></a>
## `Nat.sub_eq_zero_of_le`

随 Lean 默认环境提供。

```text
Nat.sub_eq_zero_of_le {n m : ℕ} (h : n ≤ m) : n - m = 0
```

相关任务　[M876](任务卡/M876.md)

<a id="decl-164"></a>
## `Nat.twoStepInduction`

`import Mathlib.Data.Nat.Init`

```text
Nat.twoStepInduction.{u_1} {motive : ℕ → Sort u_1} (zero : motive 0) (one : motive 1)
  (more : (n : ℕ) → motive n → motive (n + 1) → motive (n + 2)) (a : ℕ) : motive a
```

相关任务　[M601](任务卡/M601.md)、[M869](任务卡/M869.md)、[M870](任务卡/M870.md)

<a id="decl-165"></a>
## `Or.elim`

随 Lean 默认环境提供。

```text
Or.elim {a b c : Prop} (h : a ∨ b) (left : a → c) (right : b → c) : c
```

相关任务　[M158](任务卡/M158.md)、[M159](任务卡/M159.md)、[M169](任务卡/M169.md)、[M186](任务卡/M186.md)、[M188](任务卡/M188.md)、[M466](任务卡/M466.md)、[M885](任务卡/M885.md)

<a id="decl-166"></a>
## `Or.inl`

随 Lean 默认环境提供。

```text
Or.inl {a b : Prop} (h : a) : a ∨ b
```

相关任务　[M620](任务卡/M620.md)、[M627](任务卡/M627.md)

<a id="decl-167"></a>
## `Polynomial.card_roots'`

`import Mathlib.Algebra.Polynomial.Roots`

```text
Polynomial.card_roots'.{u} {R : Type u} [CommRing R] [IsDomain R] (p : Polynomial R) : p.roots.card ≤ p.natDegree
```

相关任务　[M308](任务卡/M308.md)

<a id="decl-168"></a>
## `Polynomial.coeff_mul`

`import Mathlib.Algebra.Polynomial.Coeff`

```text
Polynomial.coeff_mul.{u} {R : Type u} [Semiring R] (p q : Polynomial R) (n : ℕ) :
  (p * q).coeff n = ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * q.coeff x.2
```

相关任务　[M329](任务卡/M329.md)

<a id="decl-169"></a>
## `Polynomial.derivative_mul`

`import Mathlib.Algebra.Polynomial.Derivative`

```text
Polynomial.derivative_mul.{u} {R : Type u} [Semiring R] {f g : Polynomial R} :
  Polynomial.derivative (f * g) = Polynomial.derivative f * g + f * Polynomial.derivative g
```

相关任务　[M329](任务卡/M329.md)、[M330](任务卡/M330.md)

<a id="decl-170"></a>
## `Polynomial.ext`

`import Mathlib.Algebra.Polynomial.Basic`

```text
Polynomial.ext.{u} {R : Type u} [Semiring R] {p q : Polynomial R} : (∀ (n : ℕ), p.coeff n = q.coeff n) → p = q
```

相关任务　[M873](任务卡/M873.md)

<a id="decl-171"></a>
## `Real.abs_cos_le_one`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.abs_cos_le_one (x : ℝ) : |Real.cos x| ≤ 1
```

相关任务　[M432](任务卡/M432.md)

<a id="decl-172"></a>
## `Real.add_one_le_exp`

`import Mathlib.Analysis.Complex.Exponential`

```text
Real.add_one_le_exp (x : ℝ) : x + 1 ≤ Real.exp x
```

相关任务　[M510](任务卡/M510.md)、[M558](任务卡/M558.md)、[M624](任务卡/M624.md)、[M870](任务卡/M870.md)

<a id="decl-173"></a>
## `Real.continuousAt_rpow_const`

`import Mathlib.Analysis.SpecialFunctions.Pow.Continuity`

```text
Real.continuousAt_rpow_const (x q : ℝ) (h : x ≠ 0 ∨ 0 ≤ q) : ContinuousAt (fun x => x ^ q) x
```

相关任务　[M200](任务卡/M200.md)

<a id="decl-174"></a>
## `Real.cos_add`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.cos_add (x y : ℝ) : Real.cos (x + y) = Real.cos x * Real.cos y - Real.sin x * Real.sin y
```

相关任务　[M175](任务卡/M175.md)、[M182](任务卡/M182.md)、[M422](任务卡/M422.md)、[M443](任务卡/M443.md)、[M444](任务卡/M444.md)、[M517](任务卡/M517.md)、[M522](任务卡/M522.md)、[M531](任务卡/M531.md)、[M535](任务卡/M535.md)、[M550](任务卡/M550.md)、[M577](任务卡/M577.md)、[M610](任务卡/M610.md)、[M611](任务卡/M611.md)、[M615](任务卡/M615.md)、[M712](任务卡/M712.md)、[M729](任务卡/M729.md)、[M804](任务卡/M804.md)、[M811](任务卡/M811.md)、[M817](任务卡/M817.md)、[M818](任务卡/M818.md)

<a id="decl-175"></a>
## `Real.cos_arccos`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse`

```text
Real.cos_arccos {x : ℝ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) : Real.cos (Real.arccos x) = x
```

相关任务　[M149](任务卡/M149.md)、[M154](任务卡/M154.md)、[M157](任务卡/M157.md)、[M170](任务卡/M170.md)、[M173](任务卡/M173.md)、[M174](任务卡/M174.md)、[M175](任务卡/M175.md)、[M176](任务卡/M176.md)、[M178](任务卡/M178.md)、[M180](任务卡/M180.md)、[M538](任务卡/M538.md)、[M611](任务卡/M611.md)、[M720](任务卡/M720.md)、[M727](任务卡/M727.md)

<a id="decl-176"></a>
## `Real.cos_le_one`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.cos_le_one (x : ℝ) : Real.cos x ≤ 1
```

相关任务　[M332](任务卡/M332.md)、[M348](任务卡/M348.md)、[M435](任务卡/M435.md)、[M442](任务卡/M442.md)、[M445](任务卡/M445.md)、[M631](任务卡/M631.md)

<a id="decl-177"></a>
## `Real.cos_neg`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.cos_neg (x : ℝ) : Real.cos (-x) = Real.cos x
```

相关任务　[M578](任务卡/M578.md)、[M814](任务卡/M814.md)、[M820](任务卡/M820.md)

<a id="decl-178"></a>
## `Real.cos_pi`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

```text
Real.cos_pi : Real.cos Real.pi = -1
```

相关任务　[M105](任务卡/M105.md)、[M617](任务卡/M617.md)、[M629](任务卡/M629.md)

<a id="decl-179"></a>
## `Real.cos_pi_div_four`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

```text
Real.cos_pi_div_four : Real.cos (Real.pi / 4) = √2 / 2
```

相关任务　[M178](任务卡/M178.md)、[M447](任务卡/M447.md)、[M589](任务卡/M589.md)

<a id="decl-180"></a>
## `Real.cos_pi_div_three`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

```text
Real.cos_pi_div_three : Real.cos (Real.pi / 3) = 1 / 2
```

相关任务　[M181](任务卡/M181.md)、[M190](任务卡/M190.md)、[M318](任务卡/M318.md)、[M405](任务卡/M405.md)、[M436](任务卡/M436.md)、[M441](任务卡/M441.md)

<a id="decl-181"></a>
## `Real.cos_pi_div_two`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

```text
Real.cos_pi_div_two : Real.cos (Real.pi / 2) = 0
```

相关任务　[M439](任务卡/M439.md)、[M563](任务卡/M563.md)、[M708](任务卡/M708.md)

<a id="decl-182"></a>
## `Real.cos_pos_of_mem_Ioo`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

```text
Real.cos_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < Real.cos x
```

相关任务　[M721](任务卡/M721.md)

<a id="decl-183"></a>
## `Real.cos_sq_add_sin_sq`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.cos_sq_add_sin_sq (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1
```

相关任务　[M722](任务卡/M722.md)

<a id="decl-184"></a>
## `Real.cos_sub`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.cos_sub (x y : ℝ) : Real.cos (x - y) = Real.cos x * Real.cos y + Real.sin x * Real.sin y
```

相关任务　[M149](任务卡/M149.md)、[M174](任务卡/M174.md)、[M175](任务卡/M175.md)、[M176](任务卡/M176.md)、[M178](任务卡/M178.md)、[M182](任务卡/M182.md)、[M190](任务卡/M190.md)、[M332](任务卡/M332.md)、[M346](任务卡/M346.md)、[M348](任务卡/M348.md)、[M405](任务卡/M405.md)、[M411](任务卡/M411.md)、[M434](任务卡/M434.md)、[M437](任务卡/M437.md)、[M440](任务卡/M440.md)、[M441](任务卡/M441.md)、[M442](任务卡/M442.md)、[M447](任务卡/M447.md)、[M460](任务卡/M460.md)、[M589](任务卡/M589.md)、[M615](任务卡/M615.md)、[M625](任务卡/M625.md)、[M720](任务卡/M720.md)、[M827](任务卡/M827.md)、[M828](任务卡/M828.md)

<a id="decl-185"></a>
## `Real.cos_three_mul`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.cos_three_mul (x : ℝ) : Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x
```

相关任务　[M170](任务卡/M170.md)、[M178](任务卡/M178.md)、[M181](任务卡/M181.md)、[M433](任务卡/M433.md)

<a id="decl-186"></a>
## `Real.cos_two_mul`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.cos_two_mul (x : ℝ) : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1
```

相关任务　[M157](任务卡/M157.md)、[M170](任务卡/M170.md)、[M313](任务卡/M313.md)、[M314](任务卡/M314.md)、[M344](任务卡/M344.md)、[M422](任务卡/M422.md)、[M433](任务卡/M433.md)、[M445](任务卡/M445.md)、[M463](任务卡/M463.md)、[M623](任务卡/M623.md)

<a id="decl-187"></a>
## `Real.cos_zero`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.cos_zero : Real.cos 0 = 1
```

相关任务　[M802](任务卡/M802.md)

<a id="decl-188"></a>
## `Real.exp_add`

`import Mathlib.Analysis.Complex.Exponential`

```text
Real.exp_add (x y : ℝ) : Real.exp (x + y) = Real.exp x * Real.exp y
```

相关任务　[M209](任务卡/M209.md)、[M214](任务卡/M214.md)、[M224](任务卡/M224.md)、[M401](任务卡/M401.md)、[M415](任务卡/M415.md)、[M431](任务卡/M431.md)、[M458](任务卡/M458.md)、[M511](任务卡/M511.md)、[M521](任务卡/M521.md)、[M532](任务卡/M532.md)、[M533](任务卡/M533.md)、[M539](任务卡/M539.md)、[M540](任务卡/M540.md)、[M544](任务卡/M544.md)、[M552](任务卡/M552.md)、[M554](任务卡/M554.md)、[M567](任务卡/M567.md)、[M584](任务卡/M584.md)、[M619](任务卡/M619.md)、[M622](任务卡/M622.md)、[M624](任务卡/M624.md)、[M702](任务卡/M702.md)、[M829](任务卡/M829.md)、[M883](任务卡/M883.md)

<a id="decl-189"></a>
## `Real.exp_le_exp`

`import Mathlib.Analysis.Complex.Exponential`

```text
Real.exp_le_exp {x y : ℝ} : Real.exp x ≤ Real.exp y ↔ x ≤ y
```

相关任务　[M545](任务卡/M545.md)、[M628](任务卡/M628.md)

<a id="decl-190"></a>
## `Real.exp_le_one_iff`

`import Mathlib.Analysis.Complex.Exponential`

```text
Real.exp_le_one_iff {x : ℝ} : Real.exp x ≤ 1 ↔ x ≤ 0
```

相关任务　[M635](任务卡/M635.md)

<a id="decl-191"></a>
## `Real.exp_log`

`import Mathlib.Analysis.SpecialFunctions.Log.Basic`

```text
Real.exp_log {x : ℝ} (hx : 0 < x) : Real.exp (Real.log x) = x
```

相关任务　[M201](任务卡/M201.md)、[M509](任务卡/M509.md)、[M537](任务卡/M537.md)、[M538](任务卡/M538.md)、[M558](任务卡/M558.md)、[M581](任务卡/M581.md)、[M609](任务卡/M609.md)、[M636](任务卡/M636.md)

<a id="decl-192"></a>
## `Real.exp_lt_exp`

`import Mathlib.Analysis.Complex.Exponential`

```text
Real.exp_lt_exp {x y : ℝ} : Real.exp x < Real.exp y ↔ x < y
```

相关任务　[M502](任务卡/M502.md)、[M556](任务卡/M556.md)、[M609](任务卡/M609.md)

<a id="decl-193"></a>
## `Real.exp_neg`

`import Mathlib.Analysis.Complex.Exponential`

```text
Real.exp_neg (x : ℝ) : Real.exp (-x) = (Real.exp x)⁻¹
```

相关任务　[M510](任务卡/M510.md)、[M616](任务卡/M616.md)、[M621](任务卡/M621.md)、[M702](任务卡/M702.md)、[M806](任务卡/M806.md)

<a id="decl-194"></a>
## `Real.exp_pos`

`import Mathlib.Analysis.Complex.Exponential`

```text
Real.exp_pos (x : ℝ) : 0 < Real.exp x
```

相关任务　[M204](任务卡/M204.md)、[M223](任务卡/M223.md)、[M401](任务卡/M401.md)、[M407](任务卡/M407.md)、[M415](任务卡/M415.md)、[M433](任务卡/M433.md)、[M434](任务卡/M434.md)、[M444](任务卡/M444.md)、[M446](任务卡/M446.md)、[M459](任务卡/M459.md)、[M521](任务卡/M521.md)、[M523](任务卡/M523.md)、[M524](任务卡/M524.md)、[M529](任务卡/M529.md)、[M532](任务卡/M532.md)、[M533](任务卡/M533.md)、[M535](任务卡/M535.md)、[M536](任务卡/M536.md)、[M541](任务卡/M541.md)、[M544](任务卡/M544.md)、[M545](任务卡/M545.md)、[M546](任务卡/M546.md)、[M547](任务卡/M547.md)、[M549](任务卡/M549.md)、[M553](任务卡/M553.md)、[M554](任务卡/M554.md)、[M560](任务卡/M560.md)、[M616](任务卡/M616.md)、[M622](任务卡/M622.md)、[M628](任务卡/M628.md)、[M632](任务卡/M632.md)、[M820](任务卡/M820.md)

<a id="decl-195"></a>
## `Real.exp_sub`

`import Mathlib.Analysis.Complex.Exponential`

```text
Real.exp_sub (x y : ℝ) : Real.exp (x - y) = Real.exp x / Real.exp y
```

相关任务　[M521](任务卡/M521.md)、[M523](任务卡/M523.md)、[M524](任务卡/M524.md)、[M536](任务卡/M536.md)、[M547](任务卡/M547.md)、[M626](任务卡/M626.md)、[M807](任务卡/M807.md)

<a id="decl-196"></a>
## `Real.hasDerivAt_log`

`import Mathlib.Analysis.SpecialFunctions.Log.Deriv`

```text
Real.hasDerivAt_log {x : ℝ} (hx : x ≠ 0) : HasDerivAt Real.log x⁻¹ x
```

相关任务　[M614](任务卡/M614.md)

<a id="decl-197"></a>
## `Real.hasDerivAt_sin`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv`

```text
Real.hasDerivAt_sin (x : ℝ) : HasDerivAt Real.sin (Real.cos x) x
```

相关任务　[M711](任务卡/M711.md)

<a id="decl-198"></a>
## `Real.log_mul`

`import Mathlib.Analysis.SpecialFunctions.Log.Basic`

```text
Real.log_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : Real.log (x * y) = Real.log x + Real.log y
```

相关任务　[M592](任务卡/M592.md)、[M593](任务卡/M593.md)

<a id="decl-199"></a>
## `Real.log_pos`

`import Mathlib.Analysis.SpecialFunctions.Log.Basic`

```text
Real.log_pos {x : ℝ} (hx : 1 < x) : 0 < Real.log x
```

相关任务　[M537](任务卡/M537.md)、[M558](任务卡/M558.md)、[M560](任务卡/M560.md)

<a id="decl-200"></a>
## `Real.log_pow`

`import Mathlib.Analysis.SpecialFunctions.Log.Basic`

```text
Real.log_pow (x : ℝ) (n : ℕ) : Real.log (x ^ n) = ↑n * Real.log x
```

相关任务　[M593](任务卡/M593.md)

<a id="decl-201"></a>
## `Real.mul_rpow`

`import Mathlib.Analysis.SpecialFunctions.Pow.Real`

```text
Real.mul_rpow {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (x * y) ^ z = x ^ z * y ^ z
```

相关任务　[M594](任务卡/M594.md)

<a id="decl-202"></a>
## `Real.pi_pos`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

```text
Real.pi_pos : 0 < Real.pi
```

相关任务　[M183](任务卡/M183.md)、[M411](任务卡/M411.md)、[M436](任务卡/M436.md)、[M439](任务卡/M439.md)、[M443](任务卡/M443.md)、[M444](任务卡/M444.md)

<a id="decl-203"></a>
## `Real.rpow_add`

`import Mathlib.Analysis.SpecialFunctions.Pow.Real`

```text
Real.rpow_add {x : ℝ} (hx : 0 < x) (y z : ℝ) : x ^ (y + z) = x ^ y * x ^ z
```

相关任务　[M581](任务卡/M581.md)

<a id="decl-204"></a>
## `Real.rpow_mul`

`import Mathlib.Analysis.SpecialFunctions.Pow.Real`

```text
Real.rpow_mul {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) : x ^ (y * z) = (x ^ y) ^ z
```

相关任务　[M430](任务卡/M430.md)、[M431](任务卡/M431.md)、[M594](任务卡/M594.md)

<a id="decl-205"></a>
## `Real.rpow_natCast`

`import Mathlib.Analysis.SpecialFunctions.Pow.Real`

```text
Real.rpow_natCast (x : ℝ) (n : ℕ) : x ^ ↑n = x ^ n
```

相关任务　[M430](任务卡/M430.md)

<a id="decl-206"></a>
## `Real.rpow_nonneg`

`import Mathlib.Analysis.SpecialFunctions.Pow.Real`

```text
Real.rpow_nonneg {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ x ^ y
```

相关任务　[M430](任务卡/M430.md)、[M431](任务卡/M431.md)

<a id="decl-207"></a>
## `Real.rpow_pos_of_pos`

`import Mathlib.Analysis.SpecialFunctions.Pow.Real`

```text
Real.rpow_pos_of_pos {x : ℝ} (hx : 0 < x) (y : ℝ) : 0 < x ^ y
```

相关任务　[M581](任务卡/M581.md)、[M582](任务卡/M582.md)、[M584](任务卡/M584.md)、[M592](任务卡/M592.md)、[M594](任务卡/M594.md)

<a id="decl-208"></a>
## `Real.sin_add`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.sin_add (x y : ℝ) : Real.sin (x + y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y
```

相关任务　[M443](任务卡/M443.md)、[M531](任务卡/M531.md)、[M535](任务卡/M535.md)、[M550](任务卡/M550.md)、[M611](任务卡/M611.md)、[M706](任务卡/M706.md)、[M720](任务卡/M720.md)、[M811](任务卡/M811.md)、[M818](任务卡/M818.md)

<a id="decl-209"></a>
## `Real.sin_arcsin`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse`

```text
Real.sin_arcsin {x : ℝ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) : Real.sin (Real.arcsin x) = x
```

相关任务　[M727](任务卡/M727.md)

<a id="decl-210"></a>
## `Real.sin_neg`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.sin_neg (x : ℝ) : Real.sin (-x) = -Real.sin x
```

相关任务　[M578](任务卡/M578.md)、[M729](任务卡/M729.md)、[M820](任务卡/M820.md)

<a id="decl-211"></a>
## `Real.sin_nonneg_of_nonneg_of_le_pi`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

```text
Real.sin_nonneg_of_nonneg_of_le_pi {x : ℝ} (h0x : 0 ≤ x) (hxp : x ≤ Real.pi) : 0 ≤ Real.sin x
```

相关任务　[M710](任务卡/M710.md)

<a id="decl-212"></a>
## `Real.sin_pi`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

```text
Real.sin_pi : Real.sin Real.pi = 0
```

相关任务　[M105](任务卡/M105.md)、[M617](任务卡/M617.md)、[M625](任务卡/M625.md)、[M858](任务卡/M858.md)

<a id="decl-213"></a>
## `Real.sin_pi_div_three`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

```text
Real.sin_pi_div_three : Real.sin (Real.pi / 3) = √3 / 2
```

相关任务　[M318](任务卡/M318.md)、[M436](任务卡/M436.md)

<a id="decl-214"></a>
## `Real.sin_pi_div_two`

`import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

```text
Real.sin_pi_div_two : Real.sin (Real.pi / 2) = 1
```

相关任务　[M439](任务卡/M439.md)、[M708](任务卡/M708.md)

<a id="decl-215"></a>
## `Real.sin_sq_add_cos_sq`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.sin_sq_add_cos_sq (x : ℝ) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1
```

相关任务　[M125](任务卡/M125.md)、[M130](任务卡/M130.md)、[M157](任务卡/M157.md)、[M170](任务卡/M170.md)、[M305](任务卡/M305.md)、[M332](任务卡/M332.md)、[M344](任务卡/M344.md)、[M422](任务卡/M422.md)、[M432](任务卡/M432.md)、[M437](任务卡/M437.md)、[M445](任务卡/M445.md)、[M453](任务卡/M453.md)、[M457](任务卡/M457.md)、[M577](任务卡/M577.md)、[M589](任务卡/M589.md)、[M805](任务卡/M805.md)

<a id="decl-216"></a>
## `Real.sin_sub`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.sin_sub (x y : ℝ) : Real.sin (x - y) = Real.sin x * Real.cos y - Real.cos x * Real.sin y
```

相关任务　[M149](任务卡/M149.md)、[M154](任务卡/M154.md)、[M176](任务卡/M176.md)、[M615](任务卡/M615.md)、[M706](任务卡/M706.md)、[M827](任务卡/M827.md)

<a id="decl-217"></a>
## `Real.sin_two_mul`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.sin_two_mul (x : ℝ) : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x
```

相关任务　[M171](任务卡/M171.md)、[M313](任务卡/M313.md)、[M463](任务卡/M463.md)、[M571](任务卡/M571.md)

<a id="decl-218"></a>
## `Real.sin_zero`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.sin_zero : Real.sin 0 = 0
```

相关任务　[M802](任务卡/M802.md)

<a id="decl-219"></a>
## `Real.sq_sqrt`

`import Mathlib.Analysis.Real.Sqrt`

```text
Real.sq_sqrt {x : ℝ} (h : 0 ≤ x) : √x ^ 2 = x
```

相关任务　[M170](任务卡/M170.md)、[M174](任务卡/M174.md)、[M178](任务卡/M178.md)、[M189](任务卡/M189.md)、[M190](任务卡/M190.md)、[M192](任务卡/M192.md)、[M301](任务卡/M301.md)、[M306](任务卡/M306.md)、[M315](任务卡/M315.md)、[M318](任务卡/M318.md)、[M319](任务卡/M319.md)、[M320](任务卡/M320.md)、[M326](任务卡/M326.md)、[M327](任务卡/M327.md)、[M328](任务卡/M328.md)、[M333](任务卡/M333.md)、[M336](任务卡/M336.md)、[M344](任务卡/M344.md)、[M346](任务卡/M346.md)、[M349](任务卡/M349.md)、[M350](任务卡/M350.md)、[M351](任务卡/M351.md)、[M353](任务卡/M353.md)、[M354](任务卡/M354.md)、[M355](任务卡/M355.md)、[M356](任务卡/M356.md)、[M405](任务卡/M405.md)、[M412](任务卡/M412.md)、[M416](任务卡/M416.md)、[M417](任务卡/M417.md)、[M419](任务卡/M419.md)、[M420](任务卡/M420.md)、[M421](任务卡/M421.md)、[M423](任务卡/M423.md)、[M425](任务卡/M425.md)、[M426](任务卡/M426.md)、[M428](任务卡/M428.md)、[M429](任务卡/M429.md)、[M449](任务卡/M449.md)、[M450](任务卡/M450.md)、[M451](任务卡/M451.md)、[M453](任务卡/M453.md)、[M454](任务卡/M454.md)、[M455](任务卡/M455.md)、[M456](任务卡/M456.md)、[M458](任务卡/M458.md)、[M459](任务卡/M459.md)、[M460](任务卡/M460.md)、[M517](任务卡/M517.md)、[M522](任务卡/M522.md)、[M525](任务卡/M525.md)、[M534](任务卡/M534.md)、[M535](任务卡/M535.md)、[M538](任务卡/M538.md)、[M540](任务卡/M540.md)、[M546](任务卡/M546.md)、[M551](任务卡/M551.md)、[M559](任务卡/M559.md)、[M571](任务卡/M571.md)、[M574](任务卡/M574.md)、[M575](任务卡/M575.md)、[M578](任务卡/M578.md)、[M580](任务卡/M580.md)、[M583](任务卡/M583.md)、[M589](任务卡/M589.md)、[M606](任务卡/M606.md)、[M610](任务卡/M610.md)、[M613](任务卡/M613.md)、[M615](任务卡/M615.md)、[M616](任务卡/M616.md)、[M630](任务卡/M630.md)、[M631](任务卡/M631.md)、[M634](任务卡/M634.md)、[M638](任务卡/M638.md)、[M701](任务卡/M701.md)、[M702](任务卡/M702.md)、[M705](任务卡/M705.md)、[M709](任务卡/M709.md)、[M713](任务卡/M713.md)、[M715](任务卡/M715.md)、[M719](任务卡/M719.md)、[M722](任务卡/M722.md)、[M727](任务卡/M727.md)、[M730](任务卡/M730.md)、[M731](任务卡/M731.md)、[M734](任务卡/M734.md)、[M801](任务卡/M801.md)、[M803](任务卡/M803.md)、[M804](任务卡/M804.md)、[M805](任务卡/M805.md)、[M806](任务卡/M806.md)、[M811](任务卡/M811.md)、[M813](任务卡/M813.md)、[M816](任务卡/M816.md)、[M817](任务卡/M817.md)、[M821](任务卡/M821.md)、[M825](任务卡/M825.md)、[M826](任务卡/M826.md)、[M827](任务卡/M827.md)、[M828](任务卡/M828.md)、[M855](任务卡/M855.md)、[M866](任务卡/M866.md)、[M868](任务卡/M868.md)、[M869](任务卡/M869.md)、[M870](任务卡/M870.md)、[M871](任务卡/M871.md)、[M874](任务卡/M874.md)、[M882](任务卡/M882.md)

<a id="decl-220"></a>
## `Real.sqrt_le_sqrt`

`import Mathlib.Analysis.Real.Sqrt`

```text
Real.sqrt_le_sqrt {x y : ℝ} (h : x ≤ y) : √x ≤ √y
```

相关任务　[M324](任务卡/M324.md)、[M341](任务卡/M341.md)、[M343](任务卡/M343.md)、[M409](任务卡/M409.md)、[M435](任务卡/M435.md)、[M438](任务卡/M438.md)、[M448](任务卡/M448.md)、[M454](任务卡/M454.md)、[M455](任务卡/M455.md)

<a id="decl-221"></a>
## `Real.sqrt_mul`

`import Mathlib.Analysis.Real.Sqrt`

```text
Real.sqrt_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : √(x * y) = √x * √y
```

相关任务　[M132](任务卡/M132.md)、[M349](任务卡/M349.md)、[M351](任务卡/M351.md)

<a id="decl-222"></a>
## `Real.sqrt_nonneg`

`import Mathlib.Analysis.Real.Sqrt`

```text
Real.sqrt_nonneg (x : ℝ) : 0 ≤ √x
```

相关任务　[M189](任务卡/M189.md)、[M190](任务卡/M190.md)、[M320](任务卡/M320.md)、[M350](任务卡/M350.md)、[M353](任务卡/M353.md)、[M420](任务卡/M420.md)、[M731](任务卡/M731.md)、[M882](任务卡/M882.md)

<a id="decl-223"></a>
## `Real.sqrt_pos_of_pos`

`import Mathlib.Analysis.Real.Sqrt`

```text
Real.sqrt_pos_of_pos {x : ℝ} : 0 < x → 0 < √x
```

相关任务　[M149](任务卡/M149.md)、[M155](任务卡/M155.md)、[M170](任务卡/M170.md)、[M174](任务卡/M174.md)、[M176](任务卡/M176.md)、[M520](任务卡/M520.md)、[M527](任务卡/M527.md)、[M573](任务卡/M573.md)、[M576](任务卡/M576.md)、[M583](任务卡/M583.md)、[M625](任务卡/M625.md)

<a id="decl-224"></a>
## `Real.sqrt_sq`

`import Mathlib.Analysis.Real.Sqrt`

```text
Real.sqrt_sq {x : ℝ} (h : 0 ≤ x) : √(x ^ 2) = x
```

相关任务　[M140](任务卡/M140.md)、[M729](任务卡/M729.md)

<a id="decl-225"></a>
## `Real.sqrt_sq_eq_abs`

`import Mathlib.Analysis.Real.Sqrt`

```text
Real.sqrt_sq_eq_abs (x : ℝ) : √(x ^ 2) = |x|
```

相关任务　[M132](任务卡/M132.md)、[M175](任务卡/M175.md)

<a id="decl-226"></a>
## `Real.tan_eq_sin_div_cos`

`import Mathlib.Analysis.Complex.Trigonometric`

```text
Real.tan_eq_sin_div_cos (x : ℝ) : Real.tan x = Real.sin x / Real.cos x
```

相关任务　[M173](任务卡/M173.md)、[M182](任务卡/M182.md)、[M721](任务卡/M721.md)

<a id="decl-227"></a>
## `Set.Finite.image`

`import Mathlib.Data.Set.Finite.Basic`

```text
Set.Finite.image.{u, v} {α : Type u} {β : Type v} {s : Set α} (f : α → β) (hs : s.Finite) : (f '' s).Finite
```

相关任务　[M212](任务卡/M212.md)

<a id="decl-228"></a>
## `Set.Finite.isCompact`

`import Mathlib.Topology.Compactness.Compact`

```text
Set.Finite.isCompact.{u} {X : Type u} [TopologicalSpace X] {s : Set X} (hs : s.Finite) : IsCompact s
```

相关任务　[M635](任务卡/M635.md)、[M866](任务卡/M866.md)

<a id="decl-229"></a>
## `Set.Finite.isCompact_convexHull`

`import Mathlib.Analysis.Convex.Topology`

```text
Set.Finite.isCompact_convexHull.{u_2, u_3} {E : Type u_2} (𝕜 : Type u_3) [Field 𝕜] [LinearOrder 𝕜]
  [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderClosedTopology 𝕜] [CompactIccSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] {s : Set E}
  (hs : s.Finite) : IsCompact ((convexHull 𝕜) s)
```

相关任务　[M207](任务卡/M207.md)

<a id="decl-230"></a>
## `Set.Finite.subset`

`import Mathlib.Data.Set.Finite.Basic`

```text
Set.Finite.subset.{u} {α : Type u} {s : Set α} (hs : s.Finite) {t : Set α} (ht : t ⊆ s) : t.Finite
```

相关任务　[M140](任务卡/M140.md)

<a id="decl-231"></a>
## `Set.Nonempty.ne_empty`

`import Mathlib.Data.Set.Basic`

```text
Set.Nonempty.ne_empty.{u} {α : Type u} {s : Set α} : s.Nonempty → s ≠ ∅
```

相关任务　[M867](任务卡/M867.md)

<a id="decl-232"></a>
## `Set.Subset.antisymm`

`import Mathlib.Data.Set.Basic`

```text
Set.Subset.antisymm.{u} {α : Type u} {a b : Set α} (h₁ : a ⊆ b) (h₂ : b ⊆ a) : a = b
```

相关任务　[M447](任务卡/M447.md)、[M462](任务卡/M462.md)、[M465](任务卡/M465.md)

<a id="decl-233"></a>
## `Set.Subset.trans`

`import Mathlib.Data.Set.Basic`

```text
Set.Subset.trans.{u} {α : Type u} {a b c : Set α} (ab : a ⊆ b) (bc : b ⊆ c) : a ⊆ c
```

相关任务　[M324](任务卡/M324.md)、[M341](任务卡/M341.md)、[M342](任务卡/M342.md)、[M627](任务卡/M627.md)

<a id="decl-234"></a>
## `Set.disjoint_left`

`import Mathlib.Data.Set.Disjoint`

```text
Set.disjoint_left.{u} {α : Type u} {s t : Set α} : Disjoint s t ↔ ∀ ⦃a : α⦄, a ∈ s → a ∉ t
```

相关任务　[M348](任务卡/M348.md)、[M735](任务卡/M735.md)、[M736](任务卡/M736.md)

<a id="decl-235"></a>
## `Set.eq_of_subset_of_ncard_le`

`import Mathlib.Data.Set.Card`

```text
Set.eq_of_subset_of_ncard_le.{u_1} {α : Type u_1} {s t : Set α} (h : s ⊆ t) (h' : t.ncard ≤ s.ncard)
  (ht : t.Finite := by toFinite_tac) : s = t
```

相关任务　[M110](任务卡/M110.md)、[M152](任务卡/M152.md)

<a id="decl-236"></a>
## `Set.exists_max_image`

`import Mathlib.Data.Set.Finite.Lemmas`

```text
Set.exists_max_image.{u, v} {α : Type u} {β : Type v} [LinearOrder β] (s : Set α) (f : α → β) (h1 : s.Finite) :
  s.Nonempty → ∃ a ∈ s, ∀ b ∈ s, f b ≤ f a
```

相关任务　[M704](任务卡/M704.md)

<a id="decl-237"></a>
## `Set.exists_min_image`

`import Mathlib.Data.Set.Finite.Lemmas`

```text
Set.exists_min_image.{u, v} {α : Type u} {β : Type v} [LinearOrder β] (s : Set α) (f : α → β) (h1 : s.Finite) :
  s.Nonempty → ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b
```

相关任务　[M606](任务卡/M606.md)、[M637](任务卡/M637.md)

<a id="decl-238"></a>
## `Set.ext`

`import Mathlib.Data.Set.Defs`

```text
Set.ext.{u} {α : Type u} {a b : Set α} (h : ∀ (x : α), x ∈ a ↔ x ∈ b) : a = b
```

相关任务　[M303](任务卡/M303.md)、[M333](任务卡/M333.md)、[M347](任务卡/M347.md)、[M462](任务卡/M462.md)、[M464](任务卡/M464.md)、[M708](任务卡/M708.md)、[M716](任务卡/M716.md)、[M724](任务卡/M724.md)、[M725](任务卡/M725.md)、[M736](任务卡/M736.md)、[M861](任务卡/M861.md)

<a id="decl-239"></a>
## `Set.finite_range`

`import Mathlib.Data.Set.Finite.Range`

```text
Set.finite_range.{u, w} {α : Type u} {ι : Sort w} (f : ι → α) [Finite ι] : (Set.range f).Finite
```

相关任务　[M461](任务卡/M461.md)

<a id="decl-240"></a>
## `Set.inter_subset_right`

`import Mathlib.Data.Set.Basic`

```text
Set.inter_subset_right.{u} {α : Type u} {s t : Set α} : s ∩ t ⊆ t
```

相关任务　[M113](任务卡/M113.md)

<a id="decl-241"></a>
## `Set.ncard_congr`

`import Mathlib.Data.Set.Card`

```text
Set.ncard_congr.{u_1, u_2} {α : Type u_1} {β : Type u_2} {s : Set α} {t : Set β} (f : (a : α) → a ∈ s → β)
  (h₁ : ∀ (a : α) (ha : a ∈ s), f a ha ∈ t) (h₂ : ∀ (a b : α) (ha : a ∈ s) (hb : b ∈ s), f a ha = f b hb → a = b)
  (h₃ : ∀ b ∈ t, ∃ a, ∃ (ha : a ∈ s), f a ha = b) : s.ncard = t.ncard
```

相关任务　[M104](任务卡/M104.md)、[M156](任务卡/M156.md)、[M160](任务卡/M160.md)、[M161](任务卡/M161.md)

<a id="decl-242"></a>
## `Set.ncard_image_of_injective`

`import Mathlib.Data.Set.Card`

```text
Set.ncard_image_of_injective.{u_1, u_2} {α : Type u_1} {β : Type u_2} {f : α → β} (s : Set α)
  (H : Function.Injective f) : (f '' s).ncard = s.ncard
```

相关任务　[M102](任务卡/M102.md)、[M105](任务卡/M105.md)、[M611](任务卡/M611.md)、[M618](任务卡/M618.md)

<a id="decl-243"></a>
## `Set.ncard_le_ncard`

`import Mathlib.Data.Set.Card`

```text
Set.ncard_le_ncard.{u_1} {α : Type u_1} {s t : Set α} (hst : s ⊆ t) (ht : t.Finite := by toFinite_tac) :
  s.ncard ≤ t.ncard
```

相关任务　[M140](任务卡/M140.md)、[M156](任务卡/M156.md)、[M162](任务卡/M162.md)、[M165](任务卡/M165.md)、[M166](任务卡/M166.md)、[M167](任务卡/M167.md)、[M168](任务卡/M168.md)、[M173](任务卡/M173.md)、[M607](任务卡/M607.md)

<a id="decl-244"></a>
## `Set.ncard_pair`

`import Mathlib.Data.Set.Card`

```text
Set.ncard_pair.{u_1} {α : Type u_1} {a b : α} (h : a ≠ b) : {a, b}.ncard = 2
```

相关任务　[M725](任务卡/M725.md)、[M736](任务卡/M736.md)

<a id="decl-245"></a>
## `Set.ncard_range_of_injective`

`import Mathlib.Data.Set.Card`

```text
Set.ncard_range_of_injective.{u_1, u_2} {α : Type u_1} {β : Type u_2} {f : α → β} (hf : Function.Injective f) :
  (Set.range f).ncard = Nat.card α
```

相关任务　[M156](任务卡/M156.md)、[M725](任务卡/M725.md)

<a id="decl-246"></a>
## `Sphere.assemble13`

`import SphereAssembly`

```text
Sphere.assemble13 (rows : Sphere.Theorem11) (mir : Sphere.Theorem12) (cand : Sphere.Candidates)
  (four : Sphere.NoFourPairs) (cs : Sphere.SingleMirrorGeometry) (geo : Sphere.EightGeometry)
  (ambient : dimH (Sphere.Shapes fun x => True) ≤ 13) : Sphere.Theorem13
```

相关任务　[M903](任务卡/M903.md)

<a id="decl-247"></a>
## `Sphere.chord_energy_eq`

`import SphereFinite`

```text
Sphere.chord_energy_eq {n : ℕ} (X : Sphere.Points n) (hx : Sphere.Configuration X) (f : ℝ → ℝ) :
  Sphere.Energy (Sphere.chord fun d => f (1 - d / 2)) X = Sphere.Energy (Sphere.dot f) X
```

相关任务　[M204](任务卡/M204.md)、[M211](任务卡/M211.md)、[M227](任务卡/M227.md)

<a id="decl-248"></a>
## `Sphere.dim_bounds`

`import SphereAssembly`

```text
Sphere.dim_bounds (rows : Sphere.Theorem11) (cl : Sphere.OnlyListed) :
  dimH (Sphere.R 7) = 11 ∧ 7 ≤ dimH (Sphere.R 8) ∧ dimH Sphere.R8nontrivial ≤ 7
```

相关任务　[M903](任务卡/M903.md)、[M904](任务卡/M904.md)

<a id="decl-249"></a>
## `Sphere.dim_nontrivial`

`import SphereAssembly`

```text
Sphere.dim_nontrivial (rows : Sphere.Theorem11) (cl : Sphere.OnlyListed) (geo : Sphere.EightGeometry) :
  dimH Sphere.R8nontrivial = 7
```

相关任务　[M904](任务卡/M904.md)

<a id="decl-250"></a>
## `Sphere.finite_sound`

`import SphereFinite`

```text
Sphere.finite_sound : Sphere.FiniteSound
```

相关任务　[M211](任务卡/M211.md)

<a id="decl-251"></a>
## `Sphere.shape_dist_le_iff`

`import SphereSpace`

```text
Sphere.shape_dist_le_iff {n : ℕ} (X Y : Sphere.Points n) {r : ℝ} (hr : 0 ≤ r) :
  dist (Sphere.shape X) (Sphere.shape Y) ≤ r ↔ ∃ Q σ, ∀ (i : Fin n), ‖X i - Q (Y (σ i))‖ ≤ r
```

相关任务　[M103](任务卡/M103.md)、[M107](任务卡/M107.md)、[M108](任务卡/M108.md)、[M109](任务卡/M109.md)、[M111](任务卡/M111.md)、[M112](任务卡/M112.md)

<a id="decl-252"></a>
## `Sphere.shape_eq_iff`

`import SphereSpace`

```text
Sphere.shape_eq_iff {n : ℕ} (X Y : Sphere.Points n) :
  Sphere.shape X = Sphere.shape Y ↔ ∃ Q σ, ∀ (i : Fin n), X i = Q (Y (σ i))
```

相关任务　[M101](任务卡/M101.md)、[M102](任务卡/M102.md)、[M106](任务卡/M106.md)、[M815](任务卡/M815.md)

<a id="decl-253"></a>
## `Sphere.shapes_mono`

`import SphereAssembly`

```text
Sphere.shapes_mono {n : ℕ} {P Q : Sphere.Points n → Prop}
  (h : ∀ (X : Sphere.Points n), Sphere.Configuration X → P X → Q X) : Sphere.Shapes P ⊆ Sphere.Shapes Q
```

相关任务　[M901](任务卡/M901.md)

<a id="decl-254"></a>
## `StrictMonoOn.injOn`

`import Mathlib.Order.Monotone.Basic`

```text
StrictMonoOn.injOn.{u, v} {α : Type u} {β : Type v} [LinearOrder α] [Preorder β] {f : α → β} {s : Set α}
  (hf : StrictMonoOn f s) : Set.InjOn f s
```

相关任务　[M181](任务卡/M181.md)、[M711](任务卡/M711.md)

<a id="decl-255"></a>
## `Submodule.Quotient.mk`

`import Mathlib.LinearAlgebra.Quotient.Defs`

```text
Submodule.Quotient.mk.{u_1, u_2} {R : Type u_1} {M : Type u_2} [Ring R] [AddCommGroup M] [Module R M]
  {p : Submodule R M} : M → M ⧸ p
```

相关任务　[M219](任务卡/M219.md)

<a id="decl-256"></a>
## `Submodule.finrank_add_finrank_orthogonal`

`import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional`

```text
Submodule.finrank_add_finrank_orthogonal.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (K : Submodule 𝕜 E) :
  Module.finrank 𝕜 ↥K + Module.finrank 𝕜 ↥Kᗮ = Module.finrank 𝕜 E
```

相关任务　[M101](任务卡/M101.md)、[M153](任务卡/M153.md)

<a id="decl-257"></a>
## `Submodule.finrank_le`

`import Mathlib.LinearAlgebra.Dimension.Constructions`

```text
Submodule.finrank_le.{u, v} {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]
  [StrongRankCondition R] [Module.Finite R M] (s : Submodule R M) : Module.finrank R ↥s ≤ Module.finrank R M
```

相关任务　[M148](任务卡/M148.md)

<a id="decl-258"></a>
## `Submodule.span_induction`

`import Mathlib.LinearAlgebra.Span.Defs`

```text
Submodule.span_induction.{u_1, u_2} {R : Type u_1} {M : Type u_2} [Semiring R] [AddCommMonoid M] [Module R M]
  {s : Set M} {p : (x : M) → x ∈ Submodule.span R s → Prop} (mem : ∀ (x : M) (h : x ∈ s), p x ⋯) (zero : p 0 ⋯)
  (add : ∀ (x y : M) (hx : x ∈ Submodule.span R s) (hy : y ∈ Submodule.span R s), p x hx → p y hy → p (x + y) ⋯)
  (smul : ∀ (a : R) (x : M) (hx : x ∈ Submodule.span R s), p x hx → p (a • x) ⋯) {x : M} (hx : x ∈ Submodule.span R s) :
  p x hx
```

相关任务　[M852](任务卡/M852.md)、[M853](任务卡/M853.md)、[M858](任务卡/M858.md)、[M863](任务卡/M863.md)

<a id="decl-259"></a>
## `Submodule.span_le`

`import Mathlib.LinearAlgebra.Span.Defs`

```text
Submodule.span_le.{u_1, u_2} {R : Type u_1} {M : Type u_2} [Semiring R] [AddCommMonoid M] [Module R M] {s : Set M}
  {p : Submodule R M} : Submodule.span R s ≤ p ↔ s ⊆ ↑p
```

相关任务　[M102](任务卡/M102.md)、[M129](任务卡/M129.md)、[M136](任务卡/M136.md)、[M865](任务卡/M865.md)

<a id="decl-260"></a>
## `Submodule.subset_span`

`import Mathlib.LinearAlgebra.Span.Defs`

```text
Submodule.subset_span.{u_1, u_2} {R : Type u_1} {M : Type u_2} [Semiring R] [AddCommMonoid M] [Module R M] {s : Set M} :
  s ⊆ ↑(Submodule.span R s)
```

相关任务　[M855](任务卡/M855.md)、[M865](任务卡/M865.md)

<a id="decl-261"></a>
## `abs_add_le`

`import Mathlib.Algebra.Order.Group.Unbundled.Abs`

```text
abs_add_le.{u_1} {α : Type u_1} [Lattice α] [AddCommGroup α] [AddLeftMono α] (a b : α) : |a + b| ≤ |a| + |b|
```

相关任务　[M432](任务卡/M432.md)

<a id="decl-262"></a>
## `abs_le`

`import Mathlib.Algebra.Order.Group.Abs`

```text
abs_le.{u_1} {G : Type u_1} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {a b : G} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b
```

相关任务　[M146](任务卡/M146.md)

<a id="decl-263"></a>
## `abs_mul`

`import Mathlib.Algebra.Order.Ring.Abs`

```text
abs_mul.{u_1} {α : Type u_1} [Ring α] [LinearOrder α] [IsOrderedRing α] (a b : α) : |a * b| = |a| * |b|
```

相关任务　[M323](任务卡/M323.md)、[M353](任务卡/M353.md)、[M429](任务卡/M429.md)

<a id="decl-264"></a>
## `abs_of_neg`

`import Mathlib.Algebra.Order.Group.Unbundled.Abs`

```text
abs_of_neg.{u_1} {α : Type u_1} [Lattice α] [AddGroup α] {a : α} [AddLeftMono α] (h : a < 0) : |a| = -a
```

相关任务　[M510](任务卡/M510.md)

<a id="decl-265"></a>
## `abs_of_nonneg`

`import Mathlib.Algebra.Order.Group.Unbundled.Abs`

```text
abs_of_nonneg.{u_1} {α : Type u_1} [Lattice α] [AddGroup α] {a : α} [AddLeftMono α] (h : 0 ≤ a) : |a| = a
```

相关任务　[M510](任务卡/M510.md)

<a id="decl-266"></a>
## `abs_real_inner_le_norm`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
abs_real_inner_le_norm.{u_3} {F : Type u_3} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (x y : F) :
  |inner ℝ x y| ≤ ‖x‖ * ‖y‖
```

相关任务　[M175](任务卡/M175.md)、[M809](任务卡/M809.md)、[M817](任务卡/M817.md)

<a id="decl-267"></a>
## `add_pow`

`import Mathlib.Data.Nat.Choose.Sum`

```text
add_pow.{u_1} {R : Type u_1} [CommSemiring R] (x y : R) (n : ℕ) :
  (x + y) ^ n = ∑ m ∈ Finset.range (n + 1), x ^ m * y ^ (n - m) * ↑(n.choose m)
```

相关任务　[M413](任务卡/M413.md)

<a id="decl-268"></a>
## `add_zero`

`import Mathlib.Algebra.Group.Monoid`

```text
add_zero.{u_2} {M : Type u_2} [AddZeroClass M] (a : M) : a + 0 = a
```

相关任务　[M718](任务卡/M718.md)

<a id="decl-269"></a>
## `csInf_singleton`

`import Mathlib.Order.ConditionallyCompletePartialOrder.Basic`

```text
csInf_singleton.{u_1} {α : Type u_1} [ConditionallyCompletePartialOrderInf α] (a : α) : sInf {a} = a
```

相关任务　[M517](任务卡/M517.md)、[M523](任务卡/M523.md)、[M536](任务卡/M536.md)

<a id="decl-270"></a>
## `csSup_le`

`import Mathlib.Order.ConditionallyCompleteLattice.Basic`

```text
csSup_le.{u_1} {α : Type u_1} [ConditionallyCompleteLattice α] {s : Set α} {a : α} (h₁ : s.Nonempty)
  (h₂ : ∀ b ∈ s, b ≤ a) : sSup s ≤ a
```

相关任务　[M518](任务卡/M518.md)、[M519](任务卡/M519.md)

<a id="decl-271"></a>
## `dimH_iUnion`

`import Mathlib.Topology.MetricSpace.HausdorffDimension`

```text
dimH_iUnion.{u_2, u_4} {X : Type u_2} [EMetricSpace X] {ι : Sort u_4} [Countable ι] (s : ι → Set X) :
  dimH (⋃ i, s i) = ⨆ i, dimH (s i)
```

相关任务　[M103](任务卡/M103.md)、[M107](任务卡/M107.md)、[M108](任务卡/M108.md)、[M109](任务卡/M109.md)

<a id="decl-272"></a>
## `dimH_mono`

`import Mathlib.Topology.MetricSpace.HausdorffDimension`

```text
dimH_mono.{u_2} {X : Type u_2} [EMetricSpace X] {s t : Set X} (h : s ⊆ t) : dimH s ≤ dimH t
```

相关任务　[M103](任务卡/M103.md)、[M106](任务卡/M106.md)、[M108](任务卡/M108.md)、[M109](任务卡/M109.md)、[M111](任务卡/M111.md)、[M112](任务卡/M112.md)、[M113](任务卡/M113.md)、[M505](任务卡/M505.md)、[M506](任务卡/M506.md)、[M901](任务卡/M901.md)

<a id="decl-273"></a>
## `dimH_singleton`

`import Mathlib.Topology.MetricSpace.HausdorffDimension`

```text
dimH_singleton.{u_2} {X : Type u_2} [EMetricSpace X] (x : X) : dimH {x} = 0
```

相关任务　[M106](任务卡/M106.md)

<a id="decl-274"></a>
## `dist_comm`

`import Mathlib.Topology.MetricSpace.Pseudo.Defs`

```text
dist_comm.{u} {α : Type u} [PseudoMetricSpace α] (x y : α) : dist x y = dist y x
```

相关任务　[M501](任务卡/M501.md)

<a id="decl-275"></a>
## `div_le_div_iff₀`

`import Mathlib.Algebra.Order.GroupWithZero.Basic`

```text
div_le_div_iff₀.{u_3} {G₀ : Type u_3} [CommGroupWithZero G₀] [PartialOrder G₀] [PosMulReflectLT G₀] {a b c d : G₀}
  (hb : 0 < b) (hd : 0 < d) : a / b ≤ c / d ↔ a * d ≤ c * b
```

相关任务　[M178](任务卡/M178.md)、[M182](任务卡/M182.md)、[M603](任务卡/M603.md)

<a id="decl-276"></a>
## `div_pos`

`import Mathlib.Algebra.Order.GroupWithZero.Basic`

```text
div_pos.{u_3} {G₀ : Type u_3} [GroupWithZero G₀] [PartialOrder G₀] [PosMulReflectLT G₀] {a b : G₀} (ha : 0 < a)
  (hb : 0 < b) : 0 < a / b
```

相关任务　[M157](任务卡/M157.md)、[M172](任务卡/M172.md)、[M540](任务卡/M540.md)

<a id="decl-277"></a>
## `exists_hasDerivAt_eq_zero`

`import Mathlib.Analysis.Calculus.LocalExtr.Rolle`

```text
exists_hasDerivAt_eq_zero {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hfc : ContinuousOn f (Set.Icc a b)) (hfI : f a = f b)
  (hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) : ∃ c ∈ Set.Ioo a b, f' c = 0
```

相关任务　[M205](任务卡/M205.md)

<a id="decl-278"></a>
## `fderiv_comp`

`import Mathlib.Analysis.Calculus.FDeriv.Comp`

```text
fderiv_comp.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type u_4} [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {f : E → F} (x : E) {g : F → G} (hg : DifferentiableAt 𝕜 g (f x)) (hf : DifferentiableAt 𝕜 f x) :
  fderiv 𝕜 (g ∘ f) x = fderiv 𝕜 g (f x) ∘SL fderiv 𝕜 f x
```

相关任务　[M504](任务卡/M504.md)、[M513](任务卡/M513.md)、[M515](任务卡/M515.md)

<a id="decl-279"></a>
## `hasDerivAt_integral_of_dominated_loc_of_deriv_le`

`import Mathlib.Analysis.Calculus.ParametricIntegral`

```text
hasDerivAt_integral_of_dominated_loc_of_deriv_le.{u_1, u_2, u_3} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {𝕜 : Type u_2} [RCLike 𝕜] {E : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] {bound : α → ℝ} {F : 𝕜 → α → E} {x₀ : 𝕜} {s : Set 𝕜} (hs : s ∈ nhds x₀)
  (hF_meas : ∀ᶠ (x : 𝕜) in nhds x₀, MeasureTheory.AEStronglyMeasurable (F x) μ)
  (hF_int : MeasureTheory.Integrable (F x₀) μ) {F' : 𝕜 → α → E}
  (hF'_meas : MeasureTheory.AEStronglyMeasurable (F' x₀) μ) (h_bound : ∀ᵐ (a : α) ∂μ, ∀ x ∈ s, ‖F' x a‖ ≤ bound a)
  (bound_integrable : MeasureTheory.Integrable bound μ)
  (h_diff : ∀ᵐ (a : α) ∂μ, ∀ x ∈ s, HasDerivAt (fun x => F x a) (F' x a) x) :
  MeasureTheory.Integrable (F' x₀) μ ∧ HasDerivAt (fun n => ∫ (a : α), F n a ∂μ) (∫ (a : α), F' x₀ a ∂μ) x₀
```

相关任务　[M202](任务卡/M202.md)、[M228](任务卡/M228.md)

<a id="decl-280"></a>
## `inner_add_left`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
inner_add_left.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (x y z : E) : inner 𝕜 (x + y) z = inner 𝕜 x z + inner 𝕜 y z
```

相关任务　[M132](任务卡/M132.md)、[M155](任务卡/M155.md)、[M191](任务卡/M191.md)、[M307](任务卡/M307.md)

<a id="decl-281"></a>
## `inner_add_right`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
inner_add_right.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (x y z : E) : inner 𝕜 x (y + z) = inner 𝕜 x y + inner 𝕜 x z
```

相关任务　[M192](任务卡/M192.md)、[M307](任务卡/M307.md)

<a id="decl-282"></a>
## `inner_sub_left`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
inner_sub_left.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (x y z : E) : inner 𝕜 (x - y) z = inner 𝕜 x z - inner 𝕜 y z
```

相关任务　[M143](任务卡/M143.md)、[M340](任务卡/M340.md)、[M343](任务卡/M343.md)、[M570](任务卡/M570.md)

<a id="decl-283"></a>
## `inner_sub_right`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
inner_sub_right.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (x y z : E) : inner 𝕜 x (y - z) = inner 𝕜 x y - inner 𝕜 x z
```

相关任务　[M191](任务卡/M191.md)、[M192](任务卡/M192.md)、[M340](任务卡/M340.md)

<a id="decl-284"></a>
## `inner_sum`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
inner_sum.{u_1, u_2, u_4} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {ι : Type u_4} (s : Finset ι) (f : ι → E) (x : E) : inner 𝕜 x (∑ i ∈ s, f i) = ∑ i ∈ s, inner 𝕜 x (f i)
```

相关任务　[M122](任务卡/M122.md)、[M142](任务卡/M142.md)、[M179](任务卡/M179.md)、[M180](任务卡/M180.md)

<a id="decl-285"></a>
## `intermediate_value_Icc`

`import Mathlib.Topology.Order.IntermediateValue`

```text
intermediate_value_Icc.{u, u_1} {α : Type u} [TopologicalSpace α] [ConditionallyCompleteLinearOrder α] [OrderTopology α]
  [DenselyOrdered α] {δ : Type u_1} [LinearOrder δ] [TopologicalSpace δ] [OrderClosedTopology δ] {a b : α} (hab : a ≤ b)
  {f : α → δ} (hf : ContinuousOn f (Set.Icc a b)) : Set.Icc (f a) (f b) ⊆ f '' Set.Icc a b
```

相关任务　[M223](任务卡/M223.md)、[M305](任务卡/M305.md)、[M416](任务卡/M416.md)、[M424](任务卡/M424.md)、[M446](任务卡/M446.md)、[M450](任务卡/M450.md)、[M517](任务卡/M517.md)、[M523](任务卡/M523.md)、[M528](任务卡/M528.md)、[M536](任务卡/M536.md)、[M538](任务卡/M538.md)、[M556](任务卡/M556.md)、[M560](任务卡/M560.md)、[M592](任务卡/M592.md)、[M617](任务卡/M617.md)、[M623](任务卡/M623.md)、[M808](任务卡/M808.md)

<a id="decl-286"></a>
## `inv_anti₀`

`import Mathlib.Algebra.Order.GroupWithZero.Basic`

```text
inv_anti₀.{u_3} {G₀ : Type u_3} [GroupWithZero G₀] [PartialOrder G₀] [PosMulReflectLT G₀] [MulPosReflectLT G₀]
  {a b : G₀} (hb : 0 < b) (hba : b ≤ a) : a⁻¹ ≤ b⁻¹
```

相关任务　[M882](任务卡/M882.md)

<a id="decl-287"></a>
## `isClosed_iInter`

`import Mathlib.Topology.Basic`

```text
isClosed_iInter.{u, v} {X : Type u} {ι : Sort v} [TopologicalSpace X] {f : ι → Set X} (h : ∀ (i : ι), IsClosed (f i)) :
  IsClosed (⋂ i, f i)
```

相关任务　[M216](任务卡/M216.md)

<a id="decl-288"></a>
## `isCompact_setOf_finiteMeasure_le_of_compactSpace`

`import Mathlib.MeasureTheory.Measure.Prokhorov`

```text
isCompact_setOf_finiteMeasure_le_of_compactSpace.{u_1} (E : Type u_1) [MeasurableSpace E] [TopologicalSpace E]
  [T2Space E] [BorelSpace E] [CompactSpace E] (C : NNReal) : IsCompact {μ | μ.mass ≤ C}
```

相关任务　[M200](任务卡/M200.md)

<a id="decl-289"></a>
## `isOpen_univ`

`import Mathlib.Topology.Defs.Basic`

```text
isOpen_univ.{u} {X : Type u} [TopologicalSpace X] : IsOpen Set.univ
```

相关任务　[M607](任务卡/M607.md)

<a id="decl-290"></a>
## `iteratedDeriv_succ`

`import Mathlib.Analysis.Calculus.IteratedDeriv.Defs`

```text
iteratedDeriv_succ.{u_1, u_2} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {n : ℕ} {f : 𝕜 → F} : iteratedDeriv (n + 1) f = deriv (iteratedDeriv n f)
```

相关任务　[M202](任务卡/M202.md)、[M205](任务卡/M205.md)、[M613](任务卡/M613.md)、[M614](任务卡/M614.md)

<a id="decl-291"></a>
## `iteratedFDeriv_zero_apply`

`import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries`

```text
iteratedFDeriv_zero_apply.{u, uE, uF} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} (m : Fin 0 → E) :
  (iteratedFDeriv 𝕜 0 f x) m = f x
```

相关任务　[M124](任务卡/M124.md)

<a id="decl-292"></a>
## `le_antisymm`

`import Mathlib.Order.Defs.PartialOrder`

```text
le_antisymm.{u_1} {α : Type u_1} [PartialOrder α] {a b : α} : a ≤ b → b ≤ a → a = b
```

相关任务　[M113](任务卡/M113.md)、[M356](任务卡/M356.md)、[M548](任务卡/M548.md)、[M557](任务卡/M557.md)、[M579](任务卡/M579.md)、[M593](任务卡/M593.md)、[M595](任务卡/M595.md)、[M607](任务卡/M607.md)、[M608](任务卡/M608.md)、[M638](任务卡/M638.md)

<a id="decl-293"></a>
## `le_csSup`

`import Mathlib.Order.ConditionallyCompleteLattice.Basic`

```text
le_csSup.{u_1} {α : Type u_1} [ConditionallyCompleteLattice α] {s : Set α} {a : α} (h₁ : BddAbove s) (h₂ : a ∈ s) :
  a ≤ sSup s
```

相关任务　[M518](任务卡/M518.md)、[M519](任务卡/M519.md)

<a id="decl-294"></a>
## `le_of_tendsto`

`import Mathlib.Topology.Order.OrderClosed`

```text
le_of_tendsto.{u, v} {α : Type u} {β : Type v} [TopologicalSpace α] [Preorder α] [ClosedIicTopology α] {f : β → α}
  {a b : α} {x : Filter β} [hx : x.NeBot] (lim : Filter.Tendsto f x (nhds a)) (h : ∀ᶠ (c : β) in x, f c ≤ b) : a ≤ b
```

相关任务　[M825](任务卡/M825.md)

<a id="decl-295"></a>
## `le_or_gt`

`import Mathlib.Order.Defs.LinearOrder`

```text
le_or_gt.{u_1} {α : Type u_1} [LinearOrder α] (a b : α) : a ≤ b ∨ b < a
```

相关任务　[M347](任务卡/M347.md)、[M356](任务卡/M356.md)

<a id="decl-296"></a>
## `le_trans`

`import Mathlib.Order.Defs.PartialOrder`

```text
le_trans.{u_1} {α : Type u_1} [Preorder α] {a b c : α} : a ≤ b → b ≤ c → a ≤ c
```

相关任务　[M146](任务卡/M146.md)、[M189](任务卡/M189.md)、[M627](任务卡/M627.md)

<a id="decl-297"></a>
## `lt_of_le_of_lt`

`import Mathlib.Order.Defs.PartialOrder`

```text
lt_of_le_of_lt.{u_1} {α : Type u_1} [Preorder α] {a b c : α} (hab : a ≤ b) (hbc : b < c) : a < c
```

相关任务　[M172](任务卡/M172.md)、[M183](任务卡/M183.md)、[M632](任务卡/M632.md)

<a id="decl-298"></a>
## `lt_of_lt_of_le`

`import Mathlib.Order.Defs.PartialOrder`

```text
lt_of_lt_of_le.{u_1} {α : Type u_1} [Preorder α] {a b c : α} (hab : a < b) (hbc : b ≤ c) : a < c
```

相关任务　[M172](任务卡/M172.md)、[M177](任务卡/M177.md)、[M604](任务卡/M604.md)、[M637](任务卡/M637.md)、[M718](任务卡/M718.md)、[M728](任务卡/M728.md)

<a id="decl-299"></a>
## `lt_of_not_ge`

`import Mathlib.Order.Defs.LinearOrder`

```text
lt_of_not_ge.{u_1} {α : Type u_1} [LinearOrder α] {a b : α} (h : ¬b ≤ a) : a < b
```

相关任务　[M608](任务卡/M608.md)

<a id="decl-300"></a>
## `lt_or_eq_of_le`

`import Mathlib.Order.Defs.PartialOrder`

```text
lt_or_eq_of_le.{u_1} {α : Type u_1} [PartialOrder α] {a b : α} : a ≤ b → a < b ∨ a = b
```

相关任务　[M557](任务卡/M557.md)

<a id="decl-301"></a>
## `lt_or_ge`

`import Mathlib.Order.Defs.LinearOrder`

```text
lt_or_ge.{u_1} {α : Type u_1} [LinearOrder α] (a b : α) : a < b ∨ b ≤ a
```

相关任务　[M724](任务卡/M724.md)、[M735](任务卡/M735.md)

<a id="decl-302"></a>
## `max_eq_left`

`import Mathlib.Order.Defs.LinearOrder`

```text
max_eq_left.{u_1} {α : Type u_1} [LinearOrder α] {a b : α} (h : b ≤ a) : max a b = a
```

相关任务　[M172](任务卡/M172.md)、[M218](任务卡/M218.md)、[M455](任务卡/M455.md)、[M714](任务卡/M714.md)、[M812](任务卡/M812.md)、[M813](任务卡/M813.md)、[M822](任务卡/M822.md)

<a id="decl-303"></a>
## `max_eq_right`

`import Mathlib.Order.Defs.LinearOrder`

```text
max_eq_right.{u_1} {α : Type u_1} [LinearOrder α] {a b : α} (h : a ≤ b) : max a b = b
```

相关任务　[M172](任务卡/M172.md)、[M455](任务卡/M455.md)、[M813](任务卡/M813.md)、[M822](任务卡/M822.md)、[M823](任务卡/M823.md)

<a id="decl-304"></a>
## `max_le`

`import Mathlib.Order.Defs.LinearOrder`

```text
max_le.{u_1} {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : a ≤ c) (h₂ : b ≤ c) : max a b ≤ c
```

相关任务　[M423](任务卡/M423.md)、[M428](任务卡/M428.md)、[M723](任务卡/M723.md)、[M730](任务卡/M730.md)、[M734](任务卡/M734.md)

<a id="decl-305"></a>
## `max_lt_iff`

`import Mathlib.Order.Defs.LinearOrder`

```text
max_lt_iff.{u_1} {α : Type u_1} [LinearOrder α] {a b c : α} : max a b < c ↔ a < c ∧ b < c
```

相关任务　[M426](任务卡/M426.md)

<a id="decl-306"></a>
## `mem_closure_iff`

`import Mathlib.Topology.Closure`

```text
mem_closure_iff.{u} {X : Type u} [TopologicalSpace X] {x : X} {s : Set X} :
  x ∈ closure s ↔ ∀ (o : Set X), IsOpen o → x ∈ o → (o ∩ s).Nonempty
```

相关任务　[M851](任务卡/M851.md)

<a id="decl-307"></a>
## `mem_convexHull_iff`

`import Mathlib.Analysis.Convex.Hull`

```text
mem_convexHull_iff.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  {s : Set E} {x : E} : x ∈ (convexHull 𝕜) s ↔ ∀ (t : Set E), s ⊆ t → Convex 𝕜 t → x ∈ t
```

相关任务　[M208](任务卡/M208.md)

<a id="decl-308"></a>
## `mul_eq_zero`

`import Mathlib.Algebra.GroupWithZero.Defs`

```text
mul_eq_zero.{u_1} {M₀ : Type u_1} [MulZeroClass M₀] [NoZeroDivisors M₀] {a b : M₀} : a * b = 0 ↔ a = 0 ∨ b = 0
```

相关任务　[M331](任务卡/M331.md)、[M605](任务卡/M605.md)

<a id="decl-309"></a>
## `mul_le_mul_of_nonneg_left`

`import Mathlib.Algebra.Order.GroupWithZero.Defs`

```text
mul_le_mul_of_nonneg_left.{u_1} {α : Type u_1} [Mul α] [Zero α] [Preorder α] {a b c : α} [PosMulMono α] (hbc : b ≤ c)
  (ha : 0 ≤ a) : a * b ≤ a * c
```

相关任务　[M419](任务卡/M419.md)、[M630](任务卡/M630.md)、[M881](任务卡/M881.md)

<a id="decl-310"></a>
## `mul_nonneg`

`import Mathlib.Algebra.Order.GroupWithZero.Basic`

```text
mul_nonneg.{u_1} {α : Type u_1} [MulZeroClass α] {a b : α} [Preorder α] [PosMulMono α] (ha : 0 ≤ a) (hb : 0 ≤ b) :
  0 ≤ a * b
```

相关任务　[M548](任务卡/M548.md)

<a id="decl-311"></a>
## `mul_pos`

`import Mathlib.Algebra.Order.GroupWithZero.Basic`

```text
mul_pos.{u_1} {α : Type u_1} [MulZeroClass α] {a b : α} [Preorder α] [PosMulStrictMono α] (ha : 0 < a) (hb : 0 < b) :
  0 < a * b
```

相关任务　[M158](任务卡/M158.md)、[M713](任务卡/M713.md)

<a id="decl-312"></a>
## `norm_add_sq_real`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
norm_add_sq_real.{u_3} {F : Type u_3} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (x y : F) :
  ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2
```

相关任务　[M140](任务卡/M140.md)、[M152](任务卡/M152.md)、[M153](任务卡/M153.md)、[M155](任务卡/M155.md)、[M303](任务卡/M303.md)、[M313](任务卡/M313.md)、[M345](任务卡/M345.md)

<a id="decl-313"></a>
## `norm_mul`

`import Mathlib.Analysis.Normed.Ring.Basic`

```text
norm_mul.{u_2} {α : Type u_2} [Norm α] [Mul α] [NormMulClass α] (a b : α) : ‖a * b‖ = ‖a‖ * ‖b‖
```

相关任务　[M330](任务卡/M330.md)

<a id="decl-314"></a>
## `norm_smul`

`import Mathlib.Analysis.Normed.MulAction`

```text
norm_smul.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Norm α] [Norm β] [SMul α β] [NormSMulClass α β] (r : α) (x : β) :
  ‖r • x‖ = ‖r‖ * ‖x‖
```

相关任务　[M144](任务卡/M144.md)、[M145](任务卡/M145.md)、[M520](任务卡/M520.md)、[M710](任务卡/M710.md)、[M808](任务卡/M808.md)

<a id="decl-315"></a>
## `norm_sub_le`

`import Mathlib.Analysis.Normed.Group.Basic`

```text
norm_sub_le.{u_4} {E : Type u_4} [SeminormedAddGroup E] (a b : E) : ‖a - b‖ ≤ ‖a‖ + ‖b‖
```

相关任务　[M305](任务卡/M305.md)

<a id="decl-316"></a>
## `norm_sub_sq_real`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
norm_sub_sq_real.{u_3} {F : Type u_3} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (x y : F) :
  ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2
```

相关任务　[M151](任务卡/M151.md)、[M338](任务卡/M338.md)、[M345](任务卡/M345.md)、[M593](任务卡/M593.md)、[M594](任务卡/M594.md)、[M636](任务卡/M636.md)

<a id="decl-317"></a>
## `norm_sum_le`

`import Mathlib.Analysis.Normed.Group.Basic`

```text
norm_sum_le.{u_3, u_8} {ι : Type u_3} {E : Type u_8} [SeminormedAddCommGroup E] (s : Finset ι) (f : ι → E) :
  ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖
```

相关任务　[M124](任务卡/M124.md)

<a id="decl-318"></a>
## `not_forall`

随 Lean 默认环境提供。

```text
Classical.not_forall.{u_1} {α : Sort u_1} {p : α → Prop} : (¬∀ (x : α), p x) ↔ ∃ x, ¬p x
```

相关任务　[M347](任务卡/M347.md)

<a id="decl-319"></a>
## `not_lt_of_ge`

`import Mathlib.Order.Defs.PartialOrder`

```text
not_lt_of_ge.{u_1} {α : Type u_1} [Preorder α] {a b : α} (hab : a ≤ b) : ¬b < a
```

相关任务　[M704](任务卡/M704.md)、[M867](任务卡/M867.md)

<a id="decl-320"></a>
## `pow_eq_zero_iff`

`import Mathlib.Algebra.GroupWithZero.Basic`

```text
pow_eq_zero_iff.{u_1} {M₀ : Type u_1} [MonoidWithZero M₀] {a : M₀} {n : ℕ} [IsReduced M₀] (hn : n ≠ 0) :
  a ^ n = 0 ↔ a = 0
```

相关任务　[M605](任务卡/M605.md)

<a id="decl-321"></a>
## `pow_le_one₀`

`import Mathlib.Algebra.Order.GroupWithZero.Basic`

```text
pow_le_one₀.{u_2} {M₀ : Type u_2} [MonoidWithZero M₀] [Preorder M₀] {a : M₀} [PosMulMono M₀] {n : ℕ} (ha₀ : 0 ≤ a)
  (ha₁ : a ≤ 1) : a ^ n ≤ 1
```

相关任务　[M703](任务卡/M703.md)、[M728](任务卡/M728.md)

<a id="decl-322"></a>
## `pow_le_pow_left₀`

`import Mathlib.Algebra.Order.GroupWithZero.Basic`

```text
pow_le_pow_left₀.{u_2} {M₀ : Type u_2} [MonoidWithZero M₀] [Preorder M₀] {a b : M₀} [PosMulMono M₀] [MulPosMono M₀]
  (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n
```

相关任务　[M409](任务卡/M409.md)、[M414](任务卡/M414.md)、[M448](任务卡/M448.md)、[M703](任务卡/M703.md)、[M705](任务卡/M705.md)、[M883](任务卡/M883.md)

<a id="decl-323"></a>
## `pow_mul`

`import Mathlib.Algebra.Group.Monoid`

```text
pow_mul.{u_2} {M : Type u_2} [Monoid M] (a : M) (m n : ℕ) : a ^ (m * n) = (a ^ m) ^ n
```

相关任务　[M883](任务卡/M883.md)

<a id="decl-324"></a>
## `real_inner_comm`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
real_inner_comm.{u_3} {F : Type u_3} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (x y : F) :
  inner ℝ y x = inner ℝ x y
```

相关任务　[M127](任务卡/M127.md)、[M132](任务卡/M132.md)、[M136](任务卡/M136.md)、[M150](任务卡/M150.md)、[M153](任务卡/M153.md)、[M155](任务卡/M155.md)、[M156](任务卡/M156.md)、[M158](任务卡/M158.md)、[M173](任务卡/M173.md)、[M176](任务卡/M176.md)、[M180](任务卡/M180.md)、[M185](任务卡/M185.md)、[M191](任务卡/M191.md)、[M192](任务卡/M192.md)、[M518](任务卡/M518.md)

<a id="decl-325"></a>
## `real_inner_le_norm`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
real_inner_le_norm.{u_3} {F : Type u_3} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (x y : F) :
  inner ℝ x y ≤ ‖x‖ * ‖y‖
```

相关任务　[M179](任务卡/M179.md)、[M518](任务卡/M518.md)

<a id="decl-326"></a>
## `real_inner_self_eq_norm_sq`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
real_inner_self_eq_norm_sq.{u_3} {F : Type u_3} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (x : F) :
  inner ℝ x x = ‖x‖ ^ 2
```

相关任务　[M121](任务卡/M121.md)、[M122](任务卡/M122.md)、[M126](任务卡/M126.md)、[M128](任务卡/M128.md)、[M129](任务卡/M129.md)、[M134](任务卡/M134.md)、[M173](任务卡/M173.md)、[M174](任务卡/M174.md)、[M175](任务卡/M175.md)、[M179](任务卡/M179.md)、[M191](任务卡/M191.md)、[M307](任务卡/M307.md)、[M309](任务卡/M309.md)、[M328](任务卡/M328.md)、[M337](任务卡/M337.md)、[M340](任务卡/M340.md)、[M417](任务卡/M417.md)、[M503](任务卡/M503.md)、[M570](任务卡/M570.md)、[M801](任务卡/M801.md)、[M809](任务卡/M809.md)

<a id="decl-327"></a>
## `real_inner_smul_right`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
real_inner_smul_right.{u_3} {F : Type u_3} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (x y : F) (r : ℝ) :
  inner ℝ x (r • y) = r * inner ℝ x y
```

相关任务　[M174](任务卡/M174.md)、[M808](任务卡/M808.md)、[M816](任务卡/M816.md)

<a id="decl-328"></a>
## `sq_nonneg`

`import Mathlib.Algebra.Order.Ring.Unbundled.Basic`

```text
sq_nonneg.{u} {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) :
  0 ≤ a ^ 2
```

相关任务　[M303](任务卡/M303.md)、[M312](任务卡/M312.md)、[M315](任务卡/M315.md)、[M321](任务卡/M321.md)、[M327](任务卡/M327.md)、[M335](任务卡/M335.md)、[M343](任务卡/M343.md)、[M345](任务卡/M345.md)、[M349](任务卡/M349.md)、[M354](任务卡/M354.md)、[M408](任务卡/M408.md)、[M412](任务卡/M412.md)、[M418](任务卡/M418.md)、[M419](任务卡/M419.md)、[M420](任务卡/M420.md)、[M421](任务卡/M421.md)、[M425](任务卡/M425.md)、[M438](任务卡/M438.md)、[M442](任务卡/M442.md)、[M548](任务卡/M548.md)、[M701](任务卡/M701.md)、[M731](任务卡/M731.md)、[M734](任务卡/M734.md)、[M828](任务卡/M828.md)、[M873](任务卡/M873.md)

<a id="decl-329"></a>
## `strictAntiOn_of_deriv_neg`

`import Mathlib.Analysis.Calculus.Deriv.MeanValue`

```text
strictAntiOn_of_deriv_neg {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ} (hf : ContinuousOn f D)
  (hf' : ∀ x ∈ interior D, deriv f x < 0) : StrictAntiOn f D
```

相关任务　[M171](任务卡/M171.md)、[M824](任务卡/M824.md)

<a id="decl-330"></a>
## `sub_le_iff_le_add`

`import Mathlib.Algebra.Order.Group.Unbundled.Basic`

```text
sub_le_iff_le_add.{u} {α : Type u} [AddGroup α] [LE α] [AddRightMono α] {a b c : α} : a - c ≤ b ↔ a ≤ b + c
```

相关任务　[M146](任务卡/M146.md)

<a id="decl-331"></a>
## `sub_pos`

`import Mathlib.Algebra.Order.Group.Unbundled.Basic`

```text
sub_pos.{u} {α : Type u} [AddGroup α] [LT α] [AddRightStrictMono α] {a b : α} : 0 < a - b ↔ b < a
```

相关任务　[M454](任务卡/M454.md)

<a id="decl-332"></a>
## `sum_inner`

`import Mathlib.Analysis.InnerProductSpace.Basic`

```text
sum_inner.{u_1, u_2, u_4} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {ι : Type u_4} (s : Finset ι) (f : ι → E) (x : E) : inner 𝕜 (∑ i ∈ s, f i) x = ∑ i ∈ s, inner 𝕜 (f i) x
```

相关任务　[M122](任务卡/M122.md)、[M136](任务卡/M136.md)、[M142](任务卡/M142.md)、[M179](任务卡/M179.md)

<a id="decl-333"></a>
## `tendsto_const_nhds`

`import Mathlib.Topology.Neighborhoods`

```text
tendsto_const_nhds.{u, u_1} {X : Type u} [TopologicalSpace X] {α : Type u_1} {x : X} {f : Filter α} :
  Filter.Tendsto (fun x_1 => x) f (nhds x)
```

相关任务　[M579](任务卡/M579.md)
