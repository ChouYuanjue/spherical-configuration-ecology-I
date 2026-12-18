import SphereWork.M549.Family

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Spectrum

lemma height_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffAt ℝ ∞ (fun δ => heightCoef f (codeQ+δ)) 0 := by
  have h : Jet.Smooth (fun δ => halfFn f (codeQ+δ)) 0 :=
    halfFn_smooth (f := fun _ : ℝ => f) (M := fun δ => codeQ+δ) (by fun_prop)
      (by simpa using q_pos) (by simpa using q_lt_one)
      (fun _ => hf.contDiffAt.comp _ contDiffAt_snd)
  exact h.smoothA.congr_of_eventuallyEq (cap_near.mono fun _ hδ => Jet.height_eq hf hδ.1 hδ.2)

lemma mixed_family (h : M536) (a : M547) (b : M535) (ℓ : ℝ)
    {p : ℝ} (hp : 0 < p) (lp : p < 1) (hne : criticalMix p ≠ softExp eightT2) :
    ∃ F : Family ℓ, F.g 0 = criticalMix p ∧ Tracks (criticalMix p) F.g := by
  let A := fun δ => heightCoef (criticalMix p) (codeQ+δ)
  let D := fun δ => heightCoef (scaledAtom 5) (codeQ+δ)
  let w := fun δ => (2*ℓ*(eightL*δ)^2 - A δ) / D δ
  let g := fun δ t => criticalMix p t + w δ * scaledAtom 5 t
  have da : ContDiffAt ℝ ∞ A 0 := height_smooth (reg_mix p)
  have dd : ContDiffAt ℝ ∞ D 0 := height_smooth (reg_atom 5)
  have d0 : 0 < D 0 := by simpa [D] using height_large h (s := 5) le_rfl
  have dw : ContDiffAt ℝ ∞ w 0 :=
    ContDiffAt.div (by fun_prop) dd d0.ne'
  have w0 : w 0 = 0 := by simp [w,A,(a.1 p hp lp).2]
  have g0 : g 0 = criticalMix p := by funext t; simp [g,w0]
  have rg (δ) : ContDiff ℝ ∞ (g δ) :=
    (reg_mix p).add (contDiff_const.mul (reg_atom 5))
  have reg (t) : ContDiffAt ℝ ∞ (Function.uncurry g) (0,t) :=
    ((reg_mix p).contDiffAt.comp _ contDiffAt_snd).add
      ((dw.comp (f := Prod.fst) ((0:ℝ),t) contDiffAt_fst).mul ((reg_atom 5).contDiffAt.comp _ contDiffAt_snd))
  have spec : ∀ᶠ δ in 𝓝 (0:ℝ), ∃ k, FiniteSpectrum (g δ) k := by
    obtain ⟨a₁,a₂⟩ := weight_pos h hp lp
    have z : 0 < w5 p + w 0 := by simpa [w0] using a₁
    filter_upwards [(continuousAt_const.add dw.continuousAt).eventually (lt_mem_nhds z)]
      with δ hv
    exact ⟨3,shifted_mix_spec hv a₂⟩
  have tune : ∀ᶠ δ in 𝓝 (0:ℝ), heightCoef (g δ) (codeQ+δ) = 2*ℓ*(eightL*δ)^2 := by
    filter_upwards [cap_near,dd.continuousAt.eventually (lt_mem_nhds d0)] with δ r e
    unfold g
    rw [← probe_true,probe_add true r.1 r.2 (reg_mix p) (reg_atom 5),probe_true,probe_true]
    change A δ + ((2*ℓ*(eightL*δ)^2 - A δ)/D δ) * D δ = _
    rw [div_mul_cancel₀ _ (show 0 < D δ from e).ne']
    ring
  have twist : 0 < cfLine 2 (g 0) codeQ 0 0 id := by rw [g0]; exact mix_twist b h hp lp
  have lim := dw.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [w0] at lim
  exact ⟨⟨g,reg,rg,spec,tune,twist⟩,g0,Or.inr ⟨hne,w,lim,fun _ _ => rfl⟩⟩

theorem family_exists (hM535 : M535) (hM536 : M536) (hM546 : M546) (hM547 : M547)
    (ℓ : ℝ) {f : ℝ → ℝ}
    (hf : f = softExp eightT2 ∨ f = criticalMix (1/20) ∨ f = criticalMix (1/5)) :
    ∃ F : Family ℓ, F.g 0 = f ∧ Tracks f F.g := by
  by_cases e : f = softExp eightT2
  · rw [e]; exact pure_family hM536 hM546 hM535 ℓ
  rcases hf.resolve_left e with rfl | rfl <;>
    exact mixed_family hM536 hM547 hM535 ℓ (by norm_num) (by norm_num) e

end Spectrum

end Sphere.Proofs.M549Work
