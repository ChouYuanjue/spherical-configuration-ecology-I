import SphereWork.M613.ChartJet

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Topology

/-- The reciprocal series of 1-f, computed by triangular convolution. -/
def resSeq (d : ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  let b := 1/d
  let v1 := b*(t 1*b)
  let v2 := b*(t 1*v1+t 2*b)
  let v3 := b*(t 1*v2+t 2*v1+t 3*b)
  let v4 := b*(t 1*v3+t 2*v2+t 3*v1+t 4*b)
  match n with
  | 0 => b
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | _ => 0

theorem coeff_resSeq {f : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0) (hd : 1-f 0 ≠ 0)
    (n : ℕ) (hn : n ≤ 4) :
    coeff (fun r => (1-f r)⁻¹) n = resSeq (1-f 0) (coeff f) n := by
  let D := fun r => 1-f r
  let d (k : ℕ) := if k=0 then D 0 else -coeff f k
  let v (k : ℕ) := if k=0 then (1:ℝ) else 0
  have hD : ContDiffAt ℝ 4 D 0 := (contDiffAt_const (c:=(1:ℝ))).sub hf
  have hde (k : ℕ) (hk : k ≤ 4) : coeff D k = d k := by
    rw [coeff_sub contDiffAt_const hf k hk,coeff_const]
    cases k <;> simp [d,D,coeff_zero]
  have ha (k : ℕ) (hk : k ≤ 4) :
      (∑ a ∈ Finset.range (k+1), d a * coeff (fun r => (1-f r)⁻¹) (k-a)) = v k := by
    have e := coeff_quotient (N:=fun _ : ℝ => 1) contDiffAt_const hD hd k hk
    rw [coeff_const] at e
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_range.mp ha
    rw [hde a (by omega)]
    simp only [D,one_div]
  have hb (k : ℕ) (hk : k ≤ 4) :
      (∑ a ∈ Finset.range (k+1), d a * resSeq (D 0) (coeff f) (k-a)) = v k := by
    have H : D 0 ≠ 0 := hd
    interval_cases k <;> simp [Finset.sum_range_succ,d,v,resSeq] <;> field_simp [H] <;> ring
  exact quotientUnique d v _ _ (by simpa [d,D] using hd) ha hb n hn

theorem coeffResLow {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0)
    (h0 : f 0 = g 0) (hd : 1-g 0 ≠ 0)
    (h1 : coeff f 1 = coeff g 1) (h2 : coeff f 2 = coeff g 2)
    (n : ℕ) (hn : n ≤ 2) :
    coeff (fun r => (1-f r)⁻¹) n = coeff (fun r => (1-g r)⁻¹) n := by
  have hd' : 1-f 0 ≠ 0 := by rw [h0]; exact hd
  rw [coeff_resSeq hf hd' n (by omega),coeff_resSeq hg hd n (by omega),h0]
  interval_cases n <;> simp [resSeq,h1,h2]

theorem coeffResThree {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0)
    (h0 : f 0 = g 0) (hd : 1-g 0 ≠ 0)
    (h1 : coeff f 1 = coeff g 1) (h2 : coeff f 2 = coeff g 2) :
    coeff (fun r => (1-f r)⁻¹) 3 = coeff (fun r => (1-g r)⁻¹) 3+
      (coeff f 3-coeff g 3)/(1-g 0)^2 := by
  have hd' : 1-f 0 ≠ 0 := by rw [h0]; exact hd
  rw [coeff_resSeq hf hd' 3 (by decide),coeff_resSeq hg hd 3 (by decide),h0]
  simp [resSeq,h1,h2]
  field_simp [hd] <;> ring

theorem coeffResFour {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0)
    (h0 : f 0 = g 0) (hd : 1-g 0 ≠ 0)
    (h1 : coeff f 1 = coeff g 1) (h2 : coeff f 2 = coeff g 2) :
    coeff (fun r => (1-f r)⁻¹) 4 = coeff (fun r => (1-g r)⁻¹) 4+
      (coeff f 4-coeff g 4)/(1-g 0)^2+
      2*coeff g 1*(coeff f 3-coeff g 3)/(1-g 0)^3 := by
  have hd' : 1-f 0 ≠ 0 := by rw [h0]; exact hd
  rw [coeff_resSeq hf hd' 4 (by decide),coeff_resSeq hg hd 4 (by decide),h0]
  simp [resSeq,h1,h2]
  field_simp [hd] <;> ring

end Sphere.Proofs.M613Work
