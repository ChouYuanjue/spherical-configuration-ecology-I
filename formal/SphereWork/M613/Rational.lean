import SphereWork.M613.Poly
import SphereWork.M613.Noncolliding

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Filter Real
open scoped RealInnerProductSpace BigOperators Topology

theorem qresolventCoefficient (p A : ℝ) (i j : Fin 7) (h : i < j)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0)
    (ht : ∀ n ≤ 4, coeff f n = (qedge p A i j n).real)
    (n : ℕ) (hn : n ≤ 4) :
    coeff (fun r => (1-f r)⁻¹) n = (qresolvent p A i j n).real := by
  let D : ℝ → ℝ := fun r => 1-f r
  have hd : D 0 = (qden0 i j).real := by
    have h0 := ht 0 (by decide)
    rw [coeff_zero] at h0
    simp [D,qden0,qedge,qchart,h0,sub_eq_add_neg,qs]
  have hd' : D 0 ≠ 0 := by rw [hd]; exact qdenReal_ne i j h
  have hD : ContDiffAt ℝ 4 D 0 := contDiffAt_const.sub hf
  let d (k : ℕ) := if k = 0 then D 0 else -(qedge p A i j k).real
  have dD (k : ℕ) (hk : k ≤ 4) : coeff D k = d k := by
    cases k with
    | zero => simp [d,coeff_zero]
    | succ k =>
      simp only [D,coeff,iteratedDeriv_const_sub (Nat.succ_pos k),iteratedDeriv_neg,neg_div,d,Nat.succ_ne_zero,if_false]
      exact congrArg Neg.neg (ht (k+1) hk)
  let v (k : ℕ) := if k = 0 then (1:ℝ) else 0
  have hv (k : ℕ) : coeff (fun _ : ℝ => 1) k = v k := by
    cases k <;> simp [coeff,v,iteratedDeriv_const]
  have ha (k : ℕ) (hk : k ≤ 4) :
      (∑ l ∈ Finset.range (k+1), d l * coeff (fun r => (1-f r)⁻¹) (k-l)) = v k := by
    have e := coeff_quotient (N:=fun _ : ℝ => 1) contDiffAt_const hD hd' k hk
    rw [hv] at e
    convert e using 1
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := Finset.mem_range.mp hl
    rw [dD l (by omega)]
    simp only [D,one_div]
  have hb (k : ℕ) (hk : k ≤ 4) :
      (∑ l ∈ Finset.range (k+1), d l * (qresolvent p A i j (k-l)).real) = v k := by
    have H : ((qden0 i j).inversed).real = 1/D 0 := by
      rw [Surd.real_inverse _ (pairNonzero i j h),hd]
    interval_cases k <;>
      simp [Finset.sum_range_succ,qresolvent,d,v,H] <;>
      field_simp [hd'] <;> ring
  exact quotientUnique d v (coeff (fun r : ℝ => (1-f r)⁻¹))
    (fun k => (qresolvent p A i j k).real) (by simpa [d] using hd') ha hb n hn

/-- The five terms in the pullback of a single coordinate under the
stereographic chart.  The proof is polynomial multiplication, not differentiation
of a numerically evaluated vector. -/
def chartScalar (b h k l m : ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => b
  | 1 => 2*h
  | 2 => 2*k-2*l*b
  | 3 => -2*l*h
  | 4 => -2*l*k+(2*l*l-2*m)*b
  | _ => 0

def chartRational (b h k l m : ℝ) (r : ℝ) : ℝ :=
  ((1-l*r^2-m*r^4)*b+2*r*h+2*r^2*k) / (1+l*r^2+m*r^4)

theorem chartRational_smooth (b h k l m : ℝ) :
    ContDiffAt ℝ 4 (chartRational b h k l m) 0 := by
  unfold chartRational
  exact ContDiffAt.div (by fun_prop) (by fun_prop) (by norm_num)

theorem chartRational_coeff (b h k l m : ℝ) (n : ℕ) (hn : n ≤ 4) :
    coeff (chartRational b h k l m) n = chartScalar b h k l m n := by
  let a := chartScalar b h k l m
  let d := fun r : ℝ => 1+l*r^2+m*r^4
  let N := fun r : ℝ => (1-l*r^2-m*r^4)*b+2*r*h+2*r^2*k
  let S := fun r : ℝ =>
    -(l*a 3 + m*a 1) - (l*a 4 + m*a 2)*r - (m*a 3)*r^2 - (m*a 4)*r^3
  have hid (r : ℝ) : N r - d r * evaluate4 a r = r^5*S r := by
    simp [evaluate4,Finset.sum_range_succ,N,d,S,a,chartScalar]
    ring
  have hd : ContDiffAt ℝ 4 d 0 := by dsimp [d]; fun_prop
  have hs : ContDiffAt ℝ 4 S 0 := by dsimp [S]; fun_prop
  have hz : d 0 ≠ 0 := by norm_num [d]
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), d r ≠ 0 :=
    hd.continuousAt (isOpen_compl_singleton.mem_nhds (by simpa using hz))
  have H : sameJet (chartRational b h k l m) (evaluate4 a) := by
    refine ⟨fun r => S r / d r, hs.div hd hz,?_⟩
    filter_upwards [he] with r hr
    change N r / d r = evaluate4 a r + r^5*(S r/d r)
    field_simp [hr]
    linarith only [hid r]
  rw [sameJet_coeff H (evaluate4_smooth a) n hn, evaluate4_coeff a n hn]

end Sphere.Proofs.M613Work
