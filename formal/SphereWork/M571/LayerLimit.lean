import SphereWork.M571.Plane
import SphereWork.M571.Representatives

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M571
open Sphere Sphere.Tasks

lemma normsmall {x s t : ℕ → ℝ} (ht : ∀ n,0<t n)
    (h : ∀ n,|x n|≤s n) (hl : Tendsto (fun n => s n/t n) atTop (𝓝 0)) :
    Tendsto (fun n => x n/t n) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_zero_right]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (ht n)];exact div_le_div_of_nonneg_right (h n) (ht n).le) hl

private lemma ccross (k : Fin 2) : Continuous (fun p : E×E => cross2 k p.1 p.2) := by
  unfold cross2;split_ifs <;> fun_prop
private lemma cpp : Continuous (fun p : E×E => pp p.1 p.2) := by unfold pp;fun_prop

/- Normalize only the alternating Fourier mode; no azimuth chart or IFT. -/
lemma layer_limit {R : ℕ → Points 4} {T : Points 4} {q d t h : ℕ → ℝ} {H : ℝ} {v : E}
    (hR : Tendsto R atTop (𝓝 T)) (hh : Tendsto h atTop (𝓝 H)) (hH : H≠0)
    (ht : ∀ n,0<t n) (htlim : Tendsto t atTop (𝓝 0))
    (hmean : ∀ n, mean (R n) = h n • zunit)
    (hunit : ∀ n j, ‖R n j‖=1)
    (hdef : ∀ n j,0≤deficit (q n) (R n) j)
    (hD : ∀ n,defSum (q n) (R n)≤d n)
    (hdlim : Tendsto (fun n => d n/t n) atTop (𝓝 0))
    (hv : Tendsto (fun n => (t n)⁻¹ • alt (R n)) atTop (𝓝 v))
    (horiz : pp (diagA T) (diagA T) ≠ 0) :
    ⟪v,diagA T⟫=0 ∧ ⟪v,diagB T⟫=0 ∧
    Tendsto (fun n => ringDev (R n) zunit/(t n)^2) atTop (𝓝 (4*(‖v‖^2+(v 2)^2))) ∧
    (∀ k, Tendsto (fun n => shadow k (R n)/t n) atTop
       (𝓝 (2*((-4*H*(v 2))*cross2 k (diagA T) (diagA T))/pp (diagA T) (diagA T)))) := by
  let A := fun n => diagA (R n)
  let C := fun n => diagB (R n)
  let V := fun n => (t n)⁻¹ • alt (R n)
  have ha : Tendsto A atTop (𝓝 (diagA T)) := diagA_cont.continuousAt.tendsto.comp hR
  have hc : Tendsto C atTop (𝓝 (diagB T)) := diagB_cont.continuousAt.tendsto.comp hR
  have bounds n := ring_bounds (R n) (q n) (hunit n) (hdef n)
  have ca : Tendsto (fun n => ⟪alt (R n),A n⟫/t n) atTop (𝓝 0) :=
    normsmall ht (fun n => (bounds n).1.trans (hD n)) hdlim
  have cb : Tendsto (fun n => ⟪alt (R n),C n⟫/t n) atTop (𝓝 0) :=
    normsmall ht (fun n => (bounds n).2.1.trans (hD n)) hdlim
  have cab : Tendsto (fun n => ⟪A n,C n⟫/t n) atTop (𝓝 0) :=
    normsmall ht (fun n => (bounds n).2.2.trans (hD n)) hdlim
  have hma n : h n*(A n) 2 = -⟪alt (R n),A n⟫ := by
    have he := (ring_id (R n) (q n) (hunit n)).2.2.2.1
    rw [hmean,real_inner_smul_left,real_inner_comm (diagA (R n)) zunit,northPair] at he;exact he
  have hmb n : h n*(C n) 2 = ⟪alt (R n),C n⟫ := by
    have he := (ring_id (R n) (q n) (hunit n)).2.2.2.2.1
    rw [hmean,real_inner_smul_left,real_inner_comm (diagB (R n)) zunit,northPair] at he;exact he
  have hev : ∀ᶠ n in atTop, h n ≠0 := hh (isOpen_ne.mem_nhds hH)
  have az : Tendsto (fun n => (A n) 2/t n) atTop (𝓝 0) := by
    have h0 := ca.neg.div hh hH
    simp only [neg_zero,zero_div] at h0
    apply h0.congr'
    filter_upwards [hev] with n hn
    change - (⟪alt (R n),A n⟫/t n)/h n = (A n) 2/t n
    rw [show ⟪alt (R n),A n⟫ = -(h n*(A n) 2) by linarith only [hma n]]
    field_simp [hn,(ht n).ne'] <;> ring
  have bz : Tendsto (fun n => (C n) 2/t n) atTop (𝓝 0) := by
    have h0 := cb.div hh hH
    simp only [zero_div] at h0
    apply h0.congr'
    filter_upwards [hev] with n hn
    change (⟪alt (R n),C n⟫/t n)/h n = (C n) 2/t n
    rw [←hmb n];field_simp [hn,(ht n).ne'] <;> ring
  have evA : Tendsto (fun n => ⟪V n,A n⟫) atTop (𝓝 0) := by
    simpa [V,real_inner_smul_left,div_eq_inv_mul] using ca
  have evB : Tendsto (fun n => ⟪V n,C n⟫) atTop (𝓝 0) := by
    simpa [V,real_inner_smul_left,div_eq_inv_mul] using cb
  have hvz : Tendsto (fun n => V n 2) atTop (𝓝 (v 2)) :=
    (EuclideanSpace.proj 2).continuous.continuousAt.tendsto.comp hv
  refine ⟨tendsto_nhds_unique (hv.inner ha) evA,tendsto_nhds_unique (hv.inner hc) evB,?_,?_⟩
  · have H0 := (tendsto_const_nhds (x:=(4:ℝ))).mul ((hv.norm.pow 2).add (hvz.pow 2)) |>.add
      ((tendsto_const_nhds (x:=(2:ℝ))).mul ((az.pow 2).add (bz.pow 2)))
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at H0
    apply H0.congr'
    apply Filter.Eventually.of_forall;intro n
    change 4*(‖(t n)⁻¹ • alt (R n)‖^2+(V n 2)^2)+2*(((A n) 2/t n)^2+((C n) 2/t n)^2) = ringDev (R n) zunit/(t n)^2
    rw [ring_dev,northPair,northPair,northPair]
    simp only [PiLp.smul_apply,smul_eq_mul,V,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ht n)),A,C]
    field_simp <;> ring
  · intro k
    have hpp := cpp.continuousAt.tendsto.comp (ha.prodMk_nhds ha)
    have hat := (ccross k).continuousAt.tendsto.comp (ha.prodMk_nhds ha)
    have hac := (ccross k).continuousAt.tendsto.comp (ha.prodMk_nhds hc)
    have hvv := (ccross k).continuousAt.tendsto.comp (hv.prodMk_nhds hv)
    have az2 := htlim.mul (az.pow 2)
    have bz2 := htlim.mul (bz.pow 2)
    have azbz := htlim.mul (az.mul bz)
    have raw := ((tendsto_const_nhds (x:=(4:ℝ))).mul hpp |>.mul (htlim.mul hvv)).add
      ((tendsto_const_nhds (x:=(2:ℝ))).mul (((((tendsto_const_nhds (x:=(-4:ℝ))).mul hh |>.mul hvz).sub az2 |>.add bz2).mul hat).add
        (((tendsto_const_nhds (x:=(2:ℝ))).mul (cab.sub azbz)).mul hac)))
    have hq := raw.div hpp horiz
    simp only [zero_mul,mul_zero,add_zero,sub_zero,zero_add] at hq
    apply hq.congr'
    have hn : ∀ᶠ n in atTop, pp (A n) (A n) ≠ 0 := hpp (isOpen_ne.mem_nhds horiz)
    filter_upwards [hn] with n hn
    have he := layer_shadow k (hmean n) (hunit n)
    let P := pp (A n) (A n)
    let y := alt (R n)
    have fac : cross2 k (V n) (V n) = ((t n)⁻¹)^2*cross2 k y y := by
      fin_cases k <;> simp [cross2,V,y,PiLp.smul_apply] <;> ring
    have vfac : V n 2 = (t n)⁻¹ * y 2 := by rfl
    change (4*P*(t n*cross2 k (V n) (V n)) +
        2*(((-4*h n*V n 2 - t n*((A n) 2/t n)^2 + t n*((C n) 2/t n)^2)*cross2 k (A n) (A n))+
          2*(⟪A n,C n⟫/t n-t n*((A n) 2/t n*((C n) 2/t n)))*cross2 k (A n) (C n))) / P = shadow k (R n)/t n
    rw [fac,vfac]
    have hp : P ≠ 0 := hn
    have hh : P * shadow k (R n) = 4*P*cross2 k y y +
      2*((-4*h n*y 2-((A n) 2)^2+((C n) 2)^2)*cross2 k (A n) (A n) +
        2*(⟪A n,C n⟫-(A n) 2*(C n) 2)*cross2 k (A n) (C n)) := he
    apply (div_eq_div_iff hp (ht n).ne').mpr
    rw [mul_comm (shadow k (R n)) P,hh]
    field_simp [(ht n).ne'] <;> ring

end Sphere.Work.M571
