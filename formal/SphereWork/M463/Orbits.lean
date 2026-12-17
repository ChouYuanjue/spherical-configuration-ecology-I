import SphereWork.M463.Frame

/-!
# M463 的轨道计数

完整群为 `C2 = {id, hz}` 时，每条轨道是 `{x, hz x}`，竖直轴上的点自成一条轨道。
用 `key` 在每条轨道中取定代表元，按题面给定的次序列出轨道长度。
另给出两条点数论证：七点时竖直轴被反向元素翻转导致矛盾，以及中心反演给出对跖点对。

按次序列出轨道代表元的通用引理、`no_seven_involution` 与 `rotate` 改写自基线 e134132 中
已合并的 `SphereProofs/M462.lean`（同属本项目，CC BY-NC 4.0），这里重新陈述，不依赖该文件。
-/

noncomputable section
open scoped RealInnerProductSpace
open Classical

namespace Sphere.Work.M463
open Sphere Sphere.Tasks

variable {n : ℕ} {X Y : Points n} {G : Set (E → E)}

/-! ## 按指定次序列出轨道代表元 -/

/-- 代表元集合中长度为 `k` 的轨道个数。 -/
def count (R : Finset E) (w : E → ℕ) (k : ℕ) := (R.filter (fun x => w x = k)).card

theorem enumerate (R : Finset E) (w : E → ℕ) (L : List ℕ)
    (h : ∀ k, count R w k = L.count k) :
    ∃ p : Fin L.length → E, Function.Injective p ∧
      (∀ i, p i ∈ R ∧ w (p i) = L.get i) ∧ ∀ x ∈ R, ∃ i, p i = x := by
  induction L generalizing R with
  | nil =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro x hx
    have he : 0 < count R w (w x) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    rw [h, List.count_nil] at he
    exact (lt_irrefl _ he).elim
  | cons k L ih =>
    have he : 0 < count R w k := by simp [h]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp he
    obtain ⟨hr, hw⟩ := Finset.mem_filter.mp ha
    have h' (j : ℕ) : count (R.erase a) w j = L.count j := by
      have hc := h j
      rw [List.count_cons] at hc
      unfold count at hc ⊢
      rw [Finset.filter_erase]
      by_cases e : k = j
      · subst j
        rw [Finset.card_erase_of_mem ha, hc]
        simp
      · rw [Finset.erase_eq_of_notMem (by simp [hw, e]), hc]
        simp [e]
    obtain ⟨p, hp, hw', hf⟩ := ih _ h'
    have hn : a ∉ Set.range p := by
      rintro ⟨i, rfl⟩
      exact (Finset.mem_erase.mp (hw' i).1).1 rfl
    refine ⟨Fin.cons a p, Fin.cons_injective_iff.mpr ⟨hn, hp⟩, ?_, ?_⟩
    · intro i
      change Fin (L.length + 1) at i
      cases i using Fin.cases with
      | zero => exact ⟨hr, hw⟩
      | succ i => exact ⟨(Finset.mem_erase.mp (hw' i).1).2, (hw' i).2⟩
    · intro x hx
      by_cases e : x = a
      · exact ⟨0, e.symm⟩
      obtain ⟨i, hi⟩ := hf x (Finset.mem_erase.mpr ⟨e, hx⟩)
      exact ⟨i.succ, hi⟩

/-- 点集的有限支撑。 -/
def support (X : Points n) : Finset E := Finset.univ.image X
/-- 轨道代表元。 -/
def reps (X : Points n) (q : E → E) := (support X).image q

theorem mem_support {x : E} : x ∈ support X ↔ x ∈ Set.range X := by
  simp [support, Set.mem_range]

theorem mem_reps {q : E → E} {x : E} :
    x ∈ reps X q ↔ ∃ y ∈ Set.range X, q y = x := by
  simp only [reps, Finset.mem_image, mem_support]

theorem table (q : E → E) (w : E → ℕ)
    (h₁ : ∀ x ∈ reps X q, x ∈ Set.range X)
    (h₂ : ∀ x ∈ reps X q, ∀ y, y ∈ orbit G x ↔ q y = x)
    (h₃ : ∀ x ∈ reps X q, (orbit G x).ncard = w x)
    (L : List ℕ) (h : ∀ k, count (reps X q) w k = L.count k) :
    OrbitSizes X G L := by
  obtain ⟨p, hp, hw, hf⟩ := enumerate _ _ _ h
  refine ⟨p, fun i => ⟨h₁ _ (hw i).1, (h₃ _ (hw i).1).trans (hw i).2⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hf _ (mem_reps.mpr ⟨x, hx, rfl⟩)
  refine ⟨i, (h₂ _ (hw i).1 x).mpr hi.symm, ?_⟩
  intro j hj
  exact hp (((h₂ _ (hw j).1 _).mp hj).symm.trans hi.symm)

theorem sum_slice (q : E → E) (w : E → ℕ)
    (h : ∀ x ∈ reps X q, ((support X).filter (fun y => q y = x)).card = w x)
    (P : E → Prop) [DecidablePred P] (hp : ∀ y, P (q y) ↔ P y) :
    {x | x ∈ Set.range X ∧ P x}.ncard = ∑ x ∈ reps X q, if P x then w x else 0 := by
  have e : {x | x ∈ Set.range X ∧ P x} = (↑((support X).filter P) : Set E) := by
    ext y
    simp [mem_support]
  have f : ∀ i ∈ support X, q i ∈ reps X q :=
    fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
  rw [e]
  simp only [Set.ncard_coe_finset]
  rw [Finset.card_filter, ← Finset.sum_fiberwise_of_maps_to f]
  refine Finset.sum_congr rfl fun x hx => ?_
  have g : (∑ i ∈ (support X).filter (fun y => q y = x), if P i then 1 else 0) =
      ∑ _i ∈ (support X).filter (fun y => q y = x), if P x then 1 else 0 := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← (Finset.mem_filter.mp hy).2]
    simp [hp]
  rw [g, Finset.sum_const, h x hx]
  split <;> simp

theorem fib_card (q : E → E) (w : E → ℕ)
    (h₁ : ∀ x ∈ reps X q, x ∈ Set.range X)
    (h₂ : ∀ x ∈ reps X q, ∀ y, y ∈ orbit (FullGroup X) x ↔ q y = x)
    (h₃ : ∀ x ∈ reps X q, (orbit (FullGroup X) x).ncard = w x)
    (x : E) (hx : x ∈ reps X q) :
    ((support X).filter (fun y => q y = x)).card = w x := by
  have e : (↑((support X).filter (fun y => q y = x)) : Set E) = orbit (FullGroup X) x := by
    ext y
    rw [Finset.mem_coe, Finset.mem_filter, mem_support, h₂ _ hx]
    refine ⟨And.right, fun he => ⟨?_, he⟩⟩
    obtain ⟨g, hg, rfl⟩ := (h₂ _ hx y).mpr he
    exact hg.2 ▸ Set.mem_image_of_mem g (h₁ x hx)
  rw [← h₃ _ hx, ← e]
  simp only [Set.ncard_coe_finset]

/-! ## 半转的轨道 -/

/-- 轨道 `{x, hz x}` 的代表元：取前两坐标按字典序非负的一个。 -/
def key (v : E) : E := if 0 < v 0 ∨ (v 0 = 0 ∧ 0 ≤ v 1) then v else hz v
/-- 轨道长度：竖直轴上为一，其余为二。 -/
def size (v : E) : ℕ := if v 0 = 0 ∧ v 1 = 0 then 1 else 2

theorem hz0 (v : E) : (hz v) 0 = -v 0 := rfl
theorem hz1 (v : E) : (hz v) 1 = -v 1 := rfl
theorem hz2 (v : E) : (hz v) 2 = v 2 := rfl

theorem hz_fixed {v : E} (h0 : v 0 = 0) (h1 : v 1 = 0) : hz v = v := by
  apply ext3 <;> simp [hz0, hz1, hz2, h0, h1]

theorem orbit_C2 (x : E) : orbit C2 x = {x, hz x} := by
  ext y
  rw [standard_C2]
  change (∃ g, (g = id ∨ g = hz) ∧ g x = y) ↔ y = x ∨ y = hz x
  constructor
  · rintro ⟨g, (rfl | rfl), rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨id, Or.inl rfl, rfl⟩
    · exact ⟨hz, Or.inr rfl, rfl⟩

theorem key_cases (y : E) : key y = y ∨ key y = hz y := by
  unfold key; split_ifs <;> simp

theorem key_hz (y : E) : key (hz y) = key y := by
  by_cases a : 0 < y 0 ∨ (y 0 = 0 ∧ 0 ≤ y 1)
  · by_cases b : 0 < (hz y) 0 ∨ ((hz y) 0 = 0 ∧ 0 ≤ (hz y) 1)
    · rw [hz0, hz1] at b
      have h0 : y 0 = 0 := by rcases a with a | a <;> rcases b with b | b <;> linarith
      have h1 : y 1 = 0 := by rcases a with a | a <;> rcases b with b | b <;> linarith
      rw [hz_fixed h0 h1]
    · simp only [key, ite_eq_left a, ite_eq_right b, hz_hz]
  · have a1 : ¬0 < y 0 := fun h => a (Or.inl h)
    have a2 : ¬(y 0 = 0 ∧ 0 ≤ y 1) := fun h => a (Or.inr h)
    have b : 0 < (hz y) 0 ∨ ((hz y) 0 = 0 ∧ 0 ≤ (hz y) 1) := by
      rw [hz0, hz1]
      by_cases h0 : y 0 = 0
      · right
        have h1 : y 1 < 0 := not_le.mp (fun h => a2 ⟨h0, h⟩)
        exact ⟨by rw [h0]; ring, by linarith⟩
      · left
        have : y 0 < 0 := lt_of_le_of_ne (not_lt.mp a1) h0
        linarith
    simp only [key, ite_eq_right a, ite_eq_left b]

theorem key_eq (x y : E) : y ∈ orbit C2 x ↔ key y = key x := by
  rw [orbit_C2]
  change y = x ∨ y = hz x ↔ key y = key x
  constructor
  · rintro (rfl | rfl)
    · rfl
    · exact key_hz x
  · intro h
    rcases key_cases y with hy | hy <;> rcases key_cases x with hx | hx <;>
      rw [hy, hx] at h
    · left; exact h
    · right; exact h
    · right; rw [← h, hz_hz]
    · left; rw [← hz_hz y, h, hz_hz]

theorem orb_card (x : E) : (orbit C2 x).ncard = size x := by
  rw [orbit_C2]
  by_cases h : x 0 = 0 ∧ x 1 = 0
  · rw [hz_fixed h.1 h.2]; simp [size, h]
  · have e : x ≠ hz x := by
      intro eq
      apply h
      have q0 : x 0 = -x 0 := congrArg (fun p : E => p 0) eq
      have q1 : x 1 = -x 1 := congrArg (fun p : E => p 1) eq
      constructor <;> linarith
    simp [Set.ncard_insert_of_notMem, e, size, h]

theorem key_idem (y : E) : key (key y) = key y := by
  rcases key_cases y with h | h
  · rw [h, h]
  · rw [h, key_hz]; exact h

theorem representative (hg : FullGroup Y = C2) (x : E) (hx : x ∈ reps Y key) :
    x ∈ Set.range Y ∧ key x = x := by
  obtain ⟨y, hy, rfl⟩ := mem_reps.mp hx
  obtain ⟨g, hg1, hgy⟩ := (key_eq y (key y)).2 (key_idem y)
  rw [← hg] at hg1
  exact ⟨hgy ▸ (hg1.2 ▸ Set.mem_image_of_mem g hy), key_idem y⟩

theorem classes (hg : FullGroup Y = C2) :
    (∀ x ∈ reps Y key, x ∈ Set.range Y) ∧
    (∀ x ∈ reps Y key, ∀ y, y ∈ orbit (FullGroup Y) x ↔ key y = x) ∧
    (∀ x ∈ reps Y key, (orbit (FullGroup Y) x).ncard = size x) := by
  refine ⟨fun x hx => (representative hg x hx).1, ?_, ?_⟩
  · intro x hx y; rw [hg, key_eq, (representative hg x hx).2]
  · intro x _; rw [hg, orb_card]

/-- 竖直轴上的点。 -/
def level (Y : Points n) : Set E := {x | x ∈ Set.range Y ∧ (x 0 = 0 ∧ x 1 = 0)}
/-- 长度为 `k` 的轨道个数。 -/
def mult (Y : Points n) := count (reps Y key) size

theorem stats (hc : Configuration Y) (hg : FullGroup Y = C2) :
    (level Y).ncard = mult Y 1 ∧ mult Y 1 + 2 * mult Y 2 = n := by
  obtain ⟨h₁, h₂, h₃⟩ := classes hg
  have H := fib_card _ _ h₁ h₂ h₃
  have ht := sum_slice key size H (fun _ => True) (fun y => Iff.rfl)
  simp only [and_true, Set.ofPred_mem_eq, ite_true, Set.ncard_range_of_injective hc.1,
    Nat.card_eq_fintype_card, Fintype.card_fin] at ht
  have hp (y : E) : (key y 0 = 0 ∧ key y 1 = 0) ↔ (y 0 = 0 ∧ y 1 = 0) := by
    rcases key_cases y with h | h
    · rw [h]
    · rw [h, hz0, hz1, neg_eq_zero, neg_eq_zero]
  have ha := sum_slice key size H (fun x => x 0 = 0 ∧ x 1 = 0) hp
  dsimp only [level, mult, count]
  constructor
  · rw [ha, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x 0 = 0 ∧ x 1 = 0 <;> simp [size, h]
  · rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ ht.symm
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x 0 = 0 ∧ x 1 = 0 <;> simp [size, h]

theorem from_stats (hg : FullGroup Y = C2) (L : List ℕ)
    (hall : ∀ k ∈ L, k = 1 ∨ k = 2)
    (h₁ : mult Y 1 = L.count 1) (h₂ : mult Y 2 = L.count 2) :
    OrbitSizes Y (FullGroup Y) L := by
  obtain ⟨h, j, r⟩ := classes hg
  refine table _ _ h j r L ?_
  intro k
  by_cases hk : k = 1 ∨ k = 2
  · rcases hk with rfl | rfl
    · exact h₁
    · exact h₂
  · have hn : k ∉ L := fun e => hk (hall k e)
    have hz' (x : E) : size x ≠ k := by
      rintro rfl; apply hk; by_cases a : x 0 = 0 ∧ x 1 = 0 <;> simp [size, a]
    simp [count, hz', List.count_eq_zero_of_not_mem hn]

/-! ## 竖直轴上至多两点 -/

/-- 北极。 -/
def north : E := xyz 0 0 1

theorem level_sub (hc : Configuration Y) : level Y ⊆ {north, -north} := by
  rintro x ⟨⟨i, rfl⟩, h0, h1⟩
  have hn := norm_sq_coord (Y i)
  rw [hc.2 i, h0, h1] at hn
  have h2 : (Y i 2 - 1) * (Y i 2 + 1) = 0 := by nlinarith [hn]
  rcases mul_eq_zero.mp h2 with e | e
  · left
    apply ext3
    · simp [north, xyz_apply0, h0]
    · simp [north, xyz_apply1, h1]
    · simp only [north, xyz_apply2]; linarith
  · right
    apply ext3
    · simp [north, xyz_apply0, h0]
    · simp [north, xyz_apply1, h1]
    · simp only [north, xyz_apply2, PiLp.neg_apply]; linarith

theorem north_ne : north ≠ -north := by
  intro e
  have q := congrArg (fun v : E => v 2) e
  simp [north, xyz_apply2] at q
  linarith

theorem level_le (hc : Configuration Y) : (level Y).ncard ≤ 2 := by
  calc (level Y).ncard ≤ ({north, -north} : Set E).ncard :=
        Set.ncard_le_ncard (level_sub hc) (Set.toFinite _)
    _ = 2 := Set.ncard_pair north_ne

theorem level_two (hc : Configuration Y) (h : (level Y).ncard = 2) : hasOpposite Y := by
  have he : level Y = {north, -north} :=
    Set.eq_of_subset_of_ncard_le (level_sub hc)
      (by rw [Set.ncard_pair north_ne, h]) (Set.toFinite _)
  have hn : north ∈ level Y := by rw [he]; simp
  have hs : -north ∈ level Y := by rw [he]; simp
  obtain ⟨⟨i, hi⟩, _⟩ := hn
  obtain ⟨⟨j, hj⟩, _⟩ := hs
  refine ⟨i, j, ?_, by rw [hi, hj, neg_neg]⟩
  rintro rfl
  exact north_ne (hi.symm.trans hj)

theorem seven_sizes {Y : Points 7} (hc : Configuration Y) (hg : FullGroup Y = C2) :
    OrbitSizes Y (FullGroup Y) [1, 2, 2, 2] := by
  obtain ⟨e, tot⟩ := stats hc hg
  have lim := level_le hc
  have h1 : mult Y 1 = 1 := by omega
  have h2 : mult Y 2 = 3 := by omega
  exact from_stats hg _ (by simp) (by simp [h1]) (by simp [h2])

theorem eight_sizes {Y : Points 8} (hc : Configuration Y) (hn : ¬hasOpposite Y)
    (hg : FullGroup Y = C2) : OrbitSizes Y (FullGroup Y) [2, 2, 2, 2] := by
  obtain ⟨e, tot⟩ := stats hc hg
  have lim := level_le hc
  have h1 : mult Y 1 = 0 := by
    have hne : (level Y).ncard ≠ 2 := fun h => hn (level_two hc h)
    omega
  have h2 : mult Y 2 = 4 := by omega
  exact from_stats hg _ (by simp) (by simp [h1]) (by simp [h2])

/-! ## 两条点数论证 -/

theorem no_seven_involution (f : Fin 7 → Fin 7)
    (hf : ∀ i, f (f i) = i) (hne : ∀ i, f i ≠ i) : False := by
  let A := Finset.univ.filter (fun i : Fin 7 => i < f i)
  let B := Finset.univ.filter (fun i : Fin 7 => f i < i)
  have memA (i : Fin 7) : i ∈ A ↔ i < f i := by simp [A]
  have memB (i : Fin 7) : i ∈ B ↔ f i < i := by simp [B]
  have hcard : A.card = B.card := by
    apply Finset.card_bij (fun i _ => f i)
    · intro i hi; apply (memB _).2; simpa only [hf] using (memA _).1 hi
    · intro i hi j hj hij; simpa only [hf] using congrArg f hij
    · intro j hj; refine ⟨f j, (memA _).2 ?_, hf j⟩
      simpa only [hf] using (memB _).1 hj
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun i ha hb =>
    (not_lt_of_ge ((memA i).1 ha).le) ((memB i).1 hb)
  have hun : A ∪ B = Finset.univ := by
    ext i; simp only [Finset.mem_union, memA, memB, Finset.mem_univ, iff_true]
    exact lt_or_gt_of_ne (Ne.symm (hne i))
  have hsum := Finset.card_union_of_disjoint hdis
  rw [hun] at hsum
  have hseven : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  omega

/-- 七点时，若某个保持点集的变换把竖直轴上的点送到其反点，则得到 `Fin 7` 上
没有不动点的对合，矛盾。 -/
theorem seven_flip {Y : Points 7} (hc : Configuration Y) (h : properPart Y = C2)
    (U : O) (hu : Preserves Y U) (hax : ∀ x : E, x 0 = 0 → x 1 = 0 → U x = -x) : False := by
  let pr : E → E := fun y => if y 0 = 0 ∧ y 1 = 0 then -y else hz y
  have mem (i : Fin 7) : pr (Y i) ∈ Set.range Y := by
    by_cases hp : (Y i) 0 = 0 ∧ (Y i) 1 = 0
    · simp only [pr, ite_eq_left hp]
      rw [← hax _ hp.1 hp.2]
      exact pres_mem hu ⟨i, rfl⟩
    · simp only [pr, ite_eq_right hp]
      exact pres_mem (hz_pres h) ⟨i, rfl⟩
  have invol (y : E) : pr (pr y) = y := by
    by_cases hp : y 0 = 0 ∧ y 1 = 0
    · have hq : (-y) 0 = 0 ∧ (-y) 1 = 0 := by
        simp only [PiLp.neg_apply, hp.1, hp.2, neg_zero, and_self]
      simp only [pr, ite_eq_left hp, ite_eq_left hq, neg_neg]
    · have hq : ¬((hz y) 0 = 0 ∧ (hz y) 1 = 0) := by
        rw [hz0, hz1, neg_eq_zero, neg_eq_zero]; exact hp
      simp only [pr, ite_eq_right hp, ite_eq_right hq, hz_hz]
  have nofix (y : E) (hy : ‖y‖ = 1) : pr y ≠ y := by
    intro e
    by_cases hp : y 0 = 0 ∧ y 1 = 0
    · simp only [pr, ite_eq_left hp] at e
      have hz : y = 0 := by
        have h2 : (2 : ℝ) • y = 0 := by
          rw [two_smul]
          nth_rewrite 1 [← e]
          exact neg_add_cancel y
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hz, norm_zero] at hy
      norm_num at hy
    · simp only [pr, ite_eq_right hp] at e
      apply hp
      have q0 : -y 0 = y 0 := by rw [← hz0, e]
      have q1 : -y 1 = y 1 := by rw [← hz1, e]
      constructor <;> linarith
  choose f hf using mem
  apply no_seven_involution f
  · intro i
    apply hc.1
    rw [hf, hf, invol]
  · intro i e
    apply nofix (Y i) (hc.2 i)
    rw [← hf, e]

/-- 中心反演保持点集时出现对跖点对。 -/
theorem neg_opposite {Y : Points n} (hc : Configuration Y)
    (hp : Preserves Y (fun x => -x)) (i : Fin n) : hasOpposite Y := by
  obtain ⟨j, hj⟩ := pres_mem hp ⟨i, rfl⟩
  refine ⟨j, i, ?_, hj⟩
  rintro rfl
  have h2 : (2 : ℝ) • Y j = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hj]
    exact neg_add_cancel (Y j)
  have hz : Y j = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hu := hc.2 j
  rw [hz, norm_zero] at hu
  norm_num at hu

/-- 旋转后仍可实现。 -/
theorem rotate (Q : O) (hr : Realizable X) : Realizable (fun i => Q (X i)) := by
  obtain ⟨V, hv, hm⟩ := hr
  refine ⟨V, hv, ⟨fun _ _ he => hm.1.1 (Q.injective he),
    fun i => (Q.norm_map _).trans (hm.1.2 i)⟩, ?_⟩
  intro Z hz
  have eq : Energy (chord V) (fun i => Q (X i)) = Energy (chord V) X := by
    simp only [Energy, chord, ← Q.map_sub, Q.norm_map]
  rw [eq]
  exact hm.2 Z hz

end Sphere.Work.M463
