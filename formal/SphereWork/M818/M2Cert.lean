import Mathlib

set_option maxRecDepth 100000

noncomputable section

namespace Sphere.Proofs.M818M2Cert

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
lemma sqrt2_pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

/-- Positivity of a rational pair `a + b√2`. -/
lemma pair_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a + b*Real.sqrt 2 := by positivity
lemma pair_pos_neg {a b : ℝ} (ha : 0 < a) (hb : b < 0) (h : 2*b^2 < a^2) : 0 < a + b*Real.sqrt 2 := by
  by_contra hle
  have hbn : 0 ≤ -b := by linarith
  have hc : 0 ≤ (-b) * Real.sqrt 2 := mul_nonneg hbn (le_of_lt sqrt2_pos)
  have h1 : a ≤ (-b) * Real.sqrt 2 := by nlinarith
  have h2 : a ^ 2 ≤ ((-b) * Real.sqrt 2)^2 := pow_le_pow_left₀ ha.le h1 2
  rw [mul_pow, sqrt2_sq] at h2
  nlinarith
lemma pair_pos_neg2 {a b : ℝ} (ha : a < 0) (hb : 0 < b) (h : a^2 < 2*b^2) : 0 < a + b*Real.sqrt 2 := by
  by_contra hle
  have hb2 : 0 ≤ b * Real.sqrt 2 := mul_nonneg hb.le (le_of_lt sqrt2_pos)
  have h1 : b * Real.sqrt 2 ≤ -a := by nlinarith
  have h2 : (b * Real.sqrt 2)^2 ≤ (-a)^2 := pow_le_pow_left₀ hb2 h1 2
  rw [mul_pow, sqrt2_sq] at h2
  nlinarith

/-- If all Bernstein coefficients of a polynomial on `[a,b]` are positive, the polynomial is positive. -/
lemma bernstein_pos {d : ℕ} {a b x p : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    (c : ℕ → ℝ) (hc : ∀ k, k ≤ d → 0 < c k)
    (hid : (b - a)^d * p =
      ∑ k ∈ Finset.range (d+1), c k * (Nat.choose d k : ℝ) * (x-a)^k * (b-x)^(d-k)) :
    0 < p := by
  obtain ⟨hxa, hxb⟩ := hx
  have hba : 0 < b - a := by linarith
  have hnonneg : ∀ k ∈ Finset.range (d+1), 0 ≤ c k * (Nat.choose d k : ℝ) * (x-a)^k * (b-x)^(d-k) := by
    intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : 0 ≤ x - a := by linarith
    have h2 : 0 ≤ b - x := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (hc k hkd).le (Nat.cast_nonneg _)) (pow_nonneg h1 _)) (pow_nonneg h2 _)
  have hstrict : 0 < ∑ k ∈ Finset.range (d+1), c k * (Nat.choose d k : ℝ) * (x-a)^k * (b-x)^(d-k) := by
    by_cases hlt : x < b
    · have hmem : 0 ∈ Finset.range (d+1) := by simp
      have hpos0 : 0 < c 0 * (Nat.choose d 0 : ℝ) * (x-a)^0 * (b-x)^(d-0) := by
        have hc0 := hc 0 (Nat.zero_le d)
        have hbxp : 0 < b - x := by linarith
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero]
        exact mul_pos hc0 (pow_pos hbxp d)
      exact Finset.sum_pos' hnonneg ⟨0, hmem, hpos0⟩
    · have hxeq : x = b := by linarith
      subst x
      have hmem : d ∈ Finset.range (d+1) := by simp
      have hposd : 0 < c d * (Nat.choose d d : ℝ) * (b-a)^d * (b-b)^(d-d) := by
        have hcd := hc d le_rfl
        have hxap : 0 < b - a := by linarith
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, sub_self]
        exact mul_pos hcd (pow_pos hxap d)
      exact Finset.sum_pos' hnonneg ⟨d, hmem, hposd⟩
  have hprod : 0 < (b-a)^d * p := by rw [hid]; exact hstrict
  exact pos_of_mul_pos_right hprod (pow_nonneg hba.le d)

def X1 (q : ℝ) : ℝ := ((8 : ℝ) + (-16 : ℝ) * q) + ((4 : ℝ) + (-4 : ℝ) * q) * Real.sqrt 2

def X2 (q : ℝ) : ℝ := ((12 : ℝ) + (8 : ℝ) * q + (-52 : ℝ) * q^2) + ((16 : ℝ) + (-48 : ℝ) * q + (32 : ℝ) * q^2) * Real.sqrt 2

def X3 (q : ℝ) : ℝ := ((72 : ℝ) + (-264 : ℝ) * q + (504 : ℝ) * q^2 + (-440 : ℝ) * q^3) + ((20 : ℝ) + (36 : ℝ) * q + (-228 : ℝ) * q^2 + (172 : ℝ) * q^3) * Real.sqrt 2

def X4 (q : ℝ) : ℝ := ((56 : ℝ) + (160 : ℝ) * q + (-1200 : ℝ) * q^2 + (2720 : ℝ) * q^3 + (-2248 : ℝ) * q^4) + ((160 : ℝ) + (-704 : ℝ) * q + (1920 : ℝ) * q^2 + (-2880 : ℝ) * q^3 + (1504 : ℝ) * q^4) * Real.sqrt 2

def X5 (q : ℝ) : ℝ := ((720 : ℝ) + (-3760 : ℝ) * q + (11680 : ℝ) * q^2 + (-22240 : ℝ) * q^3 + (26000 : ℝ) * q^4 + (-14448 : ℝ) * q^5) + ((56 : ℝ) + (360 : ℝ) * q + (-2640 : ℝ) * q^2 + (10320 : ℝ) * q^3 + (-17000 : ℝ) * q^4 + (8904 : ℝ) * q^5) * Real.sqrt 2

def X6 (q : ℝ) : ℝ := ((-16 : ℝ) + (2016 : ℝ) * q + (-11760 : ℝ) * q^2 + (57920 : ℝ) * q^3 + (-138480 : ℝ) * q^4 + (164832 : ℝ) * q^5 + (-82704 : ℝ) * q^6) + ((1632 : ℝ) + (-9984 : ℝ) * q + (33120 : ℝ) * q^2 + (-70400 : ℝ) * q^3 + (118560 : ℝ) * q^4 + (-130560 : ℝ) * q^5 + (57632 : ℝ) * q^6) * Real.sqrt 2

def X7 (q : ℝ) : ℝ := ((7392 : ℝ) + (-52192 : ℝ) * q + (184800 : ℝ) * q^2 + (-417760 : ℝ) * q^3 + (823200 : ℝ) * q^4 + (-1269408 : ℝ) * q^5 + (1192352 : ℝ) * q^6 + (-501152 : ℝ) * q^7) + ((-528 : ℝ) + (6384 : ℝ) * q + (-29904 : ℝ) * q^2 + (143920 : ℝ) * q^3 + (-421680 : ℝ) * q^4 + (787920 : ℝ) * q^5 + (-828912 : ℝ) * q^6 + (342800 : ℝ) * q^7) * Real.sqrt 2

def X8 (q : ℝ) : ℝ := ((-4128 : ℝ) + (40192 : ℝ) * q + (-172928 : ℝ) * q^2 + (711424 : ℝ) * q^3 + (-2224320 : ℝ) * q^4 + (5442304 : ℝ) * q^5 + (-8688512 : ℝ) * q^6 + (7703808 : ℝ) * q^7 + (-2938912 : ℝ) * q^8) + ((16640 : ℝ) + (-133632 : ℝ) * q + (512512 : ℝ) * q^2 + (-1229312 : ℝ) * q^3 + (2544640 : ℝ) * q^4 + (-4619776 : ℝ) * q^5 + (6454784 : ℝ) * q^6 + (-5617152 : ℝ) * q^7 + (2071296 : ℝ) * q^8) * Real.sqrt 2

def X9 (q : ℝ) : ℝ := ((74304 : ℝ) + (-669888 : ℝ) * q + (2813184 : ℝ) * q^2 + (-7262976 : ℝ) * q^3 + (15232896 : ℝ) * q^4 + (-29183616 : ℝ) * q^5 + (50733312 : ℝ) * q^6 + (-65836800 : ℝ) * q^7 + (50978880 : ℝ) * q^8 + (-17403584 : ℝ) * q^9) + ((-12320 : ℝ) + (120096 : ℝ) * q + (-526464 : ℝ) * q^2 + (1873536 : ℝ) * q^3 + (-5616576 : ℝ) * q^4 + (15680448 : ℝ) * q^5 + (-32667264 : ℝ) * q^6 + (44836992 : ℝ) * q^7 + (-35896608 : ℝ) * q^8 + (12208160 : ℝ) * q^9) * Real.sqrt 2

def D2 (q : ℝ) : ℝ := ((-512 : ℝ) + (4608 : ℝ) * q + (-6912 : ℝ) * q^2 + (-15616 : ℝ) * q^3 + (46336 : ℝ) * q^4 + (-36096 : ℝ) * q^5) + ((-192 : ℝ) + (2880 : ℝ) * q + (-12416 : ℝ) * q^2 + (28032 : ℝ) * q^3 + (-37568 : ℝ) * q^4 + (19264 : ℝ) * q^5) * Real.sqrt 2

def D3 (q : ℝ) : ℝ := ((-4608 : ℝ) + (56640 : ℝ) * q + (-170112 : ℝ) * q^2 + (-7744 : ℝ) * q^3 + (1104640 : ℝ) * q^4 + (-2749248 : ℝ) * q^5 + (3004288 : ℝ) * q^6 + (-1364928 : ℝ) * q^7) + ((-1280 : ℝ) + (27584 : ℝ) * q + (-150912 : ℝ) * q^2 + (542272 : ℝ) * q^3 + (-1469952 : ℝ) * q^4 + (2585664 : ℝ) * q^5 + (-2529152 : ℝ) * q^6 + (995776 : ℝ) * q^7) * Real.sqrt 2

def D4 (q : ℝ) : ℝ := ((-40960 : ℝ) + (605696 : ℝ) * q + (-2648064 : ℝ) * q^2 + (3211264 : ℝ) * q^3 + (16152576 : ℝ) * q^4 + (-88626176 : ℝ) * q^5 + (208652288 : ℝ) * q^6 + (-276615168 : ℝ) * q^7 + (201050112 : ℝ) * q^8 + (-63838720 : ℝ) * q^9) + ((-7168 : ℝ) + (253440 : ℝ) * q + (-1853440 : ℝ) * q^2 + (8941568 : ℝ) * q^3 + (-33325056 : ℝ) * q^4 + (90594304 : ℝ) * q^5 + (-168605696 : ℝ) * q^6 + (202637312 : ℝ) * q^7 + (-142042112 : ℝ) * q^8 + (43406848 : ℝ) * q^9) * Real.sqrt 2

def D5 (q : ℝ) : ℝ := ((-368640 : ℝ) + (6191360 : ℝ) * q + (-34362880 : ℝ) * q^2 + (67600640 : ℝ) * q^3 + (233871360 : ℝ) * q^4 + (-2109607424 : ℝ) * q^5 + (7492312064 : ℝ) * q^6 + (-16275863040 : ℝ) * q^7 + (23213864960 : ℝ) * q^8 + (-21421116160 : ℝ) * q^9 + (11678534144 : ℝ) * q^10 + (-2884610816 : ℝ) * q^11) + ((-28672 : ℝ) + (2226432 : ℝ) * q + (-22305280 : ℝ) * q^2 + (138548480 : ℝ) * q^3 + (-647485440 : ℝ) * q^4 + (2325185024 : ℝ) * q^5 + (-6268361728 : ℝ) * q^6 + (12293808640 : ℝ) * q^7 + (-16889784320 : ℝ) * q^8 + (15370487040 : ℝ) * q^9 + (-8337234432 : ℝ) * q^10 + (2034944256 : ℝ) * q^11) * Real.sqrt 2

def D6 (q : ℝ) : ℝ := ((-3342336 : ℝ) + (61984768 : ℝ) * q + (-403648512 : ℝ) * q^2 + (917278720 : ℝ) * q^3 + (4419973120 : ℝ) * q^4 + (-47509438464 : ℝ) * q^5 + (216404140032 : ℝ) * q^6 + (-638262894592 : ℝ) * q^7 + (1329832452096 : ℝ) * q^8 + (-1994509332480 : ℝ) * q^9 + (2121792163840 : ℝ) * q^10 + (-1526701535232 : ℝ) * q^11 + (668526030848 : ℝ) * q^12 + (-135100702720 : ℝ) * q^13) + ((16384 : ℝ) + (18738176 : ℝ) * q + (-257064960 : ℝ) * q^2 + (2021967872 : ℝ) * q^3 + (-11622277120 : ℝ) * q^4 + (52028187648 : ℝ) * q^5 + (-181273722880 : ℝ) * q^6 + (482939121664 : ℝ) * q^7 + (-966478725120 : ℝ) * q^8 + (1425692554240 : ℝ) * q^9 + (-1505835548672 : ℝ) * q^10 + (1079861151744 : ℝ) * q^11 + (-472163573760 : ℝ) * q^12 + (95069174784 : ℝ) * q^13) * Real.sqrt 2

def D7 (q : ℝ) : ℝ := ((-30277632 : ℝ) + (610272256 : ℝ) * q + (-4425623552 : ℝ) * q^2 + (9362906112 : ℝ) * q^3 + (94270009344 : ℝ) * q^4 + (-1038766783488 : ℝ) * q^5 + (5602179344384 : ℝ) * q^6 + (-20509446669312 : ℝ) * q^7 + (55313769799680 : ℝ) * q^8 + (-112953375216640 : ℝ) * q^9 + (175394139318272 : ℝ) * q^10 + (-204721681927168 : ℝ) * q^11 + (174545353256960 : ℝ) * q^12 + (-102886296024064 : ℝ) * q^13 + (37557752633344 : ℝ) * q^14 + (-6412004953088 : ℝ) * q^15) + ((2162688 : ℝ) + (152118272 : ℝ) * q + (-2856777728 : ℝ) * q^2 + (28185873408 : ℝ) * q^3 + (-198380564480 : ℝ) * q^4 + (1082638255104 : ℝ) * q^5 + (-4636273510400 : ℝ) * q^6 + (15498143779840 : ℝ) * q^7 + (-40251822284800 : ℝ) * q^8 + (80886018296832 : ℝ) * q^9 + (-124728656955392 : ℝ) * q^10 + (145144527668224 : ℝ) * q^11 + (-123588769296384 : ℝ) * q^12 + (72804364372992 : ℝ) * q^13 + (-26566804764672 : ℝ) * q^14 + (4529531626496 : ℝ) * q^15) * Real.sqrt 2

def D8 (q : ℝ) : ℝ := ((-272629760 : ℝ) + (5902163968 : ℝ) * q + (-45669482496 : ℝ) * q^2 + (60529049600 : ℝ) * q^3 + (1966543667200 : ℝ) * q^4 + (-21847327932416 : ℝ) * q^5 + (134631781236736 : ℝ) * q^6 + (-584804191305728 : ℝ) * q^7 + (1923473715691520 : ℝ) * q^8 + (-4931945518710784 : ℝ) * q^9 + (9969906913705984 : ℝ) * q^10 + (-15897702981959680 : ℝ) * q^11 + (19827740310568960 : ℝ) * q^12 + (-18985716756414464 : ℝ) * q^13 + (13503470566178816 : ℝ) * q^14 + (-6731611889336320 : ℝ) * q^15 + (2102277974589440 : ℝ) * q^16 + (-309997068034048 : ℝ) * q^17) + ((33816576 : ℝ) + (1202634752 : ℝ) * q + (-31111053312 : ℝ) * q^2 + (381106192384 : ℝ) * q^3 + (-3251178635264 : ℝ) * q^4 + (21247086952448 : ℝ) * q^5 + (-108698922450944 : ℝ) * q^6 + (437753775587328 : ℝ) * q^7 + (-1394140900032512 : ℝ) * q^8 + (3524916439252992 : ℝ) * q^9 + (-7081937066196992 : ℝ) * q^10 + (11262398200610816 : ℝ) * q^11 + (-14030347450384384 : ℝ) * q^12 + (13427880019886080 : ℝ) * q^13 + (-9548430608367616 : ℝ) * q^14 + (4759422782996480 : ℝ) * q^15 + (-1486217446359040 : ℝ) * q^16 + (219054035550208 : ℝ) * q^17) * Real.sqrt 2

def D9 (q : ℝ) : ℝ := ((-2434793472 : ℝ) + (55981346816 : ℝ) * q + (-442170925056 : ℝ) * q^2 + (-229932281856 : ℝ) * q^3 + (38337469415424 : ℝ) * q^4 + (-436694935191552 : ℝ) * q^5 + (3021494647750656 : ℝ) * q^6 + (-15176398641610752 : ℝ) * q^7 + (58870638238040064 : ℝ) * q^8 + (-181458356365303808 : ℝ) * q^9 + (450690747938553856 : ℝ) * q^10 + (-907134764046852096 : ℝ) * q^11 + (1478972271671967744 : ℝ) * q^12 + (-1941131138193408000 : ℝ) * q^13 + (2024990871761682432 : ℝ) * q^14 + (-1643280195933290496 : ℝ) * q^15 + (1001508621504675840 : ℝ) * q^16 + (-431871125471686656 : ℝ) * q^17 + (117630287028101120 : ℝ) * q^18 + (-15236177139445760 : ℝ) * q^19) + ((403701760 : ℝ) + (9396277248 : ℝ) * q + (-337898741760 : ℝ) * q^2 + (5072129642496 : ℝ) * q^3 + (-51643477327872 : ℝ) * q^4 + (396933343100928 : ℝ) * q^5 + (-2376084271497216 : ℝ) * q^6 + (11239783037878272 : ℝ) * q^7 + (-42486501423513600 : ℝ) * q^8 + (129478439614504960 : ℝ) * q^9 + (-319978031512403968 : ℝ) * q^10 + (642613653727174656 : ℝ) * q^11 + (-1046674534498369536 : ℝ) * q^12 + (1373145086035968000 : ℝ) * q^13 + (-1432184105880354816 : ℝ) * q^14 + (1162110413090734080 : ℝ) * q^15 + (-708222632823029760 : ℝ) * q^16 + (305388924362772480 : ℝ) * q^17 + (-83175872409214976 : ℝ) * q^18 + (10771429052698624 : ℝ) * q^19) * Real.sqrt 2

def Q1 (q : ℝ) : ℝ := ((-64 : ℝ) + (192 : ℝ) * q + (128 : ℝ) * q^2) + ((-32 : ℝ) + (192 : ℝ) * q + (-160 : ℝ) * q^2) * Real.sqrt 2

def D1 (q : ℝ) : ℝ := (1 - 3*q) * Q1 q

lemma X1_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < X1 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((96 : ℝ) / 25) + ((74 : ℝ) / 25) * Real.sqrt 2)
    | 1 => (((16 : ℝ) / 5) + ((14 : ℝ) / 5) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 1) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := X1 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X1, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X1_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < X1 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((16 : ℝ) / 5) + ((14 : ℝ) / 5) * Real.sqrt 2)
    | 1 => (((8 : ℝ) / 3) + ((8 : ℝ) / 3) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 1) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := X1 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X1, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X1_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < X1 q := by
  by_cases h : q ≤ 3/10
  · exact X1_pos_low q ⟨hq.1, h⟩
  · exact X1_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma X2_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < X2 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((6603 : ℝ) / 625) + ((3552 : ℝ) / 625) * Real.sqrt 2)
    | 1 => (((1273 : ℝ) / 125) + ((632 : ℝ) / 125) * Real.sqrt 2)
    | 2 => (((243 : ℝ) / 25) + ((112 : ℝ) / 25) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 2) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := X2 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X2, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X2_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < X2 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((243 : ℝ) / 25) + ((112 : ℝ) / 25) * Real.sqrt 2)
    | 1 => (((28 : ℝ) / 3) + (4 : ℝ) * Real.sqrt 2)
    | 2 => (((80 : ℝ) / 9) + ((32 : ℝ) / 9) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 2) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := X2 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X2, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X2_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < X2 q := by
  by_cases h : q ≤ 3/10
  · exact X2_pos_low q ⟨hq.1, h⟩
  · exact X2_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma X3_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < X3 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((92803 : ℝ) / 3125) + ((530321 : ℝ) / 31250) * Real.sqrt 2)
    | 1 => (((17801 : ℝ) / 625) + ((102091 : ℝ) / 6250) * Real.sqrt 2)
    | 2 => (((3419 : ℝ) / 125) + ((19561 : ℝ) / 1250) * Real.sqrt 2)
    | 3 => (((657 : ℝ) / 25) + ((3731 : ℝ) / 250) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 3) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := X3 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X3, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X3_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < X3 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((657 : ℝ) / 25) + ((3731 : ℝ) / 250) * Real.sqrt 2)
    | 1 => (((1904 : ℝ) / 75) + ((358 : ℝ) / 25) * Real.sqrt 2)
    | 2 => (((368 : ℝ) / 15) + ((616 : ℝ) / 45) * Real.sqrt 2)
    | 3 => (((640 : ℝ) / 27) + ((352 : ℝ) / 27) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 3) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := X3 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X3, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X3_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < X3 q := by
  by_cases h : q ≤ 3/10
  · exact X3_pos_low q ⟨hq.1, h⟩
  · exact X3_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma X4_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < X4 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((42198359 : ℝ) / 781250) + ((24611734 : ℝ) / 390625) * Real.sqrt 2)
    | 1 => (((8329629 : ℝ) / 156250) + ((4778654 : ℝ) / 78125) * Real.sqrt 2)
    | 2 => (((1643999 : ℝ) / 31250) + ((928174 : ℝ) / 15625) * Real.sqrt 2)
    | 3 => (((324469 : ℝ) / 6250) + ((180294 : ℝ) / 3125) * Real.sqrt 2)
    | 4 => (((64039 : ℝ) / 1250) + ((35014 : ℝ) / 625) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 4) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := X4 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X4, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X4_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < X4 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((64039 : ℝ) / 1250) + ((35014 : ℝ) / 625) * Real.sqrt 2)
    | 1 => (((18998 : ℝ) / 375) + ((20486 : ℝ) / 375) * Real.sqrt 2)
    | 2 => (((11272 : ℝ) / 225) + ((11984 : ℝ) / 225) * Real.sqrt 2)
    | 3 => (((6688 : ℝ) / 135) + ((2336 : ℝ) / 45) * Real.sqrt 2)
    | 4 => (((3968 : ℝ) / 81) + ((4096 : ℝ) / 81) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 4) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := X4 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X4, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X4_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < X4 q := by
  by_cases h : q ≤ 3/10
  · exact X4_pos_low q ⟨hq.1, h⟩
  · exact X4_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma X5_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < X5 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((4740728671 : ℝ) / 19531250) + ((3336467859 : ℝ) / 39062500) * Real.sqrt 2)
    | 1 => (((926305501 : ℝ) / 3906250) + ((672816929 : ℝ) / 7812500) * Real.sqrt 2)
    | 2 => (((181185431 : ℝ) / 781250) + ((135687899 : ℝ) / 1562500) * Real.sqrt 2)
    | 3 => (((35475461 : ℝ) / 156250) + ((27363769 : ℝ) / 312500) * Real.sqrt 2)
    | 4 => (((6952591 : ℝ) / 31250) + ((5517539 : ℝ) / 62500) * Real.sqrt 2)
    | 5 => (((1363821 : ℝ) / 6250) + ((1112209 : ℝ) / 12500) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 5) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := X5 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X5, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X5_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < X5 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((1363821 : ℝ) / 6250) + ((1112209 : ℝ) / 12500) * Real.sqrt 2)
    | 1 => (((402472 : ℝ) / 1875) + ((55973 : ℝ) / 625) * Real.sqrt 2)
    | 2 => (((237704 : ℝ) / 1125) + ((33796 : ℝ) / 375) * Real.sqrt 2)
    | 3 => (((28096 : ℝ) / 135) + ((272 : ℝ) / 3) * Real.sqrt 2)
    | 4 => (((83072 : ℝ) / 405) + ((36928 : ℝ) / 405) * Real.sqrt 2)
    | 5 => (((16384 : ℝ) / 81) + ((7424 : ℝ) / 81) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 5) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := X5 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X5, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X5_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < X5 q := by
  by_cases h : q ≤ 3/10
  · exact X5_pos_low q ⟨hq.1, h⟩
  · exact X5_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma X6_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < X6 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((262363361079 : ℝ) / 976562500) + ((215914323509 : ℝ) / 488281250) * Real.sqrt 2)
    | 1 => (((53889220509 : ℝ) / 195312500) + ((42352286179 : ℝ) / 97656250) * Real.sqrt 2)
    | 2 => (((11063453439 : ℝ) / 39062500) + ((8319548149 : ℝ) / 19531250) * Real.sqrt 2)
    | 3 => (((2270178869 : ℝ) / 7812500) + ((1636580419 : ℝ) / 3906250) * Real.sqrt 2)
    | 4 => (((465585799 : ℝ) / 1562500) + ((322383989 : ℝ) / 781250) * Real.sqrt 2)
    | 5 => (((95433229 : ℝ) / 312500) + ((63589859 : ℝ) / 156250) * Real.sqrt 2)
    | 6 => (((19550159 : ℝ) / 62500) + ((12559029 : ℝ) / 31250) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 6) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := X6 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X6, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X6_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < X6 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((19550159 : ℝ) / 62500) + ((12559029 : ℝ) / 31250) * Real.sqrt 2)
    | 1 => (((996821 : ℝ) / 3125) + ((3727973 : ℝ) / 9375) * Real.sqrt 2)
    | 2 => (((365812 : ℝ) / 1125) + ((738416 : ℝ) / 1875) * Real.sqrt 2)
    | 3 => (((1118288 : ℝ) / 3375) + ((263504 : ℝ) / 675) * Real.sqrt 2)
    | 4 => (((683456 : ℝ) / 2025) + ((784256 : ℝ) / 2025) * Real.sqrt 2)
    | 5 => (((417536 : ℝ) / 1215) + ((93440 : ℝ) / 243) * Real.sqrt 2)
    | 6 => (((84992 : ℝ) / 243) + ((278528 : ℝ) / 729) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 6) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := X6 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X6, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X6_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < X6 q := by
  by_cases h : q ≤ 3/10
  · exact X6_pos_low q ⟨hq.1, h⟩
  · exact X6_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma X7_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < X7 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((37931886315213 : ℝ) / 24414062500) + ((821323344843 : ℝ) / 1953125000) * Real.sqrt 2)
    | 1 => (((7459938882423 : ℝ) / 4882812500) + ((857151882637 : ℝ) / 1953125000) * Real.sqrt 2)
    | 2 => (((1469598405333 : ℝ) / 976562500) + ((178641894879 : ℝ) / 390625000) * Real.sqrt 2)
    | 3 => (((289992620943 : ℝ) / 195312500) + ((37180052741 : ℝ) / 78125000) * Real.sqrt 2)
    | 4 => (((57317716253 : ℝ) / 39062500) + ((7728230023 : ℝ) / 15625000) * Real.sqrt 2)
    | 5 => (((11347228263 : ℝ) / 7812500) + ((64178501 : ℝ) / 125000) * Real.sqrt 2)
    | 6 => (((2249943973 : ℝ) / 1562500) + ((332728047 : ℝ) / 625000) * Real.sqrt 2)
    | 7 => (((446800383 : ℝ) / 312500) + ((68926389 : ℝ) / 125000) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 7) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := X7 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X7, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X7_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < X7 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((446800383 : ℝ) / 312500) + ((68926389 : ℝ) / 125000) * Real.sqrt 2)
    | 1 => (((66621506 : ℝ) / 46875) + ((17727593 : ℝ) / 31250) * Real.sqrt 2)
    | 2 => (((39778268 : ℝ) / 28125) + ((16403366 : ℝ) / 28125) * Real.sqrt 2)
    | 3 => (((23775616 : ℝ) / 16875) + ((2022472 : ℝ) / 3375) * Real.sqrt 2)
    | 4 => (((4741696 : ℝ) / 3375) + ((230752 : ℝ) / 375) * Real.sqrt 2)
    | 5 => (((8519168 : ℝ) / 6075) + ((3836288 : ℝ) / 6075) * Real.sqrt 2)
    | 6 => (((5106688 : ℝ) / 3645) + ((786944 : ℝ) / 1215) * Real.sqrt 2)
    | 7 => (((3063808 : ℝ) / 2187) + ((1452032 : ℝ) / 2187) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 7) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := X7 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X7, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X7_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < X7 q := by
  by_cases h : q ≤ 3/10
  · exact X7_pos_low q ⟨hq.1, h⟩
  · exact X7_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma X8_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < X8 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((1600265192075039 : ℝ) / 1220703125000) + ((405982649827911 : ℝ) / 152587890625) * Real.sqrt 2)
    | 1 => (((338789946257269 : ℝ) / 244140625000) + ((79992785601136 : ℝ) / 30517578125) * Real.sqrt 2)
    | 2 => (((71526486855399 : ℝ) / 48828125000) + ((15790592158161 : ℝ) / 6103515625) * Real.sqrt 2)
    | 3 => (((15063884828429 : ℝ) / 9765625000) + ((3122806732486 : ℝ) / 1220703125) * Real.sqrt 2)
    | 4 => (((3165593525359 : ℝ) / 1953125000) + ((618702767611 : ℝ) / 244140625) * Real.sqrt 2)
    | 5 => (((663923785189 : ℝ) / 390625000) + ((122799567036 : ℝ) / 48828125) * Real.sqrt 2)
    | 6 => (((138998036919 : ℝ) / 78125000) + ((24415944261 : ℝ) / 9765625) * Real.sqrt 2)
    | 7 => (((29053399549 : ℝ) / 15625000) + ((4862872786 : ℝ) / 1953125) * Real.sqrt 2)
    | 8 => (((6063782079 : ℝ) / 3125000) + ((970136111 : ℝ) / 390625) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 8) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := X8 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X8, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X8_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < X8 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((6063782079 : ℝ) / 3125000) + ((970136111 : ℝ) / 390625) * Real.sqrt 2)
    | 1 => (((941205083 : ℝ) / 468750) + ((387241629 : ℝ) / 156250) * Real.sqrt 2)
    | 2 => (((291926098 : ℝ) / 140625) + ((348192124 : ℝ) / 140625) * Real.sqrt 2)
    | 3 => (((180940168 : ℝ) / 84375) + ((208954936 : ℝ) / 84375) * Real.sqrt 2)
    | 4 => (((1494176 : ℝ) / 675) + ((125532544 : ℝ) / 50625) * Real.sqrt 2)
    | 5 => (((13870976 : ℝ) / 6075) + ((15098752 : ℝ) / 6075) * Real.sqrt 2)
    | 6 => (((42893824 : ℝ) / 18225) + ((45446144 : ℝ) / 18225) * Real.sqrt 2)
    | 7 => (((1767424 : ℝ) / 729) + ((9127936 : ℝ) / 3645) * Real.sqrt 2)
    | 8 => (((16375808 : ℝ) / 6561) + ((1835008 : ℝ) / 729) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 8) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := X8 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X8, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X8_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < X8 q := by
  by_cases h : q ≤ 3/10
  · exact X8_pos_low q ⟨hq.1, h⟩
  · exact X8_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma X9_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < X9 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((272867962103197987 : ℝ) / 30517578125000) + ((24851594818630783 : ℝ) / 12207031250000) * Real.sqrt 2)
    | 1 => (((53839736140796297 : ℝ) / 6103515625000) + ((5328451654645061 : ℝ) / 2441406250000) * Real.sqrt 2)
    | 2 => (((10644111062494907 : ℝ) / 1220703125000) + ((1137688231814759 : ℝ) / 488281250000) * Real.sqrt 2)
    | 3 => (((2108473685220817 : ℝ) / 244140625000) + ((242030008447677 : ℝ) / 97656250000) * Real.sqrt 2)
    | 4 => (((418477034411027 : ℝ) / 48828125000) + ((10265312363523 : ℝ) / 3906250000) * Real.sqrt 2)
    | 5 => (((83216277512537 : ℝ) / 9765625000) + ((10854514304373 : ℝ) / 3906250000) * Real.sqrt 2)
    | 6 => (((16579180482347 : ℝ) / 1953125000) + ((2289888933751 : ℝ) / 781250000) * Real.sqrt 2)
    | 7 => (((3309157287457 : ℝ) / 390625000) + ((482028317549 : ℝ) / 156250000) * Real.sqrt 2)
    | 8 => (((661682404867 : ℝ) / 78125000) + ((101270993567 : ℝ) / 31250000) * Real.sqrt 2)
    | 9 => (((132536321577 : ℝ) / 15625000) + ((4247833121 : ℝ) / 1250000) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 9) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := X9 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X9, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X9_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < X9 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((132536321577 : ℝ) / 15625000) + ((4247833121 : ℝ) / 1250000) * Real.sqrt 2)
    | 1 => (((9952714156 : ℝ) / 1171875) + ((5514992837 : ℝ) / 1562500) * Real.sqrt 2)
    | 2 => (((665144346 : ℝ) / 78125) + ((2575017179 : ℝ) / 703125) * Real.sqrt 2)
    | 3 => (((3604767632 : ℝ) / 421875) + ((1601563844 : ℝ) / 421875) * Real.sqrt 2)
    | 4 => (((2173096096 : ℝ) / 253125) + ((995244176 : ℝ) / 253125) * Real.sqrt 2)
    | 5 => (((1311425024 : ℝ) / 151875) + ((617964992 : ℝ) / 151875) * Real.sqrt 2)
    | 6 => (((792228352 : ℝ) / 91125) + ((127805696 : ℝ) / 30375) * Real.sqrt 2)
    | 7 => (((10645504 : ℝ) / 1215) + ((237724672 : ℝ) / 54675) * Real.sqrt 2)
    | 8 => (((289939456 : ℝ) / 32805) + ((49098752 : ℝ) / 10935) * Real.sqrt 2)
    | 9 => (((175636480 : ℝ) / 19683) + ((91209728 : ℝ) / 19683) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 9) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := X9 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, X9, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma X9_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < X9 q := by
  by_cases h : q ≤ 3/10
  · exact X9_pos_low q ⟨hq.1, h⟩
  · exact X9_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma D2_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < D2 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((1105657896 : ℝ) / 9765625) + ((599417686 : ℝ) / 9765625) * Real.sqrt 2)
    | 1 => (((225501752 : ℝ) / 1953125) + ((118438978 : ℝ) / 1953125) * Real.sqrt 2)
    | 2 => (((45559208 : ℝ) / 390625) + ((4649742 : ℝ) / 78125) * Real.sqrt 2)
    | 3 => (((9124664 : ℝ) / 78125) + ((4532882 : ℝ) / 78125) * Real.sqrt 2)
    | 4 => (((362504 : ℝ) / 3125) + ((877494 : ℝ) / 15625) * Real.sqrt 2)
    | 5 => (((357176 : ℝ) / 3125) + ((168546 : ℝ) / 3125) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 5) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := D2 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D2, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D2_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < D2 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((357176 : ℝ) / 3125) + ((168546 : ℝ) / 3125) * Real.sqrt 2)
    | 1 => (((352736 : ℝ) / 3125) + ((162752 : ℝ) / 3125) * Real.sqrt 2)
    | 2 => (((69264 : ℝ) / 625) + ((281104 : ℝ) / 5625) * Real.sqrt 2)
    | 3 => (((365056 : ℝ) / 3375) + ((5952 : ℝ) / 125) * Real.sqrt 2)
    | 4 => (((42496 : ℝ) / 405) + ((91136 : ℝ) / 2025) * Real.sqrt 2)
    | 5 => (((8192 : ℝ) / 81) + ((10240 : ℝ) / 243) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 5) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := D2 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D2, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D2_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < D2 q := by
  by_cases h : q ≤ 3/10
  · exact D2_pos_low q ⟨hq.1, h⟩
  · exact D2_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma D3_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < D3 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((13215558529341 : ℝ) / 12207031250) + ((10676783755403 : ℝ) / 12207031250) * Real.sqrt 2)
    | 1 => (((18494006581277 : ℝ) / 17089843750) + ((14844150449131 : ℝ) / 17089843750) * Real.sqrt 2)
    | 2 => (((3686975097067 : ℝ) / 3417968750) + ((2943417281741 : ℝ) / 3417968750) * Real.sqrt 2)
    | 3 => (((733125981757 : ℝ) / 683593750) + ((582691767051 : ℝ) / 683593750) * Real.sqrt 2)
    | 4 => (((145418090347 : ℝ) / 136718750) + ((115165496461 : ℝ) / 136718750) * Real.sqrt 2)
    | 5 => (((28776503837 : ℝ) / 27343750) + ((22724971371 : ℝ) / 27343750) * Real.sqrt 2)
    | 6 => (((5681629227 : ℝ) / 5468750) + ((4476903181 : ℝ) / 5468750) * Real.sqrt 2)
    | 7 => (((159899931 : ℝ) / 156250) + ((125787613 : ℝ) / 156250) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 7) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := D3 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D3, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D3_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < D3 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((159899931 : ℝ) / 156250) + ((125787613 : ℝ) / 156250) * Real.sqrt 2)
    | 1 => (((110511091 : ℝ) / 109375) + ((260437151 : ℝ) / 328125) * Real.sqrt 2)
    | 2 => (((196079512 : ℝ) / 196875) + ((51292016 : ℝ) / 65625) * Real.sqrt 2)
    | 3 => (((115781392 : ℝ) / 118125) + ((64859248 : ℝ) / 84375) * Real.sqrt 2)
    | 4 => (((48755072 : ℝ) / 50625) + ((89191808 : ℝ) / 118125) * Real.sqrt 2)
    | 5 => (((637696 : ℝ) / 675) + ((55552 : ℝ) / 75) * Real.sqrt 2)
    | 6 => (((23607296 : ℝ) / 25515) + ((3702784 : ℝ) / 5103) * Real.sqrt 2)
    | 7 => (((659456 : ℝ) / 729) + ((1552384 : ℝ) / 2187) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 7) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := D3 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D3, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D3_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < D3 q := by
  by_cases h : q ≤ 3/10
  · exact D3_pos_low q ⟨hq.1, h⟩
  · exact D3_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma D4_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < D4 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((6528434351285459 : ℝ) / 762939453125) + ((28235568728616267 : ℝ) / 3814697265625) * Real.sqrt 2)
    | 1 => (((11732943422632693 : ℝ) / 1373291015625) + ((50311379417702933 : ℝ) / 6866455078125) * Real.sqrt 2)
    | 2 => (((468066383117167 : ℝ) / 54931640625) + ((9955032568081363 : ℝ) / 1373291015625) * Real.sqrt 2)
    | 3 => (((1088107562143633 : ℝ) / 128173828125) + ((1531200731570539 : ℝ) / 213623046875) * Real.sqrt 2)
    | 4 => (((72201016831557 : ℝ) / 8544921875) + ((907929313956487 : ℝ) / 128173828125) * Real.sqrt 2)
    | 5 => (((129234420939187 : ℝ) / 15380859375) + ((179358463605457 : ℝ) / 25634765625) * Real.sqrt 2)
    | 6 => (((2853310363269 : ℝ) / 341796875) + ((1686355693787 : ℝ) / 244140625) * Real.sqrt 2)
    | 7 => (((145672032049 : ℝ) / 17578125) + ((2995158267013 : ℝ) / 439453125) * Real.sqrt 2)
    | 8 => (((144495413867 : ℝ) / 17578125) + ((196930005281 : ℝ) / 29296875) * Real.sqrt 2)
    | 9 => (((3182643341 : ℝ) / 390625) + ((12941724397 : ℝ) / 1953125) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 9) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := D4 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D4, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D4_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < D4 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((3182643341 : ℝ) / 390625) + ((12941724397 : ℝ) / 1953125) * Real.sqrt 2)
    | 1 => (((85293138446 : ℝ) / 10546875) + ((23014689982 : ℝ) / 3515625) * Real.sqrt 2)
    | 2 => (((5640886964 : ℝ) / 703125) + ((40913157868 : ℝ) / 6328125) * Real.sqrt 2)
    | 3 => (((14094249728 : ℝ) / 1771875) + ((8078387456 : ℝ) / 1265625) * Real.sqrt 2)
    | 4 => (((41901813376 : ℝ) / 5315625) + ((33485199488 : ℝ) / 5315625) * Real.sqrt 2)
    | 5 => (((74706005504 : ℝ) / 9568125) + ((1698962944 : ℝ) / 273375) * Real.sqrt 2)
    | 6 => (((14791773184 : ℝ) / 1913625) + ((11728864256 : ℝ) / 1913625) * Real.sqrt 2)
    | 7 => (((1254572032 : ℝ) / 164025) + ((2973384704 : ℝ) / 492075) * Real.sqrt 2)
    | 8 => (((148897792 : ℝ) / 19683) + ((1758199808 : ℝ) / 295245) * Real.sqrt 2)
    | 9 => (((147193856 : ℝ) / 19683) + ((115474432 : ℝ) / 19683) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 9) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := D4 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D4, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D4_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < D4 q := by
  by_cases h : q ≤ 3/10
  · exact D4_pos_low q ⟨hq.1, h⟩
  · exact D4_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma D5_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < D5 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((1138698788818397493393 : ℝ) / 19073486328125000) + ((992295891777657450637 : ℝ) / 19073486328125000) * Real.sqrt 2)
    | 1 => (((2500211785779310664573 : ℝ) / 41961669921875000) + ((2159502648865230703737 : ℝ) / 41961669921875000) * Real.sqrt 2)
    | 2 => (((498783725648691930523 : ℝ) / 8392333984375000) + ((427193364310728988367 : ℝ) / 8392333984375000) * Real.sqrt 2)
    | 3 => (((298363753134059174519 : ℝ) / 5035400390625000) + ((84498751898599791897 : ℝ) / 1678466796875000) * Real.sqrt 2)
    | 4 => (((59463570684795611569 : ℝ) / 1007080078125000) + ((50136760034524655981 : ℝ) / 1007080078125000) * Real.sqrt 2)
    | 5 => (((82920202222640492033 : ℝ) / 1409912109375000) + ((69406729676729922797 : ℝ) / 1409912109375000) * Real.sqrt 2)
    | 6 => (((786269876275991323 : ℝ) / 13427734375000) + ((1960725491110927661 : ℝ) / 40283203125000) * Real.sqrt 2)
    | 7 => (((42683678900417029 : ℝ) / 732421875000) + ((387703066378895051 : ℝ) / 8056640625000) * Real.sqrt 2)
    | 8 => (((93423923914830769 : ℝ) / 1611328125000) + ((76657363909684141 : ℝ) / 1611328125000) * Real.sqrt 2)
    | 9 => (((6194302474507773 : ℝ) / 107421875000) + ((459271632816907 : ℝ) / 9765625000) * Real.sqrt 2)
    | 10 => (((1231712205351323 : ℝ) / 21484375000) + ((998779634249807 : ℝ) / 21484375000) * Real.sqrt 2)
    | 11 => (((22258878469143 : ℝ) / 390625000) + ((17950003301867 : ℝ) / 390625000) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 11) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := D5 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D5, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D5_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < D5 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((22258878469143 : ℝ) / 390625000) + ((17950003301867 : ℝ) / 390625000) * Real.sqrt 2)
    | 1 => (((73080604470749 : ℝ) / 1289062500) + ((3910569217587 : ℝ) / 85937500) * Real.sqrt 2)
    | 2 => (((2180800299802 : ℝ) / 38671875) + ((792078454804 : ℝ) / 17578125) * Real.sqrt 2)
    | 3 => (((19519268554252 : ℝ) / 348046875) + ((15529552194724 : ℝ) / 348046875) * Real.sqrt 2)
    | 4 => (((352876958432 : ℝ) / 6328125) + ((341712250208 : ℝ) / 7734375) * Real.sqrt 2)
    | 5 => (((1389193249216 : ℝ) / 25059375) + ((5481250167232 : ℝ) / 125296875) * Real.sqrt 2)
    | 6 => (((28996927924736 : ℝ) / 526246875) + ((22794189830144 : ℝ) / 526246875) * Real.sqrt 2)
    | 7 => (((91483165696 : ℝ) / 1670625) + ((1934483203072 : ℝ) / 45106875) * Real.sqrt 2)
    | 8 => (((1472615211008 : ℝ) / 27064125) + ((1149204226048 : ℝ) / 27064125) * Real.sqrt 2)
    | 9 => (((292609933312 : ℝ) / 5412825) + ((75854495744 : ℝ) / 1804275) * Real.sqrt 2)
    | 10 => (((174401388544 : ℝ) / 3247695) + ((9012248576 : ℝ) / 216513) * Real.sqrt 2)
    | 11 => (((9448456192 : ℝ) / 177147) + ((2433482752 : ℝ) / 59049) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 11) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := D5 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D5, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D5_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < D5 q := by
  by_cases h : q ≤ 3/10
  · exact D5_pos_low q ⟨hq.1, h⟩
  · exact D5_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma D6_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < D6 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((114107111940170472812444 : ℝ) / 298023223876953125) + ((3944749382053307682375723 : ℝ) / 11920928955078125000) * Real.sqrt 2)
    | 1 => (((59208594169111148534414 : ℝ) / 154972076416015625) + ((10146181612174956073496769 : ℝ) / 30994415283203125000) * Real.sqrt 2)
    | 2 => (((59064836900850542633708 : ℝ) / 154972076416015625) + ((2007636480830932225341439 : ℝ) / 6198883056640625000) * Real.sqrt 2)
    | 3 => (((129593015636090360227546 : ℝ) / 340938568115234375) + ((4370228608141588858717499 : ℝ) / 13637542724609375000) * Real.sqrt 2)
    | 4 => (((25842619254795067777044 : ℝ) / 68187713623046875) + ((864919690886297257074469 : ℝ) / 2727508544921875000) * Real.sqrt 2)
    | 5 => (((15456690961376724419846 : ℝ) / 40912628173828125) + ((513588331999691523585217 : ℝ) / 1636505126953125000) * Real.sqrt 2)
    | 6 => (((616193778888471850156 : ℝ) / 1636505126953125) + ((101667221187708176372927 : ℝ) / 327301025390625000) * Real.sqrt 2)
    | 7 => (((204671171909106361978 : ℝ) / 545501708984375) + ((20127769806043839851537 : ℝ) / 65460205078125000) * Real.sqrt 2)
    | 8 => (((40782560852580522436 : ℝ) / 109100341796875) + ((3985294943149128516047 : ℝ) / 13092041015625000) * Real.sqrt 2)
    | 9 => (((8125059089480445634 : ℝ) / 21820068359375) + ((263060330828053063819 : ℝ) / 872802734375000) * Real.sqrt 2)
    | 10 => (((147138664510935052 : ℝ) / 396728515625) + ((52098367159853377589 : ℝ) / 174560546875000) * Real.sqrt 2)
    | 11 => (((46890745719342 : ℝ) / 126953125) + ((938110700258821969 : ℝ) / 3173828125000) * Real.sqrt 2)
    | 12 => (((5836615750133788 : ℝ) / 15869140625) + ((185836934647714639 : ℝ) / 634765625000) * Real.sqrt 2)
    | 13 => (((89406957418782 : ℝ) / 244140625) + ((2832196225961893 : ℝ) / 9765625000) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 13) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := D6 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D6, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D6_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < D6 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((89406957418782 : ℝ) / 244140625) + ((2832196225961893 : ℝ) / 9765625000) * Real.sqrt 2)
    | 1 => (((3474289580376019 : ℝ) / 9521484375) + ((10958356283241803 : ℝ) / 38085937500) * Real.sqrt 2)
    | 2 => (((83076627182779 : ℝ) / 228515625) + ((1630928501808947 : ℝ) / 5712890625) * Real.sqrt 2)
    | 3 => (((1241500164345568 : ℝ) / 3427734375) + ((10681167657722428 : ℝ) / 37705078125) * Real.sqrt 2)
    | 4 => (((8162926968648928 : ℝ) / 22623046875) + ((6359930429859392 : ℝ) / 22623046875) * Real.sqrt 2)
    | 5 => (((1626346243798784 : ℝ) / 4524609375) + ((873991735658432 : ℝ) / 3132421875) * Real.sqrt 2)
    | 6 => (((2916136454349568 : ℝ) / 8144296875) + ((1353325029287168 : ℝ) / 4886578125) * Real.sqrt 2)
    | 7 => (((402205302358016 : ℝ) / 1127671875) + ((4030314493637632 : ℝ) / 14659734375) * Real.sqrt 2)
    | 8 => (((1041654278766592 : ℝ) / 2931946875) + ((2400778930905088 : ℝ) / 8795840625) * Real.sqrt 2)
    | 9 => (((5320914305024 : ℝ) / 15035625) + ((476751040495616 : ℝ) / 1759168125) * Real.sqrt 2)
    | 10 => (((372064781664256 : ℝ) / 1055500875) + ((284054062956544 : ℝ) / 1055500875) * Real.sqrt 2)
    | 11 => (((1554998362112 : ℝ) / 4428675) + ((5129159573504 : ℝ) / 19190925) * Real.sqrt 2)
    | 12 => (((12081606688768 : ℝ) / 34543665) + ((47026536448 : ℝ) / 177147) * Real.sqrt 2)
    | 13 => (((555443290112 : ℝ) / 1594323) + ((140144279552 : ℝ) / 531441) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 13) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := D6 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D6, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D6_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < D6 q := by
  by_cases h : q ≤ 3/10
  · exact D6_pos_low q ⟨hq.1, h⟩
  · exact D6_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma D7_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < D7 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((68945860907103692434042328841 : ℝ) / 29802322387695312500000) + ((58862689943793094104512132253 : ℝ) / 29802322387695312500000) * Real.sqrt 2)
    | 1 => (((41275312780704523225966042541 : ℝ) / 17881393432617187500000) + ((2329922392824546320959349231 : ℝ) / 1192092895507812500000) * Real.sqrt 2)
    | 2 => (((8235455808347400220142772059 : ℝ) / 3576278686523437500000) + ((6918198636635761039706670071 : ℝ) / 3576278686523437500000) * Real.sqrt 2)
    | 3 => (((7119504105996114872521420067 : ℝ) / 3099441528320312500000) + ((5935592049581586616499776367 : ℝ) / 3099441528320312500000) * Real.sqrt 2)
    | 4 => (((852098462072884752708829907 : ℝ) / 371932983398437500000) + ((3526326238445410757176451179 : ℝ) / 1859664916992187500000) * Real.sqrt 2)
    | 5 => (((9347506628008962418379402659 : ℝ) / 4091262817382812500000) + ((2561056005899105952614983109 : ℝ) / 1363754272460937500000) * Real.sqrt 2)
    | 6 => (((621409451083248715425515911 : ℝ) / 272750854492187500000) + ((101475674026023946720454519 : ℝ) / 54550170898437500000) * Real.sqrt 2)
    | 7 => (((371764342341110346710754307 : ℝ) / 163650512695312500000) + ((301615468793159655584044943 : ℝ) / 163650512695312500000) * Real.sqrt 2)
    | 8 => (((5702475185141177840973737 : ℝ) / 2517700195312500000) + ((179334031023127927877136203 : ℝ) / 98190307617187500000) * Real.sqrt 2)
    | 9 => (((985439316258386659983917 : ℝ) / 436401367187500000) + ((3949985360275105167157253 : ℝ) / 2182006835937500000) * Real.sqrt 2)
    | 10 => (((2947241663922597234515029 : ℝ) / 1309204101562500000) + ((180732489607444297316509 : ℝ) / 100708007812500000) * Real.sqrt 2)
    | 11 => (((53419848138955138240873 : ℝ) / 23803710937500000) + ((1694328183192955932373 : ℝ) / 952148437500000) * Real.sqrt 2)
    | 12 => (((273090956445868595913 : ℝ) / 122070312500000) + ((2800626031036888833401 : ℝ) / 1586914062500000) * Real.sqrt 2)
    | 13 => (((163339871434004010157 : ℝ) / 73242187500000) + ((42740472842167596779 : ℝ) / 24414062500000) * Real.sqrt 2)
    | 14 => (((260522263992294007 : ℝ) / 117187500000) + ((25443540641268708343 : ℝ) / 14648437500000) * Real.sqrt 2)
    | 15 => (((2164212545131000431 : ℝ) / 976562500000) + ((1683307806387434283 : ℝ) / 976562500000) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 15) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := D7 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D7, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D7_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < D7 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((2164212545131000431 : ℝ) / 976562500000) + ((1683307806387434283 : ℝ) / 976562500000) * Real.sqrt 2)
    | 1 => (((9713432747571565837 : ℝ) / 4394531250000) + ((7526404242379155749 : ℝ) / 4394531250000) * Real.sqrt 2)
    | 2 => (((726602497930464523 : ℝ) / 329589843750) + ((280475403339421643 : ℝ) / 164794921875) * Real.sqrt 2)
    | 3 => (((24157046042400533 : ℝ) / 10986328125) + ((9663796590539807 : ℝ) / 5712890625) * Real.sqrt 2)
    | 4 => (((563814091666140568 : ℝ) / 257080078125) + ((1296844622062760216 : ℝ) / 771240234375) * Real.sqrt 2)
    | 5 => (((148465957562682704 : ℝ) / 67869140625) + ((113460090279355792 : ℝ) / 67869140625) * Real.sqrt 2)
    | 6 => (((2221358817150921088 : ℝ) / 1018037109375) + ((1692285832321183232 : ℝ) / 1018037109375) * Real.sqrt 2)
    | 7 => (((3988486321131945728 : ℝ) / 1832466796875) + ((1817625656384953088 : ℝ) / 1099480078125) * Real.sqrt 2)
    | 8 => (((2387235950881159168 : ℝ) / 1099480078125) + ((5423769256743872512 : ℝ) / 3298440234375) * Real.sqrt 2)
    | 9 => (((476302924438409216 : ℝ) / 219896015625) + ((119904015283662848 : ℝ) / 73298671875) * Real.sqrt 2)
    | 10 => (((171067856419323904 : ℝ) / 79162565625) + ((128846650790838272 : ℝ) / 79162565625) * Real.sqrt 2)
    | 11 => (((9309733981585408 : ℝ) / 4317958125) + ((34969478188957696 : ℝ) / 21589790625) * Real.sqrt 2)
    | 12 => (((9289195270438912 : ℝ) / 4317958125) + ((2320376238964736 : ℝ) / 1439319375) * Real.sqrt 2)
    | 13 => (((256691519094784 : ℝ) / 119574225) + ((319832439390208 : ℝ) / 199290375) * Real.sqrt 2)
    | 14 => (((153699859038208 : ℝ) / 71744535) + ((191066519109632 : ℝ) / 119574225) * Real.sqrt 2)
    | 15 => (((30679874142208 : ℝ) / 14348907) + ((22832532684800 : ℝ) / 14348907) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 15) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := D7 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D7, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D7_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < D7 q := by
  by_cases h : q ≤ 3/10
  · exact D7_pos_low q ⟨hq.1, h⟩
  · exact D7_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma D8_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < D8 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((124570306128442799779152459994923 : ℝ) / 9313225746154785156250000) + ((52509046154124300802757426314771 : ℝ) / 4656612873077392578125000) * Real.sqrt 2)
    | 1 => (((422573988600517145260109511816821 : ℝ) / 31664967536926269531250000) + ((176734570782946193095375684897117 : ℝ) / 15832483768463134765625000) * Real.sqrt 2)
    | 2 => (((84316595740760975560916664121851 : ℝ) / 6332993507385253906250000) + ((35000432919634996770171728150427 : ℝ) / 3166496753692626953125000) * Real.sqrt 2)
    | 3 => (((16822810888501806229396952050581 : ℝ) / 1266598701477050781250000) + ((6933256747510704588119799747637 : ℝ) / 633299350738525390625000) * Real.sqrt 2)
    | 4 => (((3356319451555651461806261846811 : ℝ) / 253319740295410156250000) + ((1373762584500005432973452827347 : ℝ) / 126659870147705078125000) * Real.sqrt 2)
    | 5 => (((8704713700736303604565127792433 : ℝ) / 658631324768066406250000) + ((3539473165772241786824682692041 : ℝ) / 329315662384033203125000) * Real.sqrt 2)
    | 6 => (((1736557830971168281657269850623 : ℝ) / 131726264953613281250000) + ((701665540320919750007899282671 : ℝ) / 65863132476806640625000) * Real.sqrt 2)
    | 7 => (((3810722388138257756228935515643 : ℝ) / 289797782897949218750000) + ((1530457081909784924469841779211 : ℝ) / 144898891448974609375000) * Real.sqrt 2)
    | 8 => (((760198406363525390094011640533 : ℝ) / 57959556579589843750000) + ((303546523935931880362287585741 : ℝ) / 28979778289794921875000) * Real.sqrt 2)
    | 9 => (((151650722919088029784610824923 : ℝ) / 11591911315917968750000) + ((60219104131091860266711778771 : ℝ) / 5795955657958984375000) * Real.sqrt 2)
    | 10 => (((30252656016908571430686508213 : ℝ) / 2318382263183593750000) + ((11949439126963270898917194101 : ℝ) / 1159191131591796875000) * Real.sqrt 2)
    | 11 => (((548649462904574568862925073 : ℝ) / 42152404785156250000) + ((215611403389490846557050321 : ℝ) / 21076202392578125000) * Real.sqrt 2)
    | 12 => (((6438414343338666553171439 : ℝ) / 495910644531250000) + ((42804744669764806048251351 : ℝ) / 4215240478515625000) * Real.sqrt 2)
    | 13 => (((1679692605996384294467381 : ℝ) / 129699707031250000) + ((653840566747355770316237 : ℝ) / 64849853515625000) * Real.sqrt 2)
    | 14 => (((335113021075626103687611 : ℝ) / 25939941406250000) + ((129866851271265059783947 : ℝ) / 12969970703125000) * Real.sqrt 2)
    | 15 => (((66860986186058115309141 : ℝ) / 5187988281250000) + ((25800500915711797990757 : ℝ) / 2593994140625000) * Real.sqrt 2)
    | 16 => (((13340684892309886039771 : ℝ) / 1037597656250000) + ((5126982008546895899267 : ℝ) / 518798828125000) * Real.sqrt 2)
    | 17 => (((156589417577258665253 : ℝ) / 12207031250000) + ((59944732795793663181 : ℝ) / 6103515625000) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 17) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := D8 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D8, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D8_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < D8 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((156589417577258665253 : ℝ) / 12207031250000) + ((59944732795793663181 : ℝ) / 6103515625000) * Real.sqrt 2)
    | 1 => (((797076809731874218127 : ℝ) / 62255859375000) + ((304134151213325955779 : ℝ) / 31127929687500) * Real.sqrt 2)
    | 2 => (((79558625426384747383 : ℝ) / 6225585937500) + ((60522020147712755617 : ℝ) / 6225585937500) * Real.sqrt 2)
    | 3 => (((178681143336385902424 : ℝ) / 14007568359375) + ((7971495544673686738 : ℝ) / 823974609375) * Real.sqrt 2)
    | 4 => (((107019548431754505512 : ℝ) / 8404541015625) + ((80929670049340006136 : ℝ) / 8404541015625) * Real.sqrt 2)
    | 5 => (((166666178629100420512 : ℝ) / 13111083984375) + ((1478620662204435584 : ℝ) / 154248046875) * Real.sqrt 2)
    | 6 => (((99836094776839521472 : ℝ) / 7866650390625) + ((15016767808520145728 : ℝ) / 1573330078125) * Real.sqrt 2)
    | 7 => (((657888032651159297024 : ℝ) / 51919892578125) + ((6579996039647942144 : ℝ) / 692265234375) * Real.sqrt 2)
    | 8 => (((78829338469101387776 : ℝ) / 6230387109375) + ((1474628063771269820416 : ℝ) / 155759677734375) * Real.sqrt 2)
    | 9 => (((90829568614275653632 : ℝ) / 7188908203125) + ((293809404131185278976 : ℝ) / 31151935546875) * Real.sqrt 2)
    | 10 => (((28301718649206652928 : ℝ) / 2242939359375) + ((105390477280580878336 : ℝ) / 11214696796875) * Real.sqrt 2)
    | 11 => (((7709293671120633856 : ℝ) / 611710734375) + ((5728940660053639168 : ℝ) / 611710734375) * Real.sqrt 2)
    | 12 => (((4620448169859743744 : ℝ) / 367026440625) + ((201545727332581376 : ℝ) / 21589790625) * Real.sqrt 2)
    | 13 => (((1065192706011037696 : ℝ) / 84698409375) + ((788281575086227456 : ℝ) / 84698409375) * Real.sqrt 2)
    | 14 => (((638552265703030784 : ℝ) / 50819045625) + ((471627545691815936 : ℝ) / 50819045625) * Real.sqrt 2)
    | 15 => (((76568215869718528 : ℝ) / 6098285475) + ((56446133462892544 : ℝ) / 6098285475) * Real.sqrt 2)
    | 16 => (((45912131752689664 : ℝ) / 3658971285) + ((33785338031767552 : ℝ) / 3658971285) * Real.sqrt 2)
    | 17 => (((1619635925417984 : ℝ) / 129140163) + ((1189773586726912 : ℝ) / 129140163) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 17) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := D8 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D8, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D8_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < D8 q := by
  by_cases h : q ≤ 3/10
  · exact D8_pos_low q ⟨hq.1, h⟩
  · exact D8_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma D9_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < D9 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((696312813377973203949175019552272301 : ℝ) / 9313225746154785156250000000) + ((2900519971556672506181444129865772513 : ℝ) / 46566128730773925781250000000) * Real.sqrt 2)
    | 1 => (((2639874471785413299936977397119724449 : ℝ) / 35390257835388183593750000000) + ((10915432367068656350390317666766778517 : ℝ) / 176951289176940917968750000000) * Real.sqrt 2)
    | 2 => (((526745040654995855599486492350075639 : ℝ) / 7078051567077636718750000000) + ((2162612659562390309458604595233643187 : ℝ) / 35390257835388183593750000000) * Real.sqrt 2)
    | 3 => (((94038925894377521302974259971886827 : ℝ) / 1266598701477050781250000000) + ((7286005735969012454413451220019996869 : ℝ) / 120326876640319824218750000000) * Real.sqrt 2)
    | 4 => (((356509080307458771009661918889078983 : ℝ) / 4813075065612792968750000000) + ((1444352607077255036290716482222349859 : ℝ) / 24065375328063964843750000000) * Real.sqrt 2)
    | 5 => (((71134466824642990200497907265791473 : ℝ) / 962615013122558593750000000) + ((286402470861404324592776265320770149 : ℝ) / 4813075065612792968750000000) * Real.sqrt 2)
    | 6 => (((14193594361681397897997016414010983 : ℝ) / 192523002624511718750000000) + ((56806517007953894775327994392184739 : ℝ) / 962615013122558593750000000) * Real.sqrt 2)
    | 7 => (((8768143876010372112816063595131 : ℝ) / 119209289550781250000000) + ((146513953913667881031543508109618177 : ℝ) / 2502799034118652343750000000) * Real.sqrt 2)
    | 8 => (((7346483617092198667836761433931419 : ℝ) / 100111961364746093750000000) + ((29075747714446740946007594463312647 : ℝ) / 500559806823730468750000000) * Real.sqrt 2)
    | 9 => (((16125346398580791606031456702247519 : ℝ) / 220246315002441406250000000) + ((63487530418935258525509702179646187 : ℝ) / 1101231575012207031250000000) * Real.sqrt 2)
    | 10 => (((3217803653641411719509175009546889 : ℝ) / 44049263000488281250000000) + ((969664726058017909650917763137089 : ℝ) / 16942024230957031250000000) * Real.sqrt 2)
    | 11 => (((58375927039722953196107450048829 : ℝ) / 800895690917968750000000) + ((227593228628531962155585471923457 : ℝ) / 4004478454589843750000000) * Real.sqrt 2)
    | 12 => (((11649842624489400706191979195419 : ℝ) / 160179138183593750000000) + ((45212244357306843325788503539527 : ℝ) / 800895690917968750000000) * Real.sqrt 2)
    | 13 => (((178848490169050146300952723313 : ℝ) / 2464294433593750000000) + ((691064229854429230051429895269 : ℝ) / 12321472167968750000000) * Real.sqrt 2)
    | 14 => (((35695972742726164775087975783 : ℝ) / 492858886718750000000) + ((137351251410737834040251636259 : ℝ) / 2464294433593750000000) * Real.sqrt 2)
    | 15 => (((374997272841276271328637867 : ℝ) / 5187988281250000000) + ((27305812215500836757024964549 : ℝ) / 492858886718750000000) * Real.sqrt 2)
    | 16 => (((1422250308665730584052538183 : ℝ) / 19714355468750000000) + ((5429825247691885603924807139 : ℝ) / 98571777343750000000) * Real.sqrt 2)
    | 17 => (((16701546854244220631510689 : ℝ) / 231933593750000000) + ((63529612385101487433561237 : ℝ) / 1159667968750000000) * Real.sqrt 2)
    | 18 => (((3334456699888125921595639 : ℝ) / 46386718750000000) + ((12639342892054245723664307 : ℝ) / 231933593750000000) * Real.sqrt 2)
    | 19 => (((35041473731331310976571 : ℝ) / 488281250000000) + ((132382003503623504279383 : ℝ) / 2441406250000000) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 19) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := D9 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D9, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D9_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < D9 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((35041473731331310976571 : ℝ) / 488281250000000) + ((132382003503623504279383 : ℝ) / 2441406250000000) * Real.sqrt 2)
    | 1 => (((39892113099601180725077 : ℝ) / 556640625000000) + ((250474930670051111178779 : ℝ) / 4638671875000000) * Real.sqrt 2)
    | 2 => (((24899841213579306553691 : ℝ) / 347900390625000) + ((5613143425921157365703 : ℝ) / 104370117187500) * Real.sqrt 2)
    | 3 => (((380495355908357816238881 : ℝ) / 5322875976562500) + ((285176455804268440026031 : ℝ) / 5322875976562500) * Real.sqrt 2)
    | 4 => (((1266845047147221391826 : ℝ) / 17742919921875) + ((42620717105250752874862 : ℝ) / 798431396484375) * Real.sqrt 2)
    | 5 => (((11389317849952777632172 : ℝ) / 159686279296875) + ((8494653204064074532588 : ℝ) / 159686279296875) * Real.sqrt 2)
    | 6 => (((20480501207605640709664 : ℝ) / 287435302734375) + ((896486908488360082816 : ℝ) / 16907958984375) * Real.sqrt 2)
    | 7 => (((53201681624909835146432 : ℝ) / 747331787109375) + ((23701337406545758507456 : ℝ) / 448399072265625) * Real.sqrt 2)
    | 8 => (((1007231371759954574848 : ℝ) / 14159970703125) + ((23632511799266844806656 : ℝ) / 448399072265625) * Real.sqrt 2)
    | 9 => (((33215766411451103716352 : ℝ) / 467279033203125) + ((93330771839396678536192 : ℝ) / 1775660326171875) * Real.sqrt 2)
    | 10 => (((75688335855977157779456 : ℝ) / 1065396195703125) + ((279286465776409467011072 : ℝ) / 5326980978515625) * Real.sqrt 2)
    | 11 => (((20632829887869811245056 : ℝ) / 290562598828125) + ((3039677961474696921088 : ℝ) / 58112519765625) * Real.sqrt 2)
    | 12 => (((217115423703563370496 : ℝ) / 3058553671875) + ((9099651810946266824704 : ℝ) / 174337559296875) * Real.sqrt 2)
    | 13 => (((30056082271971835904 : ℝ) / 423492046875) + ((419176604278932635648 : ℝ) / 8046348890625) * Real.sqrt 2)
    | 14 => (((342617652824662605824 : ℝ) / 4827809334375) + ((251074597998540357632 : ℝ) / 4827809334375) * Real.sqrt 2)
    | 15 => (((205587380815272083456 : ℝ) / 2896685600625) + ((150418228399566749696 : ℝ) / 2896685600625) * Real.sqrt 2)
    | 16 => (((1645083367168802816 : ℝ) / 23173484805) + ((90134706487776247808 : ℝ) / 1738011360375) * Real.sqrt 2)
    | 17 => (((5975779460513792 : ℝ) / 84144825) + ((3177829793596964864 : ℝ) / 61341577425) * Real.sqrt 2)
    | 18 => (((2615268078845427712 : ℝ) / 36804946455) + ((1905093095947501568 : ℝ) / 36804946455) * Real.sqrt 2)
    | 19 => (((82647981588742144 : ℝ) / 1162261467) + ((60124084314308608 : ℝ) / 1162261467) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 19) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := D9 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, D9, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma D9_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < D9 q := by
  by_cases h : q ≤ 3/10
  · exact D9_pos_low q ⟨hq.1, h⟩
  · exact D9_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma Q1_pos_low (q : ℝ) (hq : q ∈ Set.Icc ((13 : ℝ) / 50) ((3 : ℝ) / 10)) : 0 < Q1 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((-3392 : ℝ) / 625) + ((888 : ℝ) / 125) * Real.sqrt 2)
    | 1 => (((-32 : ℝ) / 125) + ((232 : ℝ) / 25) * Real.sqrt 2)
    | 2 => (((128 : ℝ) / 25) + ((56 : ℝ) / 5) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 2) (a := ((13 : ℝ) / 50)) (b := ((3 : ℝ) / 10)) (x := q) (p := Q1 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos_neg2 (by norm_num) (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos_neg2 (by norm_num) (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, Q1, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma Q1_pos_high (q : ℝ) (hq : q ∈ Set.Icc ((3 : ℝ) / 10) ((1 : ℝ) / 3)) : 0 < Q1 q := by
  let c : ℕ → ℝ := fun
    | 0 => (((128 : ℝ) / 25) + ((56 : ℝ) / 5) * Real.sqrt 2)
    | 1 => (((48 : ℝ) / 5) + ((64 : ℝ) / 5) * Real.sqrt 2)
    | 2 => (((128 : ℝ) / 9) + ((128 : ℝ) / 9) * Real.sqrt 2)
    | _ => 0
  refine bernstein_pos (d := 2) (a := ((3 : ℝ) / 10)) (b := ((1 : ℝ) / 3)) (x := q) (p := Q1 q) (by norm_num) hq c ?_ ?_
  · intro k hk
    interval_cases k
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
    · simp [c]; exact pair_pos (by norm_num) (by norm_num)
  · simp only [c, Q1, Finset.sum_range_succ]
    norm_num [Nat.choose]
    ring

lemma Q1_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < Q1 q := by
  by_cases h : q ≤ 3/10
  · exact Q1_pos_low q ⟨hq.1, h⟩
  · exact Q1_pos_high q ⟨(not_le.mp h).le, hq.2⟩

lemma D1_pos (q : ℝ) (hq : q ∈ Set.Ioo (13/50 : ℝ) (1/3)) : 0 < D1 q := by
  unfold D1
  exact mul_pos (by linarith [hq.2]) (Q1_pos q ⟨le_of_lt hq.1, le_of_lt hq.2⟩)

end Sphere.Proofs.M818M2Cert
