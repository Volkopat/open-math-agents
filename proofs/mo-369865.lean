import OMAStatements.S_mo_369865

open OMA.S_mo_369865

noncomputable def Bs (b : ℕ → ℝ) (m : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 m, b d
noncomputable def Ss (b : ℕ → ℝ) (m : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 m, b d / (d : ℝ)
noncomputable def Psi (b : ℕ → ℝ) (m : ℕ) : ℝ := Ss b m - Bs b m / (m : ℝ)

lemma Bs_succ (b : ℕ → ℝ) (m : ℕ) : Bs b (m + 1) = Bs b m + b (m + 1) := by
  unfold Bs
  exact Finset.sum_Icc_succ_top (by omega) _

lemma Ss_succ (b : ℕ → ℝ) (m : ℕ) :
    Ss b (m + 1) = Ss b m + b (m + 1) / ((m : ℝ) + 1) := by
  unfold Ss
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  rfl

lemma psi_step (b : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    Psi b (m + 1) - Psi b m = Bs b m / ((m : ℝ) * ((m : ℝ) + 1)) := by
  unfold Psi
  rw [Ss_succ, Bs_succ]
  have h1 : (m : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma key_ineq (m : ℕ) (hm : 1 ≤ m) :
    Real.sqrt m / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 2 * (1 / Real.sqrt m - 1 / Real.sqrt ((m : ℝ) + 1)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set s := Real.sqrt m with hs
  set t := Real.sqrt ((m : ℝ) + 1) with ht
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = m := Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hst : s < t := by nlinarith
  have hkey : t * s ≤ s ^ 2 + 1 / 2 := by
    have h1 : (t * s) ^ 2 ≤ (s ^ 2 + 1 / 2) ^ 2 := by
      have : (t * s) ^ 2 = t ^ 2 * s ^ 2 := by ring
      rw [this, ht2, hs2]; nlinarith
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  rw [show (m : ℝ) * ((m : ℝ) + 1) = s ^ 2 * t ^ 2 by rw [hs2, ht2]]
  rw [div_le_iff₀ (by positivity)]
  have h3 : 2 * (1 / s - 1 / t) * (s ^ 2 * t ^ 2) = 2 * s * t * (t - s) := by
    field_simp
  rw [h3]
  have h4 : 1 ≤ 2 * t * (t - s) := by nlinarith
  nlinarith

lemma C_nonneg (b : ℕ → ℝ) (hb : ∀ d, 0 ≤ b d) (C : ℝ)
    (hC : ∀ N : ℕ, 1 ≤ N → Bs b N ≤ C * Real.sqrt N) : 0 ≤ C := by
  have h1 := hC 1 le_rfl
  have h2 : Bs b 1 = b 1 := by simp [Bs]
  rw [h2] at h1
  simp at h1
  linarith [hb 1]

lemma psi_tel (b : ℕ → ℝ) (hb : ∀ d, 0 ≤ b d) (C : ℝ)
    (hC : ∀ N : ℕ, 1 ≤ N → Bs b N ≤ C * Real.sqrt N) (y N : ℕ) (hy : 1 ≤ y) (hyN : y ≤ N) :
    Psi b N - Psi b y ≤ 2 * C * (1 / Real.sqrt y - 1 / Real.sqrt N) := by
  have hC0 : 0 ≤ C := C_nonneg b hb C hC
  induction N, hyN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 := psi_step b n (le_trans hy hn)
    have h2 := key_ineq n (le_trans hy hn)
    have h3 : Bs b n / ((n : ℝ) * ((n : ℝ) + 1)) ≤ C * Real.sqrt n / ((n : ℝ) * ((n : ℝ) + 1)) := by
      apply div_le_div_of_nonneg_right (hC n (le_trans hy hn)) (by positivity)
    have h4 : C * Real.sqrt n / ((n : ℝ) * ((n : ℝ) + 1)) ≤
        C * (2 * (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1))) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h2 hC0
    push_cast
    nlinarith

lemma sqrt_div_self (N : ℕ) (hN : 1 ≤ N) : Real.sqrt N / (N : ℝ) = 1 / Real.sqrt N := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 0 < Real.sqrt N := Real.sqrt_pos.mpr h1
  have h3 : Real.sqrt N ^ 2 = N := Real.sq_sqrt h1.le
  rw [div_eq_div_iff (by positivity) h2.ne']
  nlinarith

lemma S_bound (b : ℕ → ℝ) (hb : ∀ d, 0 ≤ b d) (C : ℝ)
    (hC : ∀ N : ℕ, 1 ≤ N → Bs b N ≤ C * Real.sqrt N) (y : ℕ) (hy : 1 ≤ y) :
    Ss b y ≤ 3 * C := by
  have hC0 : 0 ≤ C := C_nonneg b hb C hC
  have h1 := psi_tel b hb C hC 1 y le_rfl hy
  have h2 : Psi b 1 = 0 := by simp [Psi, Ss, Bs]
  rw [h2] at h1
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at h1
  have h3 : 0 ≤ 1 / Real.sqrt y := by positivity
  have h4 : Bs b y / (y : ℝ) ≤ C * Real.sqrt y / (y : ℝ) :=
    div_le_div_of_nonneg_right (hC y hy) (by positivity)
  have h5 : C * Real.sqrt y / (y : ℝ) = C * (1 / Real.sqrt y) := by
    rw [mul_div_assoc, sqrt_div_self y hy]
  have h6 : 1 / Real.sqrt y ≤ 1 := by
    have : (1 : ℝ) ≤ Real.sqrt y := by
      rw [Real.one_le_sqrt]; exact_mod_cast hy
    rw [div_le_one (by linarith)]; exact this
  have h7 : Ss b y = Psi b y + Bs b y / (y : ℝ) := by unfold Psi; ring
  nlinarith

lemma tail_bound (b : ℕ → ℝ) (hb : ∀ d, 0 ≤ b d) (C : ℝ)
    (hC : ∀ N : ℕ, 1 ≤ N → Bs b N ≤ C * Real.sqrt N) (y N : ℕ) (hy : 1 ≤ y) (hyN : y ≤ N) :
    Ss b N - Ss b y ≤ 2 * C * (1 / Real.sqrt y) := by
  have hC0 : 0 ≤ C := C_nonneg b hb C hC
  have hN : 1 ≤ N := le_trans hy hyN
  have h1 := psi_tel b hb C hC y N hy hyN
  have h4 : Bs b N / (N : ℝ) ≤ C * Real.sqrt N / (N : ℝ) :=
    div_le_div_of_nonneg_right (hC N hN) (by positivity)
  have h5 : C * Real.sqrt N / (N : ℝ) = C * (1 / Real.sqrt N) := by
    rw [mul_div_assoc, sqrt_div_self N hN]
  have h6 : 0 ≤ Bs b y / (y : ℝ) := by
    apply div_nonneg
    · unfold Bs; exact Finset.sum_nonneg (fun d _ => hb d)
    · positivity
  have h7 : Ss b N - Ss b y = (Psi b N - Psi b y) + Bs b N / (N : ℝ) - Bs b y / (y : ℝ) := by
    unfold Psi; ring
  have h8 : 0 ≤ 1 / Real.sqrt N := by positivity
  nlinarith

lemma sum_split (g : ℕ → ℝ) (y N : ℕ) (hyN : y ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, g d = ∑ d ∈ Finset.Icc 1 y, g d + ∑ d ∈ Finset.Ioc y N, g d := by
  have e : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e N, e y, Finset.sum_Ioc_consecutive _ (Nat.zero_le y) hyN]

lemma main_bound (c : ℝ) (hc : 1 < c) (a : ℕ → ℝ) (F : ℝ → ℝ)
    (hA : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∑ d ∈ Finset.Icc 1 N, |a d| ≤ C * Real.sqrt N)
    (hF : ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → |F N| ≤ C * N / (Real.log N) ^ c)
    (hB : ∃ B : ℝ, ∀ N : ℝ, 1 ≤ N → N < 2 → |F N| ≤ B) :
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, a d * F (x / d)| ≤ K * x / (Real.log x) ^ c := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨CF0, hCF0⟩ := hF
  obtain ⟨B, hBB⟩ := hB
  set b : ℕ → ℝ := fun d => |a d| with hbdef
  have hb : ∀ d, 0 ≤ b d := fun d => abs_nonneg _
  have hC' : ∀ N : ℕ, 1 ≤ N → Bs b N ≤ C * Real.sqrt N := fun N hN => hC N hN
  have hC0 : 0 ≤ C := C_nonneg b hb C hC'
  set CF : ℝ := |CF0| with hCF
  have hCF0' : 0 ≤ CF := abs_nonneg _
  have hF2 : ∀ N : ℝ, 2 ≤ N → |F N| ≤ CF * N / (Real.log N) ^ c := by
    intro N hN
    refine le_trans (hCF0 N hN) ?_
    apply div_le_div_of_nonneg_right _ (by
      apply Real.rpow_nonneg
      exact Real.log_nonneg (by linarith))
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2c : 0 < (Real.log 2) ^ c := Real.rpow_pos_of_pos hlog2 c
  set KF : ℝ := CF / (Real.log 2) ^ c + |B| with hKF
  have hKF0 : 0 ≤ KF := by positivity
  have hc0 : 0 < c := by linarith
  -- bound for F at arguments >= 1
  have hFbig : ∀ N : ℝ, 1 ≤ N → |F N| ≤ KF * N := by
    intro N hN
    by_cases h2 : 2 ≤ N
    · have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) h2
      have h3 : (Real.log 2) ^ c ≤ (Real.log N) ^ c :=
        Real.rpow_le_rpow hlog2.le hlN hc0.le
      have h4 : CF * N / (Real.log N) ^ c ≤ CF * N / (Real.log 2) ^ c :=
        div_le_div_of_nonneg_left (by positivity) hl2c h3
      have h5 : CF * N / (Real.log 2) ^ c = CF / (Real.log 2) ^ c * N := by ring
      have h6 : 0 ≤ |B| * N := by positivity
      have : KF * N = CF / (Real.log 2) ^ c * N + |B| * N := by rw [hKF]; ring
      have := hF2 N h2
      nlinarith
    · push Not at h2
      have h3 := hBB N hN h2
      have h4 : |B| * 1 ≤ |B| * N := mul_le_mul_of_nonneg_left hN (abs_nonneg _)
      have h5 : 0 ≤ CF / (Real.log 2) ^ c * N := by positivity
      have : KF * N = CF / (Real.log 2) ^ c * N + |B| * N := by rw [hKF]; ring
      nlinarith [le_abs_self B]
  -- the constants
  set P : ℝ := (4 * c) ^ c * Real.sqrt 2 with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨3 * C * CF * 2 ^ c + 2 * C * KF * P, 16, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hsx4 : 4 ≤ Real.sqrt x := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hLc : 0 < (Real.log x) ^ c := Real.rpow_pos_of_pos hL c
  set y : ℕ := ⌊Real.sqrt x⌋₊ with hy
  set N : ℕ := ⌊x⌋₊ with hN
  have hy1 : 1 ≤ y := Nat.le_floor (by norm_num; linarith)
  have hyr : (y : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg _)
  have hyr2 : Real.sqrt x < y + 1 := Nat.lt_floor_add_one _
  have hNr : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hyN : y ≤ N := by
    apply Nat.floor_le_floor
    nlinarith
  have hyhalf : Real.sqrt x / 2 ≤ y := by linarith
  -- split
  have hsum : |∑ d ∈ Finset.Icc 1 N, a d * F (x / d)| ≤
      ∑ d ∈ Finset.Icc 1 y, |a d| * |F (x / d)| + ∑ d ∈ Finset.Ioc y N, |a d| * |F (x / d)| := by
    rw [← sum_split (fun d => |a d| * |F (x / d)|) y N hyN]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro d _
    rw [abs_mul]
  -- part 1
  have hpart1 : ∑ d ∈ Finset.Icc 1 y, |a d| * |F (x / d)| ≤
      3 * C * (CF * 2 ^ c * x / (Real.log x) ^ c) := by
    have hterm : ∀ d ∈ Finset.Icc 1 y, |a d| * |F (x / d)| ≤
        (b d / (d : ℝ)) * (CF * 2 ^ c * x / (Real.log x) ^ c) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
      have hdr : (d : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast hd.2) hyr
      have hxd : Real.sqrt x ≤ x / d := by
        rw [le_div_iff₀ hd0]
        nlinarith
      have hxd2 : 2 ≤ x / d := by linarith
      have hlogd : Real.log d ≤ Real.log x / 2 := by
        have : Real.log d ≤ Real.log (Real.sqrt x) := Real.log_le_log hd0 hdr
        rwa [Real.log_sqrt hx0.le] at this
      have hlog : Real.log x / 2 ≤ Real.log (x / d) := by
        rw [Real.log_div hx0.ne' hd0.ne']
        linarith
      have h1 := hF2 _ hxd2
      have h2 : (Real.log x / 2) ^ c ≤ (Real.log (x / d)) ^ c :=
        Real.rpow_le_rpow (by positivity) hlog hc0.le
      have h3 : (Real.log x / 2) ^ c = (Real.log x) ^ c / 2 ^ c := Real.div_rpow hL.le (by norm_num) c
      have h2c : (0 : ℝ) < 2 ^ c := Real.rpow_pos_of_pos (by norm_num) c
      have h4 : CF * (x / d) / (Real.log (x / d)) ^ c ≤ CF * (x / d) / ((Real.log x) ^ c / 2 ^ c) := by
        rw [← h3]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      have h5 : CF * (x / d) / ((Real.log x) ^ c / 2 ^ c) =
          CF * 2 ^ c * x / (Real.log x) ^ c / d := by
        field_simp
      have h6 : |F (x / d)| ≤ CF * 2 ^ c * x / (Real.log x) ^ c / d := by
        rw [← h5]; exact le_trans h1 h4
      calc |a d| * |F (x / d)| ≤ b d * (CF * 2 ^ c * x / (Real.log x) ^ c / d) :=
            mul_le_mul_of_nonneg_left h6 (hb d)
        _ = (b d / (d : ℝ)) * (CF * 2 ^ c * x / (Real.log x) ^ c) := by ring
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_mul]
    have hS := S_bound b hb C hC' y hy1
    have h0 : 0 ≤ CF * 2 ^ c * x / (Real.log x) ^ c := by positivity
    have : ∑ d ∈ Finset.Icc 1 y, b d / (d : ℝ) = Ss b y := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_right hS h0
  -- part 2
  have hpart2 : ∑ d ∈ Finset.Ioc y N, |a d| * |F (x / d)| ≤
      2 * C * (1 / Real.sqrt y) * (KF * x) := by
    have hterm : ∀ d ∈ Finset.Ioc y N, |a d| * |F (x / d)| ≤
        (b d / (d : ℝ)) * (KF * x) := by
      intro d hd
      rw [Finset.mem_Ioc] at hd
      have hd1 : 1 ≤ d := le_trans hy1 hd.1.le
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
      have hdx : (d : ℝ) ≤ x := le_trans (by exact_mod_cast hd.2) hNr
      have hxd : 1 ≤ x / d := by rw [le_div_iff₀ hd0]; linarith
      have h1 := hFbig _ hxd
      calc |a d| * |F (x / d)| ≤ b d * (KF * (x / d)) := mul_le_mul_of_nonneg_left h1 (hb d)
        _ = (b d / (d : ℝ)) * (KF * x) := by ring
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_mul]
    have hS := tail_bound b hb C hC' y N hy1 hyN
    have h0 : 0 ≤ KF * x := by positivity
    have : ∑ d ∈ Finset.Ioc y N, b d / (d : ℝ) = Ss b N - Ss b y := by
      have := sum_split (fun d => b d / (d : ℝ)) y N hyN
      unfold Ss
      linarith
    rw [this]
    exact mul_le_mul_of_nonneg_right hS h0
  -- log vs power
  have hz : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    norm_num
  have hlogle : (Real.log x) ^ c ≤ (4 * c) ^ c * x ^ ((1 : ℝ) / 4) := by
    have hε : (0 : ℝ) < 1 / (4 * c) := by positivity
    have h1 := Real.log_le_rpow_div hx0.le hε
    have h2 : (Real.log x) ^ c ≤ (x ^ (1 / (4 * c)) / (1 / (4 * c))) ^ c :=
      Real.rpow_le_rpow hL.le h1 hc0.le
    refine le_trans h2 (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) hε.le, ← Real.rpow_mul hx0.le]
    have : 1 / (4 * c) * c = 1 / 4 := by field_simp
    rw [this]
    have h4 : (1 / (4 * c)) ^ c = ((4 * c) ^ c)⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity)]
    rw [h4, div_inv_eq_mul]
    ring
  have hzy : x ^ ((1 : ℝ) / 4) ≤ Real.sqrt 2 * Real.sqrt y := by
    rw [← hz, ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    linarith
  have hy0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by exact_mod_cast hy1)
  have hLP : (Real.log x) ^ c ≤ P * Real.sqrt y := by
    calc (Real.log x) ^ c ≤ (4 * c) ^ c * x ^ ((1 : ℝ) / 4) := hlogle
      _ ≤ (4 * c) ^ c * (Real.sqrt 2 * Real.sqrt y) :=
          mul_le_mul_of_nonneg_left hzy (by positivity)
      _ = P * Real.sqrt y := by rw [hP]; ring
  have hinv : 1 / Real.sqrt y ≤ P / (Real.log x) ^ c := by
    rw [div_le_div_iff₀ hy0 hLc]
    linarith
  have hfin2 : 2 * C * (1 / Real.sqrt y) * (KF * x) ≤ 2 * C * KF * P * x / (Real.log x) ^ c := by
    have h0 : 0 ≤ 2 * C * (KF * x) := by positivity
    calc 2 * C * (1 / Real.sqrt y) * (KF * x) = (2 * C * (KF * x)) * (1 / Real.sqrt y) := by ring
      _ ≤ (2 * C * (KF * x)) * (P / (Real.log x) ^ c) := mul_le_mul_of_nonneg_left hinv h0
      _ = 2 * C * KF * P * x / (Real.log x) ^ c := by ring
  have hfin1 : 3 * C * (CF * 2 ^ c * x / (Real.log x) ^ c) =
      3 * C * CF * 2 ^ c * x / (Real.log x) ^ c := by ring
  have hgoal : (3 * C * CF * 2 ^ c + 2 * C * KF * P) * x / (Real.log x) ^ c =
      3 * C * CF * 2 ^ c * x / (Real.log x) ^ c + 2 * C * KF * P * x / (Real.log x) ^ c := by
    ring
  rw [hgoal]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_369865.main := by
  intro c hc
  refine ⟨fun a F hA hF hB => main_bound c hc a F hA hF hB, ?_⟩
  refine ⟨fun d => if d = 1 then 1 else 0,
    fun N => if 2 ≤ N then N / (Real.log N) ^ c else 0, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, fun N hN => ?_⟩
    have : ∑ d ∈ Finset.Icc 1 N, |(if d = 1 then (1 : ℝ) else 0)| = 1 := by
      have : ∀ d : ℕ, |(if d = 1 then (1 : ℝ) else 0)| = if d = 1 then 1 else 0 := by
        intro d; split_ifs <;> simp
      simp only [this]
      rw [Finset.sum_ite_eq']
      simp [hN]
    rw [this]
    have h : (1 : ℝ) ≤ Real.sqrt N := by
      rw [Real.one_le_sqrt]; exact_mod_cast hN
    linarith
  · refine ⟨1, fun N hN => ?_⟩
    simp only [hN, if_true]
    have h0 : 0 ≤ N / (Real.log N) ^ c := by
      have : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
      positivity
    rw [abs_of_nonneg h0]
    apply le_of_eq
    ring
  · refine ⟨0, fun N hN1 hN2 => ?_⟩
    have : ¬ (2 ≤ N) := by linarith
    simp [this]
  · intro x hx
    have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    rw [Finset.sum_eq_single 1]
    · simp [hx]
    · intro d _ hd
      simp [hd]
    · intro h
      exfalso
      apply h
      simp [hfl]
