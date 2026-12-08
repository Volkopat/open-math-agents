import OMAStatements.S_mo_319132

open OMA.S_mo_319132 MeasureTheory ProbabilityTheory

open scoped Classical

def posS (x : ℤ) (ε : ℕ → ℤ) (n : ℕ) : ℤ := x + ∑ i ∈ Finset.range n, ε i

def E1 (N : ℕ) (T : ℕ) (x : ℤ) (ε : ℕ → ℤ) : Prop :=
  ∃ n ≤ T, posS x ε n = N ∧ ∀ m ≤ n, posS x ε m ≠ -(N : ℤ)

def E2 (N : ℕ) (T : ℕ) (x : ℤ) (ε : ℕ → ℤ) : Prop :=
  ∃ n ≤ T, posS x ε n = (1 - (N : ℤ)) ∧ ∀ m ≤ n, posS x ε m ≠ (N : ℤ) + 1

def consS (a : ℤ) (ε : ℕ → ℤ) : ℕ → ℤ
  | 0 => a
  | i + 1 => ε i

lemma posS_zero (x : ℤ) (ε : ℕ → ℤ) : posS x ε 0 = x := by simp [posS]

lemma posS_cons (x a : ℤ) (ε : ℕ → ℤ) (n : ℕ) :
    posS x (consS a ε) (n + 1) = posS (x + a) ε n := by
  unfold posS
  rw [Finset.sum_range_succ']
  simp only [consS]
  ring

lemma E1_succ (N T : ℕ) (x a : ℤ) (ε : ℕ → ℤ) :
    E1 N (T + 1) x (consS a ε) ↔ x ≠ -(N : ℤ) ∧ (x = N ∨ E1 N T (x + a) ε) := by
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    refine ⟨by simpa [posS_zero] using h2 0 (Nat.zero_le _), ?_⟩
    cases n with
    | zero => left; simpa [posS_zero] using h1
    | succ n =>
      right
      refine ⟨n, by omega, by simpa [posS_cons] using h1, fun m hm => ?_⟩
      simpa [posS_cons] using h2 (m + 1) (by omega)
  · rintro ⟨hx, hx2⟩
    rcases hx2 with hx2 | ⟨n, hn, h1, h2⟩
    · refine ⟨0, Nat.zero_le _, by simpa [posS_zero] using hx2, fun m hm => ?_⟩
      have : m = 0 := by omega
      subst this
      simpa [posS_zero] using hx
    · refine ⟨n + 1, by omega, by simpa [posS_cons] using h1, fun m hm => ?_⟩
      cases m with
      | zero => simpa [posS_zero] using hx
      | succ m => simpa [posS_cons] using h2 m (by omega)

lemma E2_succ (N T : ℕ) (x a : ℤ) (ε : ℕ → ℤ) :
    E2 N (T + 1) x (consS a ε) ↔
      x ≠ (N : ℤ) + 1 ∧ (x = (1 - (N : ℤ)) ∨ E2 N T (x + a) ε) := by
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    refine ⟨by simpa [posS_zero] using h2 0 (Nat.zero_le _), ?_⟩
    cases n with
    | zero => left; simpa [posS_zero] using h1
    | succ n =>
      right
      refine ⟨n, by omega, by simpa [posS_cons] using h1, fun m hm => ?_⟩
      simpa [posS_cons] using h2 (m + 1) (by omega)
  · rintro ⟨hx, hx2⟩
    rcases hx2 with hx2 | ⟨n, hn, h1, h2⟩
    · refine ⟨0, Nat.zero_le _, by simpa [posS_zero] using hx2, fun m hm => ?_⟩
      have : m = 0 := by omega
      subst this
      simpa [posS_zero] using hx
    · refine ⟨n + 1, by omega, by simpa [posS_cons] using h1, fun m hm => ?_⟩
      cases m with
      | zero => simpa [posS_zero] using hx
      | succ m => simpa [posS_cons] using h2 m (by omega)

lemma E1_zero (N : ℕ) (hN : 0 < N) (x : ℤ) (ε : ℕ → ℤ) : E1 N 0 x ε ↔ x = N := by
  constructor
  · rintro ⟨n, hn, h1, _⟩
    have : n = 0 := by omega
    subst this
    simpa [posS_zero] using h1
  · intro h
    refine ⟨0, le_refl _, by simpa [posS_zero] using h, fun m hm => ?_⟩
    have : m = 0 := by omega
    subst this
    rw [posS_zero, h]
    omega

lemma E2_zero (N : ℕ) (hN : 0 < N) (x : ℤ) (ε : ℕ → ℤ) : E2 N 0 x ε ↔ x = (1 - (N : ℤ)) := by
  constructor
  · rintro ⟨n, hn, h1, _⟩
    have : n = 0 := by omega
    subst this
    simpa [posS_zero] using h1
  · intro h
    refine ⟨0, le_refl _, by simpa [posS_zero] using h, fun m hm => ?_⟩
    have : m = 0 := by omega
    subst this
    rw [posS_zero, h]
    omega

/-- Sign sequence extending a finite choice by zeros. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

def extS {T : ℕ} (σ : Fin T → Bool) : ℕ → ℤ := fun i => if h : i < T then sgn (σ ⟨i, h⟩) else 0

lemma extS_cons {T : ℕ} (b : Bool) (σ : Fin T → Bool) :
    extS (Fin.cons b σ : Fin (T + 1) → Bool) = consS (sgn b) (extS σ) := by
  funext i
  cases i with
  | zero => simp [extS, consS]
  | succ k =>
    by_cases h : k < T
    · have h' : k + 1 < T + 1 := by omega
      have : (⟨k + 1, h'⟩ : Fin (T + 1)) = Fin.succ ⟨k, h⟩ := rfl
      simp only [extS, consS, dif_pos h, dif_pos h']
      rw [this, Fin.cons_succ]
    · have h' : ¬ (k + 1 < T + 1) := by omega
      simp [extS, consS, h, h']

noncomputable def cntS (R : (ℕ → ℤ) → Prop) (T : ℕ) : ℝ :=
  ∑ σ : Fin T → Bool, if R (extS σ) then 1 else 0

lemma cntS_succ (R R1 R2 : (ℕ → ℤ) → Prop) (T : ℕ)
    (h1 : ∀ ε, R (consS 1 ε) ↔ R1 ε) (h2 : ∀ ε, R (consS (-1) ε) ↔ R2 ε) :
    cntS R (T + 1) = cntS R1 T + cntS R2 T := by
  unfold cntS
  rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  have e : ∀ (b : Bool) (y : Fin T → Bool),
      (Fin.consEquiv fun _ : Fin (T + 1) => Bool) (b, y) = Fin.cons b y := fun _ _ => rfl
  have s1 : sgn true = 1 := by simp [sgn]
  have s2 : sgn false = -1 := by simp [sgn]
  simp only [e, extS_cons, s1, s2]
  congr 1
  · apply Finset.sum_congr rfl; intro σ _; simp only [h1]
  · apply Finset.sum_congr rfl; intro σ _; simp only [h2]

lemma cntS_true (T : ℕ) : cntS (fun _ => True) T = 2 ^ T := by
  simp [cntS]

lemma cntS_false (T : ℕ) : cntS (fun _ => False) T = 0 := by
  simp [cntS]

noncomputable def valS (R : (ℕ → ℤ) → Prop) (T : ℕ) : ℝ := cntS R T / 2 ^ T

lemma valS_succ (R R1 R2 : (ℕ → ℤ) → Prop) (T : ℕ)
    (h1 : ∀ ε, R (consS 1 ε) ↔ R1 ε) (h2 : ∀ ε, R (consS (-1) ε) ↔ R2 ε) :
    valS R (T + 1) = (valS R1 T + valS R2 T) / 2 := by
  unfold valS
  rw [cntS_succ R R1 R2 T h1 h2]
  rw [pow_succ]
  field_simp

lemma valS_true (T : ℕ) : valS (fun _ => True) T = 1 := by
  unfold valS; rw [cntS_true]; field_simp

lemma valS_false (T : ℕ) : valS (fun _ => False) T = 0 := by
  unfold valS; rw [cntS_false]; simp


noncomputable def fa (N T : ℕ) (x : ℤ) : ℝ := valS (E1 N T x) T
noncomputable def fb (N T : ℕ) (x : ℤ) : ℝ := valS (E2 N T x) T
noncomputable def fc (N T : ℕ) (x : ℤ) : ℝ := valS (fun ε => E1 N T x ε ∧ E2 N T x ε) T

lemma fa_zero (N : ℕ) (hN : 0 < N) (x : ℤ) : fa N 0 x = if x = N then 1 else 0 := by
  unfold fa
  by_cases h : x = N
  · have : E1 N 0 x = fun _ => True := by
      funext ε; simp [E1_zero N hN, h]
    rw [this, valS_true]; simp [h]
  · have : E1 N 0 x = fun _ => False := by
      funext ε; simp [E1_zero N hN, h]
    rw [this, valS_false]; simp [h]

lemma fb_zero (N : ℕ) (hN : 0 < N) (x : ℤ) :
    fb N 0 x = if x = (1 - (N : ℤ)) then 1 else 0 := by
  unfold fb
  by_cases h : x = (1 - (N : ℤ))
  · have : E2 N 0 x = fun _ => True := by
      funext ε; simp [E2_zero N hN, h]
    rw [this, valS_true]; simp [h]
  · have : E2 N 0 x = fun _ => False := by
      funext ε; simp [E2_zero N hN, h]
    rw [this, valS_false]; simp [h]

lemma fc_zero (N : ℕ) (hN : 0 < N) (x : ℤ) : fc N 0 x = 0 := by
  unfold fc
  have : (fun ε => E1 N 0 x ε ∧ E2 N 0 x ε) = fun _ => False := by
    funext ε
    simp only [E1_zero N hN, E2_zero N hN, eq_iff_iff, iff_false]
    omega
  rw [this, valS_false]

lemma fa_succ (N T : ℕ) (x : ℤ) :
    fa N (T + 1) x = if x = -(N : ℤ) then 0 else if x = N then 1
      else (fa N T (x + 1) + fa N T (x - 1)) / 2 := by
  unfold fa
  by_cases h1 : x = -(N : ℤ)
  · have : E1 N (T + 1) x = fun _ => False := by
      funext ε
      apply propext
      constructor
      · rintro ⟨n, hn, h1', h2⟩
        exact h2 0 (Nat.zero_le _) (by simpa [posS_zero] using h1)
      · intro h; exact h.elim
    rw [this, valS_false, if_pos h1]
  · by_cases h2 : x = N
    · have : E1 N (T + 1) x = fun _ => True := by
        funext ε
        apply propext
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        refine ⟨0, Nat.zero_le _, by simpa [posS_zero] using h2, fun m hm => ?_⟩
        have : m = 0 := by omega
        subst this
        simpa [posS_zero] using h1
      rw [this, valS_true, if_neg h1, if_pos h2]
    · have e := valS_succ (E1 N (T + 1) x) (E1 N T (x + 1)) (E1 N T (x + -1)) T
        (fun ε => by rw [E1_succ]; simp [h1, h2])
        (fun ε => by rw [E1_succ]; simp [h1, h2])
      rw [e, if_neg h1, if_neg h2, sub_eq_add_neg]

lemma fb_succ (N T : ℕ) (x : ℤ) :
    fb N (T + 1) x = if x = (N : ℤ) + 1 then 0 else if x = (1 - (N : ℤ)) then 1
      else (fb N T (x + 1) + fb N T (x - 1)) / 2 := by
  unfold fb
  by_cases h1 : x = (N : ℤ) + 1
  · have : E2 N (T + 1) x = fun _ => False := by
      funext ε
      apply propext
      constructor
      · rintro ⟨n, hn, h1', h2⟩
        exact h2 0 (Nat.zero_le _) (by simpa [posS_zero] using h1)
      · intro h; exact h.elim
    rw [this, valS_false, if_pos h1]
  · by_cases h2 : x = (1 - (N : ℤ))
    · have : E2 N (T + 1) x = fun _ => True := by
        funext ε
        apply propext
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        refine ⟨0, Nat.zero_le _, by simpa [posS_zero] using h2, fun m hm => ?_⟩
        have : m = 0 := by omega
        subst this
        simpa [posS_zero] using h1
      rw [this, valS_true, if_neg h1, if_pos h2]
    · have e := valS_succ (E2 N (T + 1) x) (E2 N T (x + 1)) (E2 N T (x + -1)) T
        (fun ε => by rw [E2_succ]; simp [h1, h2])
        (fun ε => by rw [E2_succ]; simp [h1, h2])
      rw [e, if_neg h1, if_neg h2, sub_eq_add_neg]


lemma fc_succ (N : ℕ) (hN : 0 < N) (T : ℕ) (x : ℤ) :
    fc N (T + 1) x = if x = -(N : ℤ) ∨ x = (N : ℤ) + 1 then 0
      else if x = N then (fb N T (x + 1) + fb N T (x - 1)) / 2
      else if x = 1 - (N : ℤ) then (fa N T (x + 1) + fa N T (x - 1)) / 2
      else (fc N T (x + 1) + fc N T (x - 1)) / 2 := by
  unfold fc
  by_cases h1 : x = -(N : ℤ) ∨ x = (N : ℤ) + 1
  · have : (fun ε => E1 N (T + 1) x ε ∧ E2 N (T + 1) x ε) = fun _ => False := by
      funext ε
      apply propext
      constructor
      · rintro ⟨⟨n, hn, h1', h2⟩, ⟨n', hn', h1'', h2'⟩⟩
        rcases h1 with h1 | h1
        · exact h2 0 (Nat.zero_le _) (by simpa [posS_zero] using h1)
        · exact h2' 0 (Nat.zero_le _) (by simpa [posS_zero] using h1)
      · intro h; exact h.elim
    rw [this, valS_false, if_pos h1]
  · rw [if_neg h1]
    have h1a : x ≠ -(N : ℤ) := fun h => h1 (Or.inl h)
    have h1b : x ≠ (N : ℤ) + 1 := fun h => h1 (Or.inr h)
    have f0 : N ≠ 0 := by omega
    have f1 : (N : ℤ) ≠ 1 - N := by omega
    have f2 : 1 - (N : ℤ) ≠ N := by omega
    have f3 : 1 - (N : ℤ) ≠ N + 1 := by omega
    by_cases h2 : x = N
    · rw [if_pos h2]
      have e := valS_succ (fun ε => E1 N (T + 1) x ε ∧ E2 N (T + 1) x ε) (E2 N T (x + 1))
        (E2 N T (x + -1)) T
        (fun ε => by
          rw [E1_succ, E2_succ]
          have : x ≠ 1 - (N : ℤ) := by omega
          simp [h2, f0, f1])
        (fun ε => by
          rw [E1_succ, E2_succ]
          have : x ≠ 1 - (N : ℤ) := by omega
          simp [h2, f0, f1])
      rw [e, sub_eq_add_neg]
      rfl
    · rw [if_neg h2]
      by_cases h3 : x = 1 - (N : ℤ)
      · rw [if_pos h3]
        have e := valS_succ (fun ε => E1 N (T + 1) x ε ∧ E2 N (T + 1) x ε) (E1 N T (x + 1))
          (E1 N T (x + -1)) T
          (fun ε => by
            rw [E1_succ, E2_succ]
            simp [h3, f2, f3])
          (fun ε => by
            rw [E1_succ, E2_succ]
            simp [h3, f2, f3])
        rw [e, sub_eq_add_neg]
        rfl
      · rw [if_neg h3]
        have e := valS_succ (fun ε => E1 N (T + 1) x ε ∧ E2 N (T + 1) x ε)
          (fun ε => E1 N T (x + 1) ε ∧ E2 N T (x + 1) ε)
          (fun ε => E1 N T (x + -1) ε ∧ E2 N T (x + -1) ε) T
          (fun ε => by
            rw [E1_succ, E2_succ]
            simp [h1a, h1b, h2, h3])
          (fun ε => by
            rw [E1_succ, E2_succ]
            simp [h1a, h1b, h2, h3])
        rw [e, sub_eq_add_neg]


lemma fa_props (N : ℕ) (hN : 0 < N) (T : ℕ) :
    ∀ x, 0 ≤ fa N T x ∧ fa N T x ≤ 1 ∧ fa N T x ≤ fa N (T + 1) x := by
  induction T with
  | zero =>
    intro x
    rw [fa_zero N hN, fa_succ]
    by_cases h1 : x = -(N : ℤ)
    · have : x ≠ N := by omega
      rw [if_neg this, if_pos h1]
      norm_num
    · by_cases h2 : x = N
      · rw [if_pos h2, if_neg h1, if_pos h2]
        norm_num
      · rw [if_neg h1, if_neg h2, fa_zero N hN, fa_zero N hN, if_neg h2]
        refine ⟨le_refl _, by norm_num, ?_⟩
        split_ifs <;> norm_num
  | succ T ih =>
    intro x
    rw [fa_succ N T x, fa_succ N (T + 1) x]
    by_cases h1 : x = -(N : ℤ)
    · rw [if_pos h1, if_pos h1]
      norm_num
    · by_cases h2 : x = N
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        norm_num
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        have a1 := ih (x + 1)
        have a2 := ih (x - 1)
        refine ⟨by linarith [a1.1, a2.1], by linarith [a1.2.1, a2.2.1], by linarith [a1.2.2, a2.2.2]⟩

lemma fb_props (N : ℕ) (hN : 0 < N) (T : ℕ) :
    ∀ x, 0 ≤ fb N T x ∧ fb N T x ≤ 1 ∧ fb N T x ≤ fb N (T + 1) x := by
  induction T with
  | zero =>
    intro x
    rw [fb_zero N hN, fb_succ]
    by_cases h1 : x = (N : ℤ) + 1
    · have : x ≠ 1 - (N : ℤ) := by omega
      rw [if_neg this, if_pos h1]
      norm_num
    · by_cases h2 : x = 1 - (N : ℤ)
      · rw [if_pos h2, if_neg h1, if_pos h2]
        norm_num
      · rw [if_neg h1, if_neg h2, fb_zero N hN, fb_zero N hN, if_neg h2]
        refine ⟨le_refl _, by norm_num, ?_⟩
        split_ifs <;> norm_num
  | succ T ih =>
    intro x
    rw [fb_succ N T x, fb_succ N (T + 1) x]
    by_cases h1 : x = (N : ℤ) + 1
    · rw [if_pos h1, if_pos h1]
      norm_num
    · by_cases h2 : x = 1 - (N : ℤ)
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        norm_num
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        have a1 := ih (x + 1)
        have a2 := ih (x - 1)
        refine ⟨by linarith [a1.1, a2.1], by linarith [a1.2.1, a2.2.1], by linarith [a1.2.2, a2.2.2]⟩

lemma fc_props (N : ℕ) (hN : 0 < N) (T : ℕ) :
    ∀ x, 0 ≤ fc N T x ∧ fc N T x ≤ 1 ∧ fc N T x ≤ fc N (T + 1) x := by
  induction T with
  | zero =>
    intro x
    rw [fc_zero N hN]
    refine ⟨le_refl _, by norm_num, ?_⟩
    rw [fc_succ N hN]
    split_ifs
    · exact le_refl _
    · have := (fb_props N hN 0 (x + 1)).1
      have := (fb_props N hN 0 (x - 1)).1
      linarith
    · have := (fa_props N hN 0 (x + 1)).1
      have := (fa_props N hN 0 (x - 1)).1
      linarith
    · rw [fc_zero N hN, fc_zero N hN]; norm_num
  | succ T ih =>
    intro x
    rw [fc_succ N hN T x, fc_succ N hN (T + 1) x]
    split_ifs
    · norm_num
    · have a1 := fb_props N hN T (x + 1)
      have a2 := fb_props N hN T (x - 1)
      refine ⟨by linarith [a1.1, a2.1], by linarith [a1.2.1, a2.2.1], by linarith [a1.2.2, a2.2.2]⟩
    · have a1 := fa_props N hN T (x + 1)
      have a2 := fa_props N hN T (x - 1)
      refine ⟨by linarith [a1.1, a2.1], by linarith [a1.2.1, a2.2.1], by linarith [a1.2.2, a2.2.2]⟩
    · have a1 := ih (x + 1)
      have a2 := ih (x - 1)
      refine ⟨by linarith [a1.1, a2.1], by linarith [a1.2.1, a2.2.1], by linarith [a1.2.2, a2.2.2]⟩

lemma harm_affine (f : ℤ → ℝ) (l r : ℤ) (hlr : l < r)
    (h : ∀ x, l < x → x < r → f x = (f (x + 1) + f (x - 1)) / 2) :
    ∀ x, l ≤ x → x ≤ r → f x = f l + ((x : ℝ) - l) * (f r - f l) / ((r : ℝ) - l) := by
  set d := f (l + 1) - f l with hd
  have key : ∀ k : ℕ, l + ((k : ℤ) + 1) ≤ r →
      f (l + k) = f l + k * d ∧ f (l + k + 1) = f l + (k + 1) * d := by
    intro k
    induction k with
    | zero => intro _; simp [hd]
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by push_cast at hk; omega)
      refine ⟨by push_cast; rw [← add_assoc]; exact i2.trans (by ring), ?_⟩
      have := h (l + k + 1) (by omega) (by push_cast at hk; omega)
      have e1 : l + k + 1 - 1 = l + k := by ring
      rw [e1, i1, i2] at this
      push_cast
      have e2 : l + ((k : ℤ) + 1) + 1 = l + k + 1 + 1 := by ring
      rw [e2]
      linarith
  have hr : f r = f l + ((r : ℝ) - l) * d := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, r = l + k := ⟨(r - l).toNat, by omega⟩
    have hk0 : 1 ≤ k := by omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := (key j (by omega)).2
    rw [hk]
    push_cast
    rw [show l + ((j : ℤ) + 1) = l + j + 1 by ring, this]
    ring
  intro x hx1 hx2
  have hpos : (0 : ℝ) < (r : ℝ) - l := by
    have : (l : ℝ) < r := by exact_mod_cast hlr
    linarith
  have hd' : d = (f r - f l) / ((r : ℝ) - l) := by
    field_simp
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x = l + k := ⟨(x - l).toNat, by omega⟩
  by_cases hk0 : k = 0
  · subst hk0
    have : x = l := by simpa using hk
    subst this
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := (key j (by omega)).2
    have e : x = l + j + 1 := by rw [hk]; push_cast; ring
    rw [e, this, hd']
    have : ((l + j + 1 : ℤ) : ℝ) - l = (j : ℝ) + 1 := by push_cast; ring
    rw [this]
    field_simp


open Filter Topology

lemma lim_mono (u : ℕ → ℝ) (h : ∀ T, u T ≤ u (T + 1)) (hb : ∀ T, u T ≤ 1) :
    Tendsto u atTop (𝓝 (⨆ T, u T)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ h) ⟨1, by rintro _ ⟨T, rfl⟩; exact hb T⟩

lemma lim_rec (u v : ℕ → ℝ) (L M : ℝ) (hu : Tendsto u atTop (𝓝 L))
    (hv : Tendsto v atTop (𝓝 M)) (h : ∀ T, u (T + 1) = v T) : L = M := by
  have h1 : Tendsto (fun T => u (T + 1)) atTop (𝓝 L) := hu.comp (tendsto_add_atTop_nat 1)
  have h2 : (fun T => u (T + 1)) = v := funext h
  rw [h2] at h1
  exact tendsto_nhds_unique h1 hv

noncomputable def al (N : ℕ) (x : ℤ) : ℝ := ⨆ T, fa N T x
noncomputable def be (N : ℕ) (x : ℤ) : ℝ := ⨆ T, fb N T x
noncomputable def ga (N : ℕ) (x : ℤ) : ℝ := ⨆ T, fc N T x

lemma al_tend (N : ℕ) (hN : 0 < N) (x : ℤ) : Tendsto (fun T => fa N T x) atTop (𝓝 (al N x)) :=
  lim_mono _ (fun T => (fa_props N hN T x).2.2) (fun T => (fa_props N hN T x).2.1)

lemma be_tend (N : ℕ) (hN : 0 < N) (x : ℤ) : Tendsto (fun T => fb N T x) atTop (𝓝 (be N x)) :=
  lim_mono _ (fun T => (fb_props N hN T x).2.2) (fun T => (fb_props N hN T x).2.1)

lemma ga_tend (N : ℕ) (hN : 0 < N) (x : ℤ) : Tendsto (fun T => fc N T x) atTop (𝓝 (ga N x)) :=
  lim_mono _ (fun T => (fc_props N hN T x).2.2) (fun T => (fc_props N hN T x).2.1)

lemma al_left (N : ℕ) (hN : 0 < N) : al N (-(N : ℤ)) = 0 := by
  refine lim_rec _ (fun _ => (0 : ℝ)) _ _ (al_tend N hN _) tendsto_const_nhds (fun T => ?_)
  rw [fa_succ, if_pos rfl]

lemma al_left_sub (N : ℕ) (hN : 0 < N) : al N (1 - (N : ℤ) - 1) = 0 := by
  have : 1 - (N : ℤ) - 1 = -(N : ℤ) := by ring
  rw [this, al_left N hN]

lemma al_right (N : ℕ) (hN : 0 < N) : al N (N : ℤ) = 1 := by
  refine lim_rec _ (fun _ => (1 : ℝ)) _ _ (al_tend N hN _) tendsto_const_nhds (fun T => ?_)
  rw [fa_succ, if_neg (by omega), if_pos rfl]

lemma al_harm (N : ℕ) (hN : 0 < N) (x : ℤ) (h1 : x ≠ -(N : ℤ)) (h2 : x ≠ N) :
    al N x = (al N (x + 1) + al N (x - 1)) / 2 := by
  refine lim_rec _ (fun T => (fa N T (x + 1) + fa N T (x - 1)) / 2) _ _ (al_tend N hN _)
    (((al_tend N hN _).add (al_tend N hN _)).div_const 2) (fun T => ?_)
  rw [fa_succ, if_neg h1, if_neg h2]

lemma be_right (N : ℕ) (hN : 0 < N) : be N ((N : ℤ) + 1) = 0 := by
  refine lim_rec _ (fun _ => (0 : ℝ)) _ _ (be_tend N hN _) tendsto_const_nhds (fun T => ?_)
  rw [fb_succ, if_pos rfl]

lemma be_left (N : ℕ) (hN : 0 < N) : be N (1 - (N : ℤ)) = 1 := by
  refine lim_rec _ (fun _ => (1 : ℝ)) _ _ (be_tend N hN _) tendsto_const_nhds (fun T => ?_)
  rw [fb_succ, if_neg (by omega), if_pos rfl]

lemma be_harm (N : ℕ) (hN : 0 < N) (x : ℤ) (h1 : x ≠ (N : ℤ) + 1) (h2 : x ≠ 1 - (N : ℤ)) :
    be N x = (be N (x + 1) + be N (x - 1)) / 2 := by
  refine lim_rec _ (fun T => (fb N T (x + 1) + fb N T (x - 1)) / 2) _ _ (be_tend N hN _)
    (((be_tend N hN _).add (be_tend N hN _)).div_const 2) (fun T => ?_)
  rw [fb_succ, if_neg h1, if_neg h2]

lemma ga_right (N : ℕ) (hN : 0 < N) : ga N (N : ℤ) = (be N ((N : ℤ) + 1) + be N ((N : ℤ) - 1)) / 2 := by
  refine lim_rec _ (fun T => (fb N T ((N : ℤ) + 1) + fb N T ((N : ℤ) - 1)) / 2) _ _
    (ga_tend N hN _) (((be_tend N hN _).add (be_tend N hN _)).div_const 2) (fun T => ?_)
  rw [fc_succ N hN, if_neg (by omega), if_pos rfl]

lemma ga_left (N : ℕ) (hN : 0 < N) :
    ga N (1 - (N : ℤ)) = (al N ((1 - (N : ℤ)) + 1) + al N ((1 - (N : ℤ)) - 1)) / 2 := by
  refine lim_rec _ (fun T => (fa N T ((1 - (N : ℤ)) + 1) + fa N T ((1 - (N : ℤ)) - 1)) / 2) _ _
    (ga_tend N hN _) (((al_tend N hN _).add (al_tend N hN _)).div_const 2) (fun T => ?_)
  rw [fc_succ N hN, if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma ga_harm (N : ℕ) (hN : 0 < N) (x : ℤ) (h1 : x ≠ -(N : ℤ)) (h2 : x ≠ (N : ℤ) + 1)
    (h3 : x ≠ N) (h4 : x ≠ 1 - (N : ℤ)) :
    ga N x = (ga N (x + 1) + ga N (x - 1)) / 2 := by
  refine lim_rec _ (fun T => (fc N T (x + 1) + fc N T (x - 1)) / 2) _ _ (ga_tend N hN _)
    (((ga_tend N hN _).add (ga_tend N hN _)).div_const 2) (fun T => ?_)
  rw [fc_succ N hN, if_neg (by tauto), if_neg h3, if_neg h4]

lemma al_val (N : ℕ) (hN : 0 < N) (x : ℤ) (h1 : -(N : ℤ) ≤ x) (h2 : x ≤ N) :
    al N x = ((x : ℝ) + N) / (2 * N) := by
  have := harm_affine (al N) (-(N : ℤ)) N (by omega)
    (fun y hy1 hy2 => al_harm N hN y (by omega) (by omega)) x h1 h2
  rw [this, al_left N hN, al_right N hN]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  push_cast
  field_simp
  ring

lemma be_val (N : ℕ) (hN : 0 < N) (x : ℤ) (h1 : 1 - (N : ℤ) ≤ x) (h2 : x ≤ N + 1) :
    be N x = 1 - ((x : ℝ) - 1 + N) / (2 * N) := by
  have := harm_affine (be N) (1 - (N : ℤ)) (N + 1) (by omega)
    (fun y hy1 hy2 => be_harm N hN y (by omega) (by omega)) x h1 h2
  rw [this, be_left N hN, be_right N hN]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  push_cast
  rw [show ((N : ℝ) + 1) - (1 - N) = 2 * N by ring]
  field_simp
  ring

lemma ga_val (N : ℕ) (hN : 0 < N) : ga N 0 = 1 / (2 * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : ga N N = 1 / (2 * N) := by
    rw [ga_right N hN, be_right N hN, be_val N hN ((N : ℤ) - 1) (by omega) (by omega)]
    push_cast
    field_simp
    ring
  have hL : ga N (1 - (N : ℤ)) = 1 / (2 * N) := by
    rw [ga_left N hN, al_left_sub N hN, al_val N hN ((1 - (N : ℤ)) + 1) (by omega) (by omega)]
    push_cast
    field_simp
    ring
  have := harm_affine (ga N) (1 - (N : ℤ)) N (by omega)
    (fun y hy1 hy2 => ga_harm N hN y (by omega) (by omega) (by omega) (by omega)) 0
    (by omega) (by omega)
  rw [this, hR, hL]
  simp


lemma hit_lt_iff (X : ℕ → ℤ) (a b : ℤ) :
    hit X a < hit X b ↔ ∃ n, X n = a ∧ ∀ m ≤ n, X m ≠ b := by
  constructor
  · intro h
    unfold hit at h
    rw [iInf_lt_iff] at h
    obtain ⟨n, hn⟩ := h
    by_cases hx : X n = a
    · refine ⟨n, hx, fun m hm hmb => ?_⟩
      rw [iInf_pos hx] at hn
      have : hit X b ≤ (m : ℕ∞) := by
        unfold hit
        exact iInf₂_le m hmb
      have h2 : ((n : ℕ) : ℕ∞) < (m : ℕ∞) := lt_of_lt_of_le hn this
      have := Nat.cast_lt.mp h2
      omega
    · rw [iInf_neg hx] at hn
      exact absurd hn (not_lt_of_ge le_top)
  · rintro ⟨n, hn, hm⟩
    have h1 : hit X a ≤ (n : ℕ∞) := by
      unfold hit
      exact iInf₂_le n hn
    have h2 : ((n + 1 : ℕ) : ℕ∞) ≤ hit X b := by
      unfold hit
      refine le_iInf₂ (fun m hmb => ?_)
      have : n + 1 ≤ m := by
        by_contra hcon
        exact hm m (by omega) hmb
      exact_mod_cast this
    refine lt_of_le_of_lt h1 (lt_of_lt_of_le ?_ h2)
    exact_mod_cast Nat.lt_succ_self n

lemma posS_congr (x : ℤ) (ε ε' : ℕ → ℤ) (m : ℕ) (h : ∀ i < m, ε i = ε' i) :
    posS x ε m = posS x ε' m := by
  unfold posS
  congr 1
  exact Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

lemma E1_congr (N T : ℕ) (x : ℤ) (ε ε' : ℕ → ℤ) (h : ∀ i < T, ε i = ε' i) :
    E1 N T x ε ↔ E1 N T x ε' := by
  have key : ∀ m ≤ T, posS x ε m = posS x ε' m := fun m hm =>
    posS_congr x ε ε' m (fun i hi => h i (by omega))
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    refine ⟨n, hn, by rw [← key n hn]; exact h1, fun m hm => ?_⟩
    rw [← key m (by omega)]; exact h2 m hm
  · rintro ⟨n, hn, h1, h2⟩
    refine ⟨n, hn, by rw [key n hn]; exact h1, fun m hm => ?_⟩
    rw [key m (by omega)]; exact h2 m hm

lemma E2_congr (N T : ℕ) (x : ℤ) (ε ε' : ℕ → ℤ) (h : ∀ i < T, ε i = ε' i) :
    E2 N T x ε ↔ E2 N T x ε' := by
  have key : ∀ m ≤ T, posS x ε m = posS x ε' m := fun m hm =>
    posS_congr x ε ε' m (fun i hi => h i (by omega))
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    refine ⟨n, hn, by rw [← key n hn]; exact h1, fun m hm => ?_⟩
    rw [← key m (by omega)]; exact h2 m hm
  · rintro ⟨n, hn, h1, h2⟩
    refine ⟨n, hn, by rw [key n hn]; exact h1, fun m hm => ?_⟩
    rw [key m (by omega)]; exact h2 m hm

lemma E1_mono (N : ℕ) {T T' : ℕ} (h : T ≤ T') (x : ℤ) (ε : ℕ → ℤ) : E1 N T x ε → E1 N T' x ε := by
  rintro ⟨n, hn, h1, h2⟩
  exact ⟨n, le_trans hn h, h1, h2⟩

lemma E2_mono (N : ℕ) {T T' : ℕ} (h : T ≤ T') (x : ℤ) (ε : ℕ → ℤ) : E2 N T x ε → E2 N T' x ε := by
  rintro ⟨n, hn, h1, h2⟩
  exact ⟨n, le_trans hn h, h1, h2⟩


section prob

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ → Ω → ℤ)

lemma prob_sgn (hmeas : ∀ i, Measurable (ω i)) (hpm : ∀ i x, ω i x = 1 ∨ ω i x = -1)
    (hhalf : ∀ i, P {x | ω i x = 1} = 1 / 2) (i : ℕ) (b : Bool) :
    P (ω i ⁻¹' {sgn b}) = 1 / 2 := by
  cases b
  · have hms : MeasurableSet {x | ω i x = 1} := hmeas i (measurableSet_singleton (1 : ℤ))
    have hc : ω i ⁻¹' {sgn false} = {x | ω i x = 1}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, sgn, Set.mem_compl_iff, Set.mem_ofPred_eq]
      rcases hpm i x with h | h <;> simp [h]
    rw [hc, prob_compl_eq_one_sub hms, hhalf i, one_div, ENNReal.one_sub_inv_two]
  · have : ω i ⁻¹' {sgn true} = {x | ω i x = 1} := by
      ext x; simp [sgn]
    rw [this, hhalf i]

noncomputable def cyl (T : ℕ) (σ : Fin T → Bool) : Set Ω :=
  ⋂ i ∈ Finset.range T, ω i ⁻¹' {extS σ i}

lemma prob_cyl (hmeas : ∀ i, Measurable (ω i)) (hpm : ∀ i x, ω i x = 1 ∨ ω i x = -1)
    (hind : iIndepFun ω P) (hhalf : ∀ i, P {x | ω i x = 1} = 1 / 2) (T : ℕ) (σ : Fin T → Bool) :
    P (cyl ω T σ) = (1 / 2) ^ T := by
  unfold cyl
  rw [hind.meas_biInter (S := Finset.range T) (s := fun i => ω i ⁻¹' {extS σ i})
    (fun i _ => ⟨{extS σ i}, measurableSet_singleton _, rfl⟩)]
  rw [Finset.prod_congr rfl (g := fun _ => (1 / 2 : ENNReal))]
  · simp
  · intro i hi
    have hi' : i < T := Finset.mem_range.mp hi
    have : extS σ i = sgn (σ ⟨i, hi'⟩) := by simp [extS, hi']
    rw [this]
    exact prob_sgn P ω hmeas hpm hhalf i _

lemma meas_cyl (hmeas : ∀ i, Measurable (ω i)) (T : ℕ) (σ : Fin T → Bool) :
    MeasurableSet (cyl ω T σ) := by
  unfold cyl
  refine Finset.measurableSet_biInter _ (fun i _ => ?_)
  exact hmeas i (measurableSet_singleton _)

lemma sgn_ne (b b' : Bool) (h : b ≠ b') : sgn b ≠ sgn b' := by
  cases b <;> cases b' <;> simp_all [sgn]

omit [MeasurableSpace Ω] in
lemma cyl_disjoint (T : ℕ) (σ σ' : Fin T → Bool) (h : σ ≠ σ') : Disjoint (cyl ω T σ) (cyl ω T σ') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply h
  funext j
  have h1 : ω j x = extS σ j := by
    have := Set.mem_iInter₂.mp hx j (Finset.mem_range.mpr j.2)
    simpa using this
  have h2 : ω j x = extS σ' j := by
    have := Set.mem_iInter₂.mp hx' j (Finset.mem_range.mpr j.2)
    simpa using this
  have e1 : extS σ j = sgn (σ j) := by simp [extS, j.2]
  have e2 : extS σ' j = sgn (σ' j) := by simp [extS, j.2]
  by_contra hne
  exact sgn_ne _ _ hne (by rw [← e1, ← e2, ← h1, ← h2])

lemma prob_event (hmeas : ∀ i, Measurable (ω i)) (hpm : ∀ i x, ω i x = 1 ∨ ω i x = -1)
    (hind : iIndepFun ω P) (hhalf : ∀ i, P {x | ω i x = 1} = 1 / 2) (R : (ℕ → ℤ) → Prop) (T : ℕ)
    (hR : ∀ ε ε' : ℕ → ℤ, (∀ i < T, ε i = ε' i) → (R ε ↔ R ε')) :
    P {x | R (fun i => ω i x)} = ENNReal.ofReal (valS R T) := by
  have hset : {x | R (fun i => ω i x)} =
      ⋃ σ ∈ (Finset.univ.filter (fun σ : Fin T → Bool => R (extS σ))), cyl ω T σ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro hx
      refine ⟨fun j => decide (ω j x = 1), ?_, ?_⟩
      · have : ∀ i < T, (fun i => ω i x) i = extS (fun j : Fin T => decide (ω j x = 1)) i := by
          intro i hi
          simp only [extS, hi, dif_pos, sgn]
          rcases hpm i x with h | h <;> simp [h]
        exact (hR _ _ this).mp hx
      · unfold cyl
        refine Set.mem_iInter₂.mpr (fun i hi => ?_)
        have hi' := Finset.mem_range.mp hi
        simp only [Set.mem_preimage, Set.mem_singleton_iff, extS, hi', dif_pos, sgn]
        rcases hpm i x with h | h <;> simp [h]
    · rintro ⟨σ, hσ, hx⟩
      have : ∀ i < T, (fun i => ω i x) i = extS σ i := by
        intro i hi
        have := Set.mem_iInter₂.mp hx i (Finset.mem_range.mpr hi)
        simpa using this
      exact (hR _ _ this).mpr hσ
  rw [hset, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl (g := fun _ => (1 / 2 : ENNReal) ^ T)
      (fun σ _ => prob_cyl P ω hmeas hpm hind hhalf T σ)]
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold valS cntS
    rw [Finset.sum_boole]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
    rw [show ((2 : ℝ) ^ T) = ((2 ^ T : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    rw [one_div, ← ENNReal.inv_pow, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
  · intro σ _ σ' _ hne
    exact cyl_disjoint ω T σ σ' hne
  · intro σ _
    exact meas_cyl ω hmeas T σ

end prob

theorem OMA.solution : type_of% @OMA.S_mo_319132.main := by
  intro N hN Ω _ P _ ω hmeas hpm hind hhalf
  set QT : ℕ → Set Ω := fun T =>
    {x | E1 N T 0 (fun i => ω i x) ∧ E2 N T 0 (fun i => ω i x)} with hQT
  have hwalk : ∀ x n, walk ω x n = posS 0 (fun i => ω i x) n := by
    intro x n; simp [walk, posS]
  have hneg : -((N : ℤ) - 1) = 1 - (N : ℤ) := by ring
  have hset : {x | hit (walk ω x) N < hit (walk ω x) (-N) ∧
      hit (walk ω x) (-(N - 1)) < hit (walk ω x) (N + 1)} = ⋃ T, QT T := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hit_lt_iff, hQT, hwalk, hneg]
    constructor
    · rintro ⟨⟨n, hn1, hn2⟩, ⟨n', hn1', hn2'⟩⟩
      refine ⟨max n n', ⟨n, le_max_left _ _, hn1, hn2⟩, ⟨n', le_max_right _ _, hn1', hn2'⟩⟩
    · rintro ⟨T, ⟨n, _, hn1, hn2⟩, ⟨n', _, hn1', hn2'⟩⟩
      exact ⟨⟨n, hn1, hn2⟩, ⟨n', hn1', hn2'⟩⟩
  have hmono : Monotone QT := by
    intro T T' h x hx
    exact ⟨E1_mono N h _ _ hx.1, E2_mono N h _ _ hx.2⟩
  have hP : ∀ T, P (QT T) = ENNReal.ofReal (fc N T 0) := by
    intro T
    exact prob_event P ω hmeas hpm hind hhalf (fun ε => E1 N T 0 ε ∧ E2 N T 0 ε) T
      (fun ε ε' h => and_congr (E1_congr N T 0 ε ε' h) (E2_congr N T 0 ε ε' h))
  have t1 : Tendsto (fun T => P (QT T)) atTop (𝓝 (P (⋃ T, QT T))) :=
    tendsto_measure_iUnion_atTop hmono
  have t2 : Tendsto (fun T => P (QT T)) atTop (𝓝 (ENNReal.ofReal (1 / (2 * (N : ℝ))))) := by
    simp_rw [hP]
    rw [← ga_val N hN]
    exact (ENNReal.tendsto_ofReal (ga_tend N hN 0))
  rw [hset, tendsto_nhds_unique t1 t2]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_natCast]
  norm_num
