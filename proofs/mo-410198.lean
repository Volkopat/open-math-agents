import OMAStatements.S_mo_410198

open OMA.S_mo_410198

lemma mo410198_local (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ (x : Fin n → ℝ) (i : Fin n), ∃ b c : ℝ, ∀ t : ℝ, f (Function.update x i t) = b * t + c)
    (a : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (hle : ∀ x : Fin n → ℝ, (∀ i, |x i - a i| < r) → f x ≤ f a) :
    ∀ S : Finset (Fin n), ∀ x : Fin n → ℝ, (∀ i, |x i - a i| < r) → (∀ i ∉ S, x i = a i) →
      f x = f a := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x _ h
    have : x = a := funext fun i => h i (by simp)
    rw [this]
  | insert j S hj ih =>
    intro x hx hS
    have hy : f (Function.update x j (a j)) = f a := by
      apply ih
      · intro i
        by_cases hij : i = j
        · subst hij; simpa using hr
        · simpa [Function.update_of_ne hij] using hx i
      · intro i hi
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]
          exact hS i (by simp [hij, hi])
    have hx' : ∀ i, |Function.update x j (2 * a j - x j) i - a i| < r := by
      intro i
      by_cases hij : i = j
      · subst hij
        have := hx i
        rw [Function.update_self]
        have e : 2 * a i - x i - a i = -(x i - a i) := by ring
        rw [e, abs_neg]; exact this
      · rw [Function.update_of_ne hij]; exact hx i
    have h1 := hle x hx
    have h2 := hle _ hx'
    obtain ⟨b, c, hbc⟩ := hf x j
    have e1 := hbc (x j)
    have e2 := hbc (2 * a j - x j)
    have e3 := hbc (a j)
    rw [Function.update_eq_self] at e1
    rw [hy] at e3
    rw [e1] at h1
    rw [e2] at h2
    linarith

lemma mo410198_global (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ (x : Fin n → ℝ) (i : Fin n), ∃ b c : ℝ, ∀ t : ℝ, f (Function.update x i t) = b * t + c)
    (a : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (hle : ∀ x : Fin n → ℝ, (∀ i, |x i - a i| < r) → f x ≤ f a) :
    ∀ S : Finset (Fin n), ∀ x : Fin n → ℝ, (∀ i ∉ S, |x i - a i| < r) → f x = f a := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x hx
    exact mo410198_local n f hf a r hr hle Finset.univ x (fun i => hx i (by simp))
      (fun i hi => absurd (Finset.mem_univ i) hi)
  | insert j S hj ih =>
    intro x hx
    have hp : ∀ s : ℝ, |s - a j| < r → f (Function.update x j s) = f a := by
      intro s hs
      apply ih
      intro i hi
      by_cases hij : i = j
      · subst hij; simpa using hs
      · rw [Function.update_of_ne hij]
        exact hx i (by simp [hij, hi])
    obtain ⟨b, c, hbc⟩ := hf x j
    have e1 := hp (a j) (by simpa using hr)
    have e2 := hp (a j + r / 2) (by
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    rw [hbc] at e1 e2
    have hb : b = 0 := by
      have : b * (r / 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exfalso; linarith
    have e4 := hbc (x j)
    rw [Function.update_eq_self] at e4
    rw [e4]
    subst hb
    linarith

lemma mo410198_max (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ (x : Fin n → ℝ) (i : Fin n), ∃ b c : ℝ, ∀ t : ℝ, f (Function.update x i t) = b * t + c)
    (a : Fin n → ℝ) (h : IsLocalMax f a) : ∀ x, f x = f a := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  intro x
  apply mo410198_global n f hf a (ε / 2) (by linarith) _ Finset.univ x
  · intro i hi; exact absurd (Finset.mem_univ i) hi
  · intro y hy
    apply hball
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    have := hy i
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_410198.main := by
  intro n f hf a h x
  rcases h with h | h
  · exact mo410198_max n f hf a h x
  · have hf' : ∀ (x : Fin n → ℝ) (i : Fin n),
        ∃ b c : ℝ, ∀ t : ℝ, (fun y => -f y) (Function.update x i t) = b * t + c := by
      intro x i
      obtain ⟨b, c, hbc⟩ := hf x i
      exact ⟨-b, -c, fun t => by simp only [hbc]; ring⟩
    have := mo410198_max n (fun y => -f y) hf' a h.neg x
    simpa using this
