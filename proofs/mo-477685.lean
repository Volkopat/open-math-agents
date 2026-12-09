import OMAStatements.S_mo_477685

open OMA.S_mo_477685

lemma mo477685_pos (p : ℕ) (hp : 2 ≤ p) (n : ℕ+) : 0 < p ^ (n : ℕ) - 1 := by
  have h1 : p ^ 1 ≤ p ^ (n : ℕ) := Nat.pow_le_pow_right (by omega) n.pos
  rw [pow_one] at h1
  omega

lemma mo477685_cop (p : ℕ) (hp : p.Prime) (n : ℕ+) : Nat.Coprime (p ^ (n : ℕ) - 1) p := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have h1 : p ∣ p ^ (n : ℕ) := dvd_pow_self p n.ne_zero
  have h2 : p ^ (n : ℕ) = (p ^ (n : ℕ) - 1) + 1 := by
    have := mo477685_pos p hp.two_le n
    omega
  rw [h2] at h1
  have h3 : p ∣ 1 := (Nat.dvd_add_right h).mp h1
  have := Nat.le_of_dvd one_pos h3
  have := hp.two_le
  omega

lemma mo477685_div_chain (a b d : ℕ) (hd : 0 < d) (hab : a ∣ b) (hda : d ∣ a) :
    (b / a) * (a / d) = b / d := by
  obtain ⟨k, rfl⟩ := hda
  obtain ⟨j, rfl⟩ := hab
  rcases Nat.eq_zero_or_pos k with h | hk0
  · subst h
    simp
  have hk : 0 < d * k := Nat.mul_pos hd hk0
  rw [Nat.mul_div_cancel_left _ hk, Nat.mul_div_cancel_left _ hd, mul_assoc,
    Nat.mul_div_cancel_left _ hd, mul_comm]

lemma mo477685_mem (p n : ℕ) [Fact p.Prime] (hn : 0 < n)
    (x : (AlgebraicClosure (ZMod p))ˣ) :
    x ∈ Fq p n ↔ x ^ (p ^ n - 1) = 1 := by
  have h2 : p ^ n = (p ^ n - 1) + 1 := by
    have h1 : p ^ 1 ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
    have h3 : 1 ≤ p ^ n := by
      have := le_trans (Fact.out : p.Prime).one_lt.le (by simpa using h1)
      exact this
    omega
  show x ^ (p ^ n) = x ↔ _
  conv_lhs => rw [h2, pow_succ]
  exact mul_eq_right

lemma mo477685_dvd (p : ℕ) (m n : ℕ) (h : m ∣ n) : p ^ m - 1 ∣ p ^ n - 1 :=
  Nat.pow_sub_one_dvd_pow_sub_one p h

theorem OMA.solution : type_of% @OMA.S_mo_477685.main := by
  intro p hpf
  have hp : p.Prime := Fact.out
  refine ⟨?_, ?_⟩
  · intro l m n hlm hmn x _
    simp only [normMap, ← pow_mul]
    congr 1
    exact mo477685_div_chain _ _ _ (mo477685_pos p hp.two_le l)
      (mo477685_dvd p m n hmn) (mo477685_dvd p l m hlm)
  · -- the restriction map along n |-> p^n - 1
    let idx : ℕ+ → {d : ℕ // 0 < d ∧ Nat.Coprime d p} := fun n =>
      ⟨p ^ (n : ℕ) - 1, mo477685_pos p hp.two_le n, mo477685_cop p hp n⟩
    let ρ : rootLimit p →* normLimit p :=
      { toFun := fun y => ⟨fun n => y.1 (idx n), by
          refine ⟨fun n => ?_, fun m n h => ?_⟩
          · rw [mo477685_mem p n n.pos]
            exact y.2.1 (idx n)
          · have := y.2.2 (idx m) (idx n) (mo477685_dvd p m n h)
            simpa [normMap, idx] using this⟩
        map_one' := rfl
        map_mul' := fun a b => rfl }
    have hinj : Function.Injective ρ := by
      intro a b hab
      apply Subtype.ext
      funext d
      have key : ∀ y : rootLimit p, y.1 d =
          y.1 (idx ⟨Nat.totient d, Nat.totient_pos.mpr d.2.1⟩) ^
            ((p ^ (Nat.totient d) - 1) / d) := by
        intro y
        have hdvd : (d : ℕ) ∣ p ^ (Nat.totient d) - 1 := by
          have := (Nat.ModEq.pow_totient (x := p) (n := d)
            (Nat.Coprime.symm d.2.2))
          exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp this.symm
        exact (y.2.2 d (idx ⟨Nat.totient d, Nat.totient_pos.mpr d.2.1⟩) hdvd).symm
      rw [key a, key b]
      have := congrArg (fun z : normLimit p => z.1 ⟨Nat.totient d, Nat.totient_pos.mpr d.2.1⟩) hab
      simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk] at this
      rw [this]
    have hsurj : Function.Surjective ρ := by
      intro x
      -- independence of the exponent index
      have indep : ∀ (d : ℕ) (n n' : ℕ+), d ∣ p ^ (n : ℕ) - 1 → d ∣ p ^ (n' : ℕ) - 1 → 0 < d →
          x.1 n ^ ((p ^ (n : ℕ) - 1) / d) = x.1 n' ^ ((p ^ (n' : ℕ) - 1) / d) := by
        intro d n n' hn hn' hd
        have hnN : (n : ℕ) ∣ ((n * n' : ℕ+) : ℕ) := by
          rw [PNat.mul_coe]; exact Dvd.intro _ rfl
        have hn'N : (n' : ℕ) ∣ ((n * n' : ℕ+) : ℕ) := by
          rw [PNat.mul_coe]; exact Dvd.intro_left _ rfl
        have e1 := x.2.2 n (n * n') hnN
        have e2 := x.2.2 n' (n * n') hn'N
        simp only [normMap] at e1 e2
        rw [← e1, ← e2, ← pow_mul, ← pow_mul]
        congr 1
        rw [mo477685_div_chain _ _ _ hd (mo477685_dvd p _ _ hnN) hn,
          mo477685_div_chain _ _ _ hd (mo477685_dvd p _ _ hn'N) hn']
      let nd : {d : ℕ // 0 < d ∧ Nat.Coprime d p} → ℕ+ :=
        fun d => ⟨Nat.totient d, Nat.totient_pos.mpr d.2.1⟩
      have hval : ∀ d : {d : ℕ // 0 < d ∧ Nat.Coprime d p},
          (d : ℕ) ∣ p ^ (nd d : ℕ) - 1 := by
        intro d
        have := (Nat.ModEq.pow_totient (x := p) (n := d) (Nat.Coprime.symm d.2.2))
        exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp this.symm
      let y : ∀ _ : {d : ℕ // 0 < d ∧ Nat.Coprime d p}, (AlgebraicClosure (ZMod p))ˣ :=
        fun d => x.1 (nd d) ^ ((p ^ (nd d : ℕ) - 1) / d)
      have hy : y ∈ rootLimit p := by
        refine ⟨fun d => ?_, fun d d' h => ?_⟩
        · show (x.1 (nd d) ^ ((p ^ (nd d : ℕ) - 1) / d)) ^ (d : ℕ) = 1
          rw [← pow_mul, Nat.div_mul_cancel (hval d)]
          exact (mo477685_mem p _ (nd d).pos _).mp (x.2.1 (nd d))
        · show (x.1 (nd d') ^ ((p ^ (nd d' : ℕ) - 1) / d')) ^ ((d' : ℕ) / d) =
            x.1 (nd d) ^ ((p ^ (nd d : ℕ) - 1) / d)
          rw [← pow_mul, mo477685_div_chain _ _ _ d.2.1 (hval d') h]
          exact indep d (nd d') (nd d) (dvd_trans h (hval d')) (hval d) d.2.1
      refine ⟨⟨y, hy⟩, ?_⟩
      apply Subtype.ext
      funext n
      show x.1 (nd (idx n)) ^ ((p ^ (nd (idx n) : ℕ) - 1) / (p ^ (n : ℕ) - 1)) = x.1 n
      have := indep (p ^ (n : ℕ) - 1) (nd (idx n)) n (hval (idx n)) dvd_rfl
        (mo477685_pos p hp.two_le n)
      rw [this, Nat.div_self (mo477685_pos p hp.two_le n), pow_one]
    exact ⟨(MulEquiv.ofBijective ρ ⟨hinj, hsurj⟩).symm⟩
