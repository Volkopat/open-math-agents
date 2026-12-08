import OMAStatements.S_oeis_a245713

open OMA.S_oeis_a245713

private def ppVal (x : PowerPair) : ℕ :=
  x.1.1 ^ x.1.2

private def powPair (p : ℕ) : PowerPair :=
  ⟨(2, p + 3), by simp⟩

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ n := by positivity
      nlinarith

private lemma ppVal_base_le (x : PowerPair) : x.1.1 ≤ ppVal x := by
  change x.1.1 ≤ x.1.1 ^ x.1.2
  calc
    x.1.1 = x.1.1 ^ 1 := by simp
    _ ≤ x.1.1 ^ x.1.2 := Nat.pow_le_pow_right (by omega) (by omega)

private lemma ppVal_exp_le (x : PowerPair) : x.1.2 ≤ ppVal x := by
  change x.1.2 ≤ x.1.1 ^ x.1.2
  calc
    x.1.2 ≤ 2 ^ x.1.2 := nat_le_two_pow _
    _ ≤ x.1.1 ^ x.1.2 := Nat.pow_le_pow_left x.2.1 _

private lemma eight_le_ppVal (x : PowerPair) : 8 ≤ ppVal x := by
  change 8 ≤ x.1.1 ^ x.1.2
  calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ x.1.2 := Nat.pow_le_pow_right (by norm_num) x.2.2
    _ ≤ x.1.1 ^ x.1.2 := Nat.pow_le_pow_left x.2.1 _

private def ppCode (x : PowerPair) : ℕ :=
  ppVal x * (ppVal x + 1) ^ 3 + x.1.1 * (ppVal x + 1) + x.1.2

private lemma ppCode_lt_of_val_lt {x y : PowerPair}
    (h : ppVal x < ppVal y) : ppCode x < ppCode y := by
  have hb0 := ppVal_base_le x
  have hp0 := ppVal_exp_le x
  have hb : x.1.1 < ppVal x + 1 := by omega
  have hp : x.1.2 < ppVal x + 1 := by omega
  have htail :
      x.1.1 * (ppVal x + 1) + x.1.2 < (ppVal x + 1) ^ 2 := by
    calc
      x.1.1 * (ppVal x + 1) + x.1.2
          < x.1.1 * (ppVal x + 1) + (ppVal x + 1) := by omega
      _ = (x.1.1 + 1) * (ppVal x + 1) := by ring
      _ ≤ (ppVal x + 1) * (ppVal x + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = (ppVal x + 1) ^ 2 := by ring
  have hsq : (ppVal x + 1) ^ 2 ≤ (ppVal x + 1) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have hxy : ppVal x + 1 ≤ ppVal y := by omega
  have hB : ppVal x + 1 ≤ ppVal y + 1 := by omega
  calc
    ppCode x < ppVal x * (ppVal x + 1) ^ 3 + (ppVal x + 1) ^ 2 := by
      unfold ppCode
      omega
    _ ≤ ppVal x * (ppVal x + 1) ^ 3 + (ppVal x + 1) ^ 3 :=
      Nat.add_le_add_left hsq _
    _ = (ppVal x + 1) * (ppVal x + 1) ^ 3 := by ring
    _ ≤ ppVal y * (ppVal y + 1) ^ 3 :=
      Nat.mul_le_mul hxy (Nat.pow_le_pow_left hB 3)
    _ ≤ ppCode y := by
      unfold ppCode
      omega

private lemma ppCode_injective : Function.Injective ppCode := by
  intro x y hxy
  have hv : ppVal x = ppVal y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hc := ppCode_lt_of_val_lt h
      omega
    · have hc := ppCode_lt_of_val_lt h
      omega
  have hc := hxy
  have hc' :
      x.1.1 * (ppVal y + 1) + x.1.2 =
        y.1.1 * (ppVal y + 1) + y.1.2 := by
    unfold ppCode at hc
    rw [hv] at hc
    omega
  have hxp : x.1.2 < ppVal y + 1 := by
    have h := ppVal_exp_le x
    omega
  have hyp : y.1.2 < ppVal y + 1 := by
    have h := ppVal_exp_le y
    omega
  have hb : x.1.1 = y.1.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hmul :
          x.1.1 * (ppVal y + 1) + (ppVal y + 1) ≤
            y.1.1 * (ppVal y + 1) := by
        calc
          x.1.1 * (ppVal y + 1) + (ppVal y + 1) =
              (x.1.1 + 1) * (ppVal y + 1) := by ring
          _ ≤ y.1.1 * (ppVal y + 1) :=
            Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · have hmul :
          y.1.1 * (ppVal y + 1) + (ppVal y + 1) ≤
            x.1.1 * (ppVal y + 1) := by
        calc
          y.1.1 * (ppVal y + 1) + (ppVal y + 1) =
              (y.1.1 + 1) * (ppVal y + 1) := by ring
          _ ≤ x.1.1 * (ppVal y + 1) :=
            Nat.mul_le_mul_right _ (by omega)
      nlinarith
  have he : x.1.2 = y.1.2 := by
    rw [hb] at hc'
    omega
  apply Subtype.ext
  apply Prod.ext
  · exact hb
  · exact he

private def codeSet : Set ℕ :=
  {k | ∃ x : PowerPair, ppCode x = k}

private lemma codeSet_infinite : codeSet.Infinite := by
  let f : ℕ → ℕ := fun n => ppCode (powPair n)
  have hpow : StrictMono (fun k : ℕ => 2 ^ (k + 3)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  have hf : Function.Injective f := by
    intro m n hmn
    have hpair : powPair m = powPair n := ppCode_injective hmn
    have hval := congrArg ppVal hpair
    change 2 ^ (m + 3) = 2 ^ (n + 3) at hval
    exact hpow.injective hval
  refine Set.infinite_of_injective_forall_mem (f := f) hf ?_
  intro n
  exact ⟨powPair n, rfl⟩

private noncomputable def pairAt (n : ℕ) : PowerPair := by
  classical
  exact Classical.choose
    (Nat.nth_mem (p := fun k => k ∈ codeSet) n
      (fun hf => (codeSet_infinite hf).elim))

private lemma pairAt_code (n : ℕ) :
    ppCode (pairAt n) = Nat.nth (fun k => k ∈ codeSet) n := by
  classical
  exact Classical.choose_spec
    (Nat.nth_mem (p := fun k => k ∈ codeSet) n
      (fun hf => (codeSet_infinite hf).elim))

private lemma pairAt_injective : Function.Injective pairAt := by
  intro m n hmn
  have hc : Nat.nth (fun k => k ∈ codeSet) m =
      Nat.nth (fun k => k ∈ codeSet) n := by
    calc
      Nat.nth (fun k => k ∈ codeSet) m = ppCode (pairAt m) :=
        (pairAt_code m).symm
      _ = ppCode (pairAt n) := congrArg ppCode hmn
      _ = Nat.nth (fun k => k ∈ codeSet) n := pairAt_code n
  exact
    (Nat.nth_strictMono (p := fun k => k ∈ codeSet)
      codeSet_infinite).injective hc

private lemma pairAt_surjective : Function.Surjective pairAt := by
  classical
  intro x
  have hx : ppCode x ∈ codeSet := ⟨x, rfl⟩
  obtain ⟨n, hn⟩ :
      ∃ n, Nat.nth (fun k => k ∈ codeSet) n = ppCode x :=
    ⟨Nat.count (fun k => k ∈ codeSet) (ppCode x), Nat.nth_count hx⟩
  refine ⟨n, ppCode_injective ?_⟩
  rw [pairAt_code, hn]

private noncomputable def natEquivPair : ℕ ≃ PowerPair :=
  Equiv.ofBijective pairAt ⟨pairAt_injective, pairAt_surjective⟩

private def laterEquivNat : LaterIndex ≃ ℕ where
  toFun n := n.1 - 2
  invFun n := ⟨n + 2, by omega⟩
  left_inv n := by
    apply Subtype.ext
    change n.1 - 2 + 2 = n.1
    omega
  right_inv n := by
    change n + 2 - 2 = n
    omega

private noncomputable def laterEquivPair : LaterIndex ≃ PowerPair :=
  laterEquivNat.trans natEquivPair

private noncomputable def seq (n : PositiveIndex) : ℕ :=
  if n.1 = 1 then 1 else ppVal (pairAt (n.1 - 2))

private lemma seq_later (n : LaterIndex) :
    seq ⟨n.1, by omega⟩ = ppVal (laterEquivPair n) := by
  have hn : n.1 ≠ 1 := by omega
  simp [seq, hn, laterEquivPair, natEquivPair, laterEquivNat]
  rfl

private lemma one_le_seq (n : PositiveIndex) : 1 ≤ seq n := by
  unfold seq
  split_ifs
  · exact le_rfl
  · have h := eight_le_ppVal (pairAt (n.1 - 2))
    omega

private lemma ppVal_pairAt_mono {m n : ℕ} (h : m ≤ n) :
    ppVal (pairAt m) ≤ ppVal (pairAt n) := by
  have hc : ppCode (pairAt m) ≤ ppCode (pairAt n) := by
    rw [pairAt_code, pairAt_code]
    exact
      (Nat.nth_strictMono (p := fun k => k ∈ codeSet)
        codeSet_infinite).monotone h
  apply le_of_not_gt
  intro hval
  have hclt := ppCode_lt_of_val_lt hval
  omega

private lemma seq_mono : Monotone seq := by
  intro i j hij
  have hij' : i.1 ≤ j.1 := hij
  by_cases hi : i.1 = 1
  · have hseqi : seq i = 1 := by simp [seq, hi]
    rw [hseqi]
    exact one_le_seq j
  · have hj : j.1 ≠ 1 := by omega
    have hseqi : seq i = ppVal (pairAt (i.1 - 2)) := by
      simp [seq, hi]
    have hseqj : seq j = ppVal (pairAt (j.1 - 2)) := by
      simp [seq, hj]
    rw [hseqi, hseqj]
    apply ppVal_pairAt_mono
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a245713.main := by
  refine ⟨seq, ?_, laterEquivPair, ?_, seq_mono⟩
  · simp [seq]
  · intro n
    exact seq_later n
