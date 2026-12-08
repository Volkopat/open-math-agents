import OMAStatements.S_mo_277883

open OMA.S_mo_277883

theorem mo277883_norm_mk (a c : ℤ) : (⟨a, c⟩ : ℤ√(-5)).norm = a * a + 5 * c * c := by
  rw [Zsqrtd.norm_def]
  simp

theorem mo277883_norm_ne (a c : ℤ) : a * a + 5 * c * c ≠ 2 ∧ a * a + 5 * c * c ≠ 3 := by
  have h1 : 0 ≤ c * c := mul_self_nonneg c
  have h2 : 0 ≤ a * a := mul_self_nonneg a
  constructor <;> intro h
  · have hc : c = 0 := by nlinarith
    subst hc
    have : a ≤ 2 := by nlinarith
    have : -2 ≤ a := by nlinarith
    interval_cases a <;> omega
  · have hc : c = 0 := by nlinarith
    subst hc
    have : a ≤ 2 := by nlinarith
    have : -2 ≤ a := by nlinarith
    interval_cases a <;> omega

theorem mo277883_norm_ne' (u : ℤ√(-5)) : u.norm ≠ 2 ∧ u.norm ≠ 3 := by
  obtain ⟨a, c⟩ := u
  rw [mo277883_norm_mk]
  exact mo277883_norm_ne a c

theorem mo277883_irr (p : ℤ√(-5)) (n : ℤ) (hn : p.norm = n) (h2 : 2 ≤ n)
    (hd : ∀ s t : ℤ, 0 ≤ s → 0 ≤ t → s * t = n → s ≠ 2 → s ≠ 3 → t ≠ 2 → t ≠ 3 → s = 1 ∨ t = 1) :
    Irreducible p := by
  rw [irreducible_iff]
  constructor
  · rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff]
    omega
  · intro u v huv
    have hm : u.norm * v.norm = n := by rw [← Zsqrtd.norm_mul, ← huv, hn]
    have hu0 := Zsqrtd.norm_nonneg (by norm_num : (-5 : ℤ) ≤ 0) u
    have hv0 := Zsqrtd.norm_nonneg (by norm_num : (-5 : ℤ) ≤ 0) v
    have := hd _ _ hu0 hv0 hm (mo277883_norm_ne' u).1 (mo277883_norm_ne' u).2
      (mo277883_norm_ne' v).1 (mo277883_norm_ne' v).2
    rcases this with h | h
    · left
      exact (Zsqrtd.norm_eq_one_iff' (by norm_num) u).1 h
    · right
      exact (Zsqrtd.norm_eq_one_iff' (by norm_num) v).1 h

def mo277883_w : ℤ√(-5) := ⟨1, 1⟩
def mo277883_k : ℤ√(-5) := ⟨-2, 1⟩

theorem mo277883_irr_w : Irreducible mo277883_w := by
  apply mo277883_irr _ 6 (by rw [mo277883_w, mo277883_norm_mk]; norm_num) (by norm_num)
  intro s t hs ht hst h2 h3 h2' h3'
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    subst this
    simp at hst
  have : s ≤ 6 := by nlinarith
  interval_cases s <;> omega

theorem mo277883_irr_two : Irreducible (2 : ℤ√(-5)) := by
  apply mo277883_irr _ 4 (by
    have : (2 : ℤ√(-5)) = ⟨2, 0⟩ := rfl
    rw [this, mo277883_norm_mk]; norm_num) (by norm_num)
  intro s t hs ht hst h2 h3 h2' h3'
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    subst this
    simp at hst
  have : s ≤ 4 := by nlinarith
  interval_cases s <;> omega

theorem mo277883_irr_k : Irreducible mo277883_k := by
  apply mo277883_irr _ 9 (by rw [mo277883_k, mo277883_norm_mk]; norm_num) (by norm_num)
  intro s t hs ht hst h2 h3 h2' h3'
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    subst this
    simp at hst
  have : s ≤ 9 := by nlinarith
  interval_cases s <;> omega

theorem mo277883_ww : mo277883_w * mo277883_w = 2 * mo277883_k := by
  ext <;> simp [mo277883_w, mo277883_k]

theorem mo277883_norm_pow (z : ℤ√(-5)) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp [Zsqrtd.norm_one]
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

theorem mo277883_norm_w : mo277883_w.norm = 6 := by
  rw [mo277883_w, mo277883_norm_mk]; norm_num

theorem mo277883_unit_mod (a c : ℤ) (b : ℕ) (β : ℤ√(-5))
    (hβ : mo277883_w ^ b = ⟨a, c⟩ * β) : ¬ (3 : ℤ) ∣ a - 2 * c := by
  intro h3
  let ψ : ℤ√(-5) →+* ZMod 9 := Zsqrtd.lift ⟨(-2 : ZMod 9), by decide⟩
  have hψ : ∀ x y : ℤ, ψ ⟨x, y⟩ = (x : ZMod 9) + (y : ZMod 9) * (-2) := by
    intro x y
    simp [ψ]
  have h1 := congrArg ψ hβ
  rw [map_mul, map_pow, mo277883_w, hψ, hψ] at h1
  obtain ⟨t, ht⟩ := h3
  have ha : (a : ZMod 9) + (c : ZMod 9) * (-2) = 3 * (t : ZMod 9) := by
    have : ((a - 2 * c : ℤ) : ZMod 9) = ((3 * t : ℤ) : ZMod 9) := by rw [ht]
    push_cast at this
    linear_combination this
  rw [ha] at h1
  have hw : ((1 : ℤ) : ZMod 9) + ((1 : ℤ) : ZMod 9) * (-2) = -1 := by norm_num
  rw [hw] at h1
  have h9 : (9 : ZMod 9) = 0 := by decide
  have e1 : (3 : ZMod 9) * (-1) ^ b = 0 := by
    rw [h1]
    linear_combination (t * ψ β) * h9
  have hsq : ((-1 : ZMod 9)) ^ b * (-1) ^ b = 1 := by
    rw [← mul_pow]; norm_num
  have e2 : (3 : ZMod 9) = 0 := by
    linear_combination (((-1 : ZMod 9)) ^ b) * e1 - 3 * hsq
  exact absurd e2 (by decide)


theorem mo277883_mixed (a c : ℤ) (n : ℕ) (hn : a * a + 5 * c * c = (n : ℤ))
    (hU : ¬ (3 : ℤ) ∣ a - 2 * c) (b : ℕ) (hn6 : n ∣ 6 ^ b) (h2 : ¬ 2 ∣ n) (hn1 : n ≠ 1) :
    mo277883_k ∣ (⟨a, c⟩ : ℤ√(-5)) := by
  have hc : Nat.Coprime n (2 ^ b) :=
    Nat.Coprime.pow_right b (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2))
  have h6 : (6 : ℕ) ^ b = 2 ^ b * 3 ^ b := by rw [← mul_pow]; norm_num
  have h3 : n ∣ 3 ^ b := Nat.Coprime.dvd_of_dvd_mul_left hc (by rwa [h6] at hn6)
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h3
  have hn3 : n ≠ 3 := by
    intro h
    have := (mo277883_norm_ne a c).2
    apply this
    rw [hn, h]; norm_num
  have h9 : (9 : ℤ) ∣ a * a + 5 * c * c := by
    rw [hn, ht]
    rcases t with _ | _ | t
    · simp at ht; exact absurd ht hn1
    · simp at ht; exact absurd ht hn3
    · refine ⟨3 ^ t, ?_⟩
      push_cast
      ring
  have hid : a * a + 5 * c * c = (a - 2 * c) * (a + 2 * c) + 9 * (c * c) := by ring
  have hX : (3 : ℤ) ^ 2 ∣ (a - 2 * c) * (a + 2 * c) := by
    generalize (a - 2 * c) * (a + 2 * c) = X at hid
    generalize c * c = C at hid
    omega
  have hy := Prime.pow_dvd_of_dvd_mul_left Int.prime_three 2 hU hX
  have hy' : (9 : ℤ) ∣ a + 2 * c := by simpa using hy
  refine ⟨⟨(5 * c - 2 * a) / 9, -(a + 2 * c) / 9⟩, ?_⟩
  ext <;> simp [mo277883_k] <;> omega

theorem mo277883_oo (a c : ℤ) (n : ℕ) (hn : a * a + 5 * c * c = (n : ℤ))
    (hU : ¬ (3 : ℤ) ∣ a - 2 * c) (b : ℕ) (hn6 : n ∣ 6 ^ b) (ha : ¬ (2 : ℤ) ∣ a) (hc : ¬ (2 : ℤ) ∣ c)
    (h4 : n % 4 = 2) :
    mo277883_w ∣ (⟨a, c⟩ : ℤ√(-5)) := by
  have h3n : 3 ∣ n := by
    by_contra h3
    have hc3 : Nat.Coprime n (3 ^ b) :=
      Nat.Coprime.pow_right b (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3))
    have h6 : (6 : ℕ) ^ b = 2 ^ b * 3 ^ b := by rw [← mul_pow]; norm_num
    have h2 : n ∣ 2 ^ b := Nat.Coprime.dvd_of_dvd_mul_right hc3 (by rwa [h6] at hn6)
    obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2
    have hn2 : n ≠ 2 := by
      intro h
      have := (mo277883_norm_ne a c).1
      apply this
      rw [hn, h]; norm_num
    rw [hs] at h4 hn2
    rcases s with _ | _ | s
    · simp at h4
    · simp at hn2
    · rw [pow_succ, pow_succ] at h4
      omega
  have h3 : (3 : ℤ) ∣ a * a + 5 * c * c := by
    rw [hn]; exact_mod_cast h3n
  have hid : a * a + 5 * c * c = (a - 2 * c) * (a + 2 * c) + 9 * (c * c) := by ring
  have hX : (3 : ℤ) ∣ (a - 2 * c) * (a + 2 * c) := by
    generalize (a - 2 * c) * (a + 2 * c) = X at hid
    generalize c * c = C at hid
    omega
  have hy : (3 : ℤ) ∣ a + 2 * c := (Int.prime_three.dvd_or_dvd hX).resolve_left hU
  refine ⟨⟨(a + 5 * c) / 6, (c - a) / 6⟩, ?_⟩
  ext <;> simp [mo277883_w] <;> omega

theorem mo277883_step1 (α : ℤ√(-5)) (b : ℕ) (hd : α ∣ mo277883_w ^ b) (hu : ¬ IsUnit α) :
    2 ∣ α ∨ mo277883_w ∣ α ∨ mo277883_k ∣ α := by
  obtain ⟨β, hβ⟩ := hd
  obtain ⟨a, c⟩ := α
  have hU := mo277883_unit_mod a c b β hβ
  have hN : (a * a + 5 * c * c) ∣ 6 ^ b := by
    refine ⟨β.norm, ?_⟩
    have := congrArg Zsqrtd.norm hβ
    rw [Zsqrtd.norm_mul, mo277883_norm_pow, mo277883_norm_w, mo277883_norm_mk] at this
    exact this
  have hN1 : a * a + 5 * c * c ≠ 1 := by
    intro h
    apply hu
    rw [← Zsqrtd.norm_eq_one_iff' (by norm_num), mo277883_norm_mk]
    exact h
  have hNge : 0 ≤ a * a + 5 * c * c := by nlinarith [mul_self_nonneg a, mul_self_nonneg c]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hNge
  have hn6 : n ∣ 6 ^ b := by
    rw [hn] at hN
    exact_mod_cast hN
  have hn1 : n ≠ 1 := by
    intro h; apply hN1; rw [hn, h]; rfl
  rcases Int.even_or_odd' a with ⟨p, hp | hp⟩ <;> rcases Int.even_or_odd' c with ⟨q, hq | hq⟩
  · left
    refine ⟨⟨p, q⟩, ?_⟩
    subst hp hq
    ext <;> simp
  · right; right
    apply mo277883_mixed a c n hn hU b hn6 _ hn1
    have : a * a + 5 * c * c = 2 * (2 * p * p + 10 * q * q + 10 * q + 2) + 1 := by
      subst hp hq; ring
    omega
  · right; right
    apply mo277883_mixed a c n hn hU b hn6 _ hn1
    have : a * a + 5 * c * c = 2 * (2 * p * p + 2 * p + 10 * q * q) + 1 := by
      subst hp hq; ring
    omega
  · right; left
    apply mo277883_oo a c n hn hU b hn6 (by omega) (by omega)
    have : a * a + 5 * c * c = 4 * (p * p + p + 5 * q * q + 5 * q + 1) + 2 := by
      subst hp hq; ring
    omega

theorem mo277883_norm_two : (2 : ℤ√(-5)).norm = 4 := by
  have : (2 : ℤ√(-5)) = ⟨2, 0⟩ := rfl
  rw [this, mo277883_norm_mk]; norm_num

theorem mo277883_norm_k : mo277883_k.norm = 9 := by
  rw [mo277883_k, mo277883_norm_mk]; norm_num

theorem mo277883_atom (b : ℕ) (a : ℤ√(-5)) (ha : Irreducible a) (hd : a ∣ mo277883_w ^ b) :
    Associated mo277883_w a ∨ Associated 2 a ∨ Associated mo277883_k a := by
  rcases mo277883_step1 a b hd ha.not_isUnit with h | h | h
  · right; left; exact Irreducible.associated_of_dvd mo277883_irr_two ha h
  · left; exact mo277883_irr_w.associated_of_dvd ha h
  · right; right; exact mo277883_irr_k.associated_of_dvd ha h

theorem mo277883_atom_norm (b : ℕ) (a : ℤ√(-5)) (ha : Irreducible a) (hd : a ∣ mo277883_w ^ b) :
    a.norm = 6 ∨ a.norm = 4 ∨ a.norm = 9 := by
  have hn := fun {x : ℤ√(-5)} (h : Associated x a) => Zsqrtd.norm_eq_of_associated (by norm_num) h
  rcases mo277883_atom b a ha hd with h | h | h
  · left; rw [← hn h, mo277883_norm_w]
  · right; left; rw [← hn h, mo277883_norm_two]
  · right; right; rw [← hn h, mo277883_norm_k]

def mo277883_rep (b j : ℕ) : Multiset (ℤ√(-5)) :=
  Multiset.replicate (b - 2 * j) mo277883_w + Multiset.replicate j 2 + Multiset.replicate j mo277883_k

theorem mo277883_rep_norm (b j : ℕ) : (mo277883_rep b j).map Zsqrtd.norm =
    Multiset.replicate (b - 2 * j) 6 + Multiset.replicate j 4 + Multiset.replicate j 9 := by
  simp [mo277883_rep, Multiset.map_replicate, mo277883_norm_w, mo277883_norm_two, mo277883_norm_k]

theorem mo277883_rep_fact (b j : ℕ) (hj : 2 * j ≤ b) : IsFact (mo277883_w ^ b) (mo277883_rep b j) := by
  constructor
  · intro a ha
    simp only [mo277883_rep, Multiset.mem_add, Multiset.mem_replicate] at ha
    rcases ha with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact mo277883_irr_w
    · exact mo277883_irr_two
    · exact mo277883_irr_k
  · simp only [mo277883_rep, Multiset.prod_add, Multiset.prod_replicate]
    have : (2 : ℤ√(-5)) ^ j * mo277883_k ^ j = mo277883_w ^ (2 * j) := by
      rw [← mul_pow, ← mo277883_ww, pow_mul, sq]
    rw [mul_assoc, this, ← pow_add]
    congr 1
    omega

theorem mo277883_pw (x y x' y' : ℕ) (h : 2 ^ x * 3 ^ y = 2 ^ x' * 3 ^ y') : x = x' ∧ y = y' := by
  have h2 := congrArg (fun n => Nat.factorization n 2) h
  have h3 := congrArg (fun n => Nat.factorization n 3) h
  simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization] at h2 h3
  exact ⟨h2, h3⟩

theorem mo277883_shape (b : ℕ) (F : Multiset (ℤ√(-5))) (hF : IsFact (mo277883_w ^ b) F) :
    ∃ i : ℕ, 2 * i ≤ b ∧ F.map Zsqrtd.norm =
      Multiset.replicate (b - 2 * i) 6 + Multiset.replicate i 4 + Multiset.replicate i 9 := by
  obtain ⟨hat, hprod⟩ := hF
  have hs : ∀ y ∈ F.map Zsqrtd.norm, y = 6 ∨ y = 4 ∨ y = 9 := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact mo277883_atom_norm b a (hat a ha) (hprod ▸ Multiset.dvd_prod ha)
  set s := F.map Zsqrtd.norm with hsdef
  have hshape : s = Multiset.replicate (s.count 6) 6 + Multiset.replicate (s.count 4) 4
      + Multiset.replicate (s.count 9) 9 := by
    ext y
    simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases h6 : y = 6
    · subst h6; simp
    · by_cases h4 : y = 4
      · subst h4; simp
      · by_cases h9 : y = 9
        · subst h9; simp
        · have : s.count y = 0 := Multiset.count_eq_zero.2 (fun h => by
            rcases hs y h with h | h | h <;> contradiction)
          rw [this]
          simp [Ne.symm h6, Ne.symm h4, Ne.symm h9]
  have hp : s.prod = 6 ^ b := by
    have h1 : Zsqrtd.normMonoidHom F.prod = (F.map Zsqrtd.norm).prod := by
      rw [map_multiset_prod]; rfl
    rw [hsdef, ← h1, hprod]
    show (mo277883_w ^ b).norm = _
    rw [mo277883_norm_pow, mo277883_norm_w]
  set e := s.count 6
  set i := s.count 4
  set c := s.count 9
  have hp2 : (6 : ℤ) ^ e * 4 ^ i * 9 ^ c = 6 ^ b := by
    rw [← hp]
    conv_rhs => rw [hshape]
    simp [Multiset.prod_add, Multiset.prod_replicate, mul_assoc]
  have hp3 : (6 : ℕ) ^ e * 4 ^ i * 9 ^ c = 6 ^ b := by exact_mod_cast hp2
  have hp4 : 2 ^ (e + 2 * i) * 3 ^ (e + 2 * c) = 2 ^ b * 3 ^ b := by
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h6, h4, h9] at hp3
    calc 2 ^ (e + 2 * i) * 3 ^ (e + 2 * c)
        = (2 * 3) ^ e * (2 ^ 2) ^ i * (3 ^ 2) ^ c := by
          rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]; ring
      _ = (2 * 3) ^ b := hp3
      _ = 2 ^ b * 3 ^ b := mul_pow 2 3 b
  obtain ⟨h1, h2⟩ := mo277883_pw _ _ _ _ hp4
  refine ⟨i, by omega, ?_⟩
  rw [hshape]
  have : e = b - 2 * i := by omega
  have : c = i := by omega
  simp only [*]

theorem mo277883_assoc (x y : ℤ√(-5))
    (hx : Associated mo277883_w x ∨ Associated 2 x ∨ Associated mo277883_k x)
    (hy : y = mo277883_w ∨ y = 2 ∨ y = mo277883_k) (h : x.norm = y.norm) : Associated x y := by
  have hn := fun {z : ℤ√(-5)} (h : Associated z x) => Zsqrtd.norm_eq_of_associated (by norm_num) h
  rcases hx with hx | hx | hx <;> rcases hy with rfl | rfl | rfl
  · exact hx.symm
  · have := hn hx; rw [mo277883_norm_w] at this; rw [mo277883_norm_two] at h; omega
  · have := hn hx; rw [mo277883_norm_w] at this; rw [mo277883_norm_k] at h; omega
  · have := hn hx; rw [mo277883_norm_two] at this; rw [mo277883_norm_w] at h; omega
  · exact hx.symm
  · have := hn hx; rw [mo277883_norm_two] at this; rw [mo277883_norm_k] at h; omega
  · have := hn hx; rw [mo277883_norm_k] at this; rw [mo277883_norm_w] at h; omega
  · have := hn hx; rw [mo277883_norm_k] at this; rw [mo277883_norm_two] at h; omega
  · exact hx.symm

theorem OMA.solution : type_of% @OMA.S_mo_277883.main := by
  intro m hm
  refine ⟨mo277883_w ^ (2 * m - 1), ?_, ?_, fun j => mo277883_rep (2 * m - 1) j, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Zsqrtd.norm h
    rw [mo277883_norm_pow, mo277883_norm_w, Zsqrtd.norm_zero] at this
    simp at this
  · rw [Zsqrtd.isUnit_iff_norm_isUnit, mo277883_norm_pow, mo277883_norm_w, Int.isUnit_iff]
    have : (6 : ℤ) ^ (2 * m - 1) ≥ 6 := by
      calc (6 : ℤ) ^ (2 * m - 1) ≥ 6 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 6 := by norm_num
    omega
  · intro j
    exact mo277883_rep_fact _ _ (by have := j.2; omega)
  · intro F hF
    obtain ⟨i, hi, hFi⟩ := mo277883_shape _ F hF
    have him : i < m := by omega
    refine ⟨⟨i, him⟩, ?_⟩
    have hmap : F.map Zsqrtd.norm = (mo277883_rep (2 * m - 1) i).map Zsqrtd.norm := by
      rw [hFi, mo277883_rep_norm]
    have hrel : Multiset.Rel (fun x y => x.norm = y.norm) F (mo277883_rep (2 * m - 1) i) := by
      have := Multiset.rel_eq.2 hmap
      rwa [Multiset.rel_map] at this
    refine hrel.mono ?_
    intro x hx y hy hxy
    apply mo277883_assoc x y
    · exact mo277883_atom _ x (hF.1 x hx) (hF.2 ▸ Multiset.dvd_prod hx)
    · simp only [mo277883_rep, Multiset.mem_add, Multiset.mem_replicate] at hy
      rcases hy with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact hxy
  · intro i j hij
    have h1 : Multiset.Rel (fun x y => x.norm = y.norm) (mo277883_rep (2 * m - 1) i)
        (mo277883_rep (2 * m - 1) j) :=
      hij.mono (fun x _ y _ h => Zsqrtd.norm_eq_of_associated (by norm_num) h)
    have h2 : (mo277883_rep (2 * m - 1) i).map Zsqrtd.norm =
        (mo277883_rep (2 * m - 1) j).map Zsqrtd.norm := by
      apply Multiset.rel_eq.1
      rw [Multiset.rel_map]
      exact h1
    rw [mo277883_rep_norm, mo277883_rep_norm] at h2
    have h3 := congrArg (Multiset.count 4) h2
    simp [Multiset.count_replicate] at h3
    exact Fin.ext h3
  · intro F G hF hG
    obtain ⟨i, hi, hFi⟩ := mo277883_shape _ F hF
    obtain ⟨j, hj, hGj⟩ := mo277883_shape _ G hG
    have c1 := congrArg Multiset.card hFi
    have c2 := congrArg Multiset.card hGj
    simp at c1 c2
    omega
