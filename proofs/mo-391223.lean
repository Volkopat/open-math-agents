import OMAStatements.S_mo_391223

open OMA.S_mo_391223

namespace MO391223

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def ss (p : ℕ) [Fact p.Prime] (x : ℤ) (k : ℕ) : ℚ_[p] :=
  (((x : ℚ_[p])) ^ ((p - 1) * p ^ k) - 1) / (((p : ℚ_[p]) - 1) * (p : ℚ_[p]) ^ k)

lemma norm_c : ‖((p : ℚ_[p]) - 1)‖ = 1 := by
  have h : ((p : ℚ_[p]) - 1) = ((p - 1 : ℕ) : ℚ_[p]) := by
    rw [Nat.cast_sub hp.out.one_le]; simp
  rw [h]; exact Padic.norm_natCast_p_sub_one

lemma norm_int_le_iff (z : ℤ) (j : ℕ) :
    ‖(z : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ j ↔ (p : ℤ) ^ j ∣ z := by
  rw [← Padic.norm_int_le_pow_iff_dvd]
  simp [zpow_neg]

lemma norm_p_pow' (k : ℕ) : ‖(p : ℚ_[p]) ^ k‖ = ((p : ℝ)⁻¹) ^ k := by
  rw [norm_pow, Padic.norm_p]

lemma norm_div_le (z : ℤ) (j k : ℕ) (h : (p : ℤ) ^ j ∣ z) (hk : k ≤ j) :
    ‖(z : ℚ_[p]) / (((p : ℚ_[p]) - 1) * (p : ℚ_[p]) ^ k)‖ ≤ ((p : ℝ)⁻¹) ^ (j - k) := by
  have hp0 : (0 : ℝ) < ((p : ℝ)⁻¹) := by
    have := hp.out.pos
    positivity
  rw [norm_div, norm_mul, norm_c, norm_p_pow', one_mul]
  have h1 := (norm_int_le_iff z j).2 h
  rw [pow_sub₀ _ hp0.ne' hk, div_eq_mul_inv]
  have : 0 < (((p : ℝ)⁻¹) ^ k)⁻¹ := by positivity
  exact mul_le_mul_of_nonneg_right h1 this.le

lemma lemA (u : ℤ) (n : ℕ) : (u - 1) ^ 2 ∣ u ^ n - 1 - n * (u - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : u ^ (n + 1) - 1 - ((n + 1 : ℕ) : ℤ) * (u - 1)
        = u * (u ^ n - 1 - n * (u - 1)) + n * (u - 1) ^ 2 := by
      push_cast; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_left _ _)

lemma fermat (x : ℤ) (hx : ¬ (p : ℤ) ∣ x) : (p : ℤ) ∣ x ^ (p - 1) - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hx' : (x : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card_sub_one_eq_one hx', sub_self]

lemma lemB (x : ℤ) (hx : ¬ (p : ℤ) ∣ x) (k : ℕ) :
    (p : ℤ) ^ (k + 1) ∣ x ^ ((p - 1) * p ^ k) - 1 := by
  have h := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := p) (a := x ^ (p - 1)) (b := 1)
    (by simpa using fermat x hx) k
  rw [one_pow, ← pow_mul] at h
  exact h

lemma cauchy_step (x : ℤ) (hx : ¬ (p : ℤ) ∣ x) (k : ℕ) :
    ‖ss p x k - ss p x (k + 1)‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := by
  set u : ℤ := x ^ ((p - 1) * p ^ k) with hu
  have h1 : (p : ℤ) ^ (k + 1) ∣ u - 1 := lemB x hx k
  have h2 : (p : ℤ) ^ (2 * k + 2) ∣ u ^ p - 1 - p * (u - 1) := by
    have h3 := pow_dvd_pow_of_dvd h1 2
    rw [← pow_mul] at h3
    have : (k + 1) * 2 = 2 * k + 2 := by ring
    rw [this] at h3
    exact h3.trans (lemA u p)
  have h4 : ss p x k - ss p x (k + 1) =
      -(((u ^ p - 1 - p * (u - 1) : ℤ) : ℚ_[p]) / (((p : ℚ_[p]) - 1) * (p : ℚ_[p]) ^ (k + 1))) := by
    have hc : ((p : ℚ_[p]) - 1) ≠ 0 := by
      intro h; have := norm_c (p := p); rw [h] at this; simp at this
    have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hxe : (x : ℚ_[p]) ^ ((p - 1) * p ^ (k + 1)) = ((u : ℤ) : ℚ_[p]) ^ p := by
      rw [hu]; push_cast; rw [← pow_mul, pow_succ, mul_assoc, mul_comm (p ^ k) p]
    have hum : (x : ℚ_[p]) ^ ((p - 1) * p ^ k) = (u : ℚ_[p]) := by rw [hu]; push_cast; rfl
    unfold ss
    rw [hxe, hum]
    push_cast
    field_simp
    ring
  rw [h4, norm_neg]
  have := norm_div_le (p := p) _ (2 * k + 2) (k + 1) h2 (by omega)
  have e : 2 * k + 2 - (k + 1) = k + 1 := by omega
  rwa [e] at this

lemma exists_lim (x : ℤ) (hx : ¬ (p : ℤ) ∣ x) :
    ∃ l, Filter.Tendsto (ss p x) Filter.atTop (nhds l) := by
  have hp1 : ((p : ℝ)⁻¹) < 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    exact inv_lt_one_of_one_lt₀ this
  have hp0 : (0 : ℝ) < ((p : ℝ)⁻¹) := by
    have := hp.out.pos
    positivity
  have hc : CauchySeq (ss p x) := by
    refine cauchySeq_of_le_geometric ((p : ℝ)⁻¹) 1 hp1 (fun k => ?_)
    rw [dist_eq_norm]
    calc _ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := cauchy_step x hx k
      _ ≤ 1 * ((p : ℝ)⁻¹) ^ k := by
        rw [pow_succ, one_mul]
        exact mul_le_of_le_one_right (by positivity) hp1.le
  exact cauchySeq_tendsto_of_complete hc

lemma plog_eq (x : ℤ) {l : ℚ_[p]} (h : Filter.Tendsto (ss p x) Filter.atTop (nhds l)) :
    plog p (x : ℚ_[p]) = l := h.limUnder_eq

lemma norm_ss_g (hodd : p ≠ 2) (g : ℤ) (hg : ¬ (p : ℤ) ∣ g)
    (h2 : ¬ (p : ℤ) ^ 2 ∣ g ^ (p - 1) - 1) (k : ℕ) : ‖ss p g k‖ = (p : ℝ)⁻¹ := by
  have hodd' : Odd p := hp.out.odd_of_ne_two hodd
  have hpP : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hx : ¬ (p : ℤ) ∣ g ^ (p - 1) := fun h => hg (hpP.dvd_of_dvd_pow h)
  have hxy : (p : ℤ) ∣ g ^ (p - 1) - 1 := fermat g hg
  have he : emultiplicity (p : ℤ) (g ^ (p - 1) - 1) = ((1 : ℕ) : ℕ∞) := by
    rw [emultiplicity_eq_coe]
    exact ⟨by simpa using hxy, by simpa using h2⟩
  have hk := emultiplicity_pow_prime_pow_sub_pow_prime_pow hpP hodd' hxy hx k
  rw [one_pow, he] at hk
  have hk' : emultiplicity (p : ℤ) ((g ^ (p - 1)) ^ p ^ k - 1) = ((k + 1 : ℕ) : ℕ∞) := by
    rw [hk]; push_cast; rw [add_comm]
  obtain ⟨hd, hnd⟩ := emultiplicity_eq_coe.1 hk'
  obtain ⟨M, hM⟩ := hd
  have hMp : ¬ (p : ℤ) ∣ M := by
    rintro ⟨c, hc⟩
    apply hnd
    exact ⟨c, by rw [hM, hc]; ring⟩
  have hM1 : ‖(M : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_intCast_eq_one_iff]
    exact (hpP.irreducible.coprime_iff_not_dvd.2 hMp).symm
  have hss : ss p g k = (((p : ℤ) ^ (k + 1) * M : ℤ) : ℚ_[p]) /
      (((p : ℚ_[p]) - 1) * (p : ℚ_[p]) ^ k) := by
    rw [← hM]
    unfold ss
    push_cast
    rw [← pow_mul]
  rw [hss, norm_div, norm_mul, norm_c, norm_p_pow']
  push_cast
  rw [norm_mul, norm_pow, Padic.norm_p, hM1, mul_one, one_mul]
  have hp0 : (0 : ℝ) < ((p : ℝ)⁻¹) := by
    have := hp.out.pos
    positivity
  rw [div_eq_iff (by positivity)]
  ring

lemma claim2 (hodd : p ≠ 2) (D : ℕ) (hD : 1 ≤ D) (g : ℤ) (hg : ¬ (p : ℤ) ∣ g) (n : ℕ) (A : ℤ)
    (hA : (p : ℤ) ^ D ∣ A - g ^ n) (k : ℕ) (hk : D ≤ k) :
    ‖ss p A k - n * ss p g k‖ ≤ ((p : ℝ)⁻¹) ^ D := by
  have hodd' : Odd p := hp.out.odd_of_ne_two hodd
  have hpP : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hxy : (p : ℤ) ∣ A - g ^ n := dvd_trans (dvd_pow_self _ (by omega)) hA
  have hAu : ¬ (p : ℤ) ∣ A := by
    intro h
    have : (p : ℤ) ∣ g ^ n := by
      have := dvd_sub h hxy
      simpa using this
    exact hg (hpP.dvd_of_dvd_pow this)
  have hL := emultiplicity_pow_prime_pow_sub_pow_prime_pow hpP hodd' hxy hAu k
  have h1 : (p : ℤ) ^ (D + k) ∣ A ^ p ^ k - (g ^ n) ^ p ^ k := by
    rw [pow_dvd_iff_le_emultiplicity, hL]
    have := pow_dvd_iff_le_emultiplicity.1 hA
    push_cast
    exact add_le_add this le_rfl
  have h1' : (p : ℤ) ^ (D + k) ∣ A ^ ((p - 1) * p ^ k) - (g ^ n) ^ ((p - 1) * p ^ k) := by
    rw [mul_comm (p - 1) (p ^ k), pow_mul, pow_mul]
    exact h1.trans (sub_dvd_pow_sub_pow _ _ _)
  have hu := lemB g hg k
  have h2 : (p : ℤ) ^ (2 * k + 2) ∣
      (g ^ ((p - 1) * p ^ k)) ^ n - 1 - n * (g ^ ((p - 1) * p ^ k) - 1) := by
    have h3 := pow_dvd_pow_of_dvd hu 2
    rw [← pow_mul] at h3
    have : (k + 1) * 2 = 2 * k + 2 := by ring
    rw [this] at h3
    exact h3.trans (lemA _ n)
  have h2' : (p : ℤ) ^ (D + k) ∣
      (g ^ ((p - 1) * p ^ k)) ^ n - 1 - n * (g ^ ((p - 1) * p ^ k) - 1) :=
    (pow_dvd_pow _ (by omega)).trans h2
  have h3 := dvd_add h1' h2'
  have hZ : ss p A k - n * ss p g k =
      (((A ^ ((p - 1) * p ^ k) - (g ^ n) ^ ((p - 1) * p ^ k)
        + ((g ^ ((p - 1) * p ^ k)) ^ n - 1 - n * (g ^ ((p - 1) * p ^ k) - 1)) : ℤ) : ℚ_[p]) /
        (((p : ℚ_[p]) - 1) * (p : ℚ_[p]) ^ k)) := by
    unfold ss
    rw [← pow_right_comm]
    push_cast
    ring
  rw [hZ]
  have := norm_div_le (p := p) _ (D + k) k h3 (by omega)
  have e : D + k - k = D := by omega
  rwa [e] at this

end MO391223

theorem OMA.solution : type_of% @OMA.S_mo_391223.main := by
  intro p hpf hodd D hD g n A hg h2 hA
  have hpP : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hpf.out
  have hxy : (p : ℤ) ∣ A - g ^ n := dvd_trans (dvd_pow_self _ (by omega)) hA
  have hAu : ¬ (p : ℤ) ∣ A := by
    intro h
    have : (p : ℤ) ∣ g ^ n := by
      have := dvd_sub h hxy
      simpa using this
    exact hg (hpP.dvd_of_dvd_pow this)
  obtain ⟨lg, hlg⟩ := MO391223.exists_lim g hg
  obtain ⟨la, hla⟩ := MO391223.exists_lim A hAu
  rw [MO391223.plog_eq A hla, MO391223.plog_eq g hlg]
  have hn : ‖lg‖ = (p : ℝ)⁻¹ := by
    have h := hlg.norm
    have e : (fun k => ‖MO391223.ss p g k‖) = fun _ => (p : ℝ)⁻¹ :=
      funext (MO391223.norm_ss_g hodd g hg h2)
    rw [e] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hp0 : (0 : ℝ) < ((p : ℝ)⁻¹) := by
    have := hpf.out.pos
    positivity
  have hlg0 : lg ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact hp0.ne hn
  have hd : ‖la - n * lg‖ ≤ ((p : ℝ)⁻¹) ^ D := by
    have ht : Filter.Tendsto (fun k => ‖MO391223.ss p A k - n * MO391223.ss p g k‖)
        Filter.atTop (nhds ‖la - n * lg‖) := (hla.sub (hlg.const_mul (n : ℚ_[p]))).norm
    exact le_of_tendsto ht (Filter.eventually_atTop.2
      ⟨D, fun k hk => MO391223.claim2 hodd D hD g hg n A hA k hk⟩)
  have e : la / lg - (n : ℚ_[p]) = (la - n * lg) / lg := by
    field_simp
  rw [e, norm_div, hn, div_le_iff₀ hp0]
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  simpa [pow_succ, mul_comm] using hd
