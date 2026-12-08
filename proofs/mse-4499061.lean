import OMAStatements.S_mse_4499061

open OMA.S_mse_4499061

theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h₂
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have ho : Odd p := hp.odd_of_ne_two h₂
  have he : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨r, hr⟩ := ho
    omega
  have hh : 0 < (p - 1) / 2 := by omega
  have hv : 2 ≤ 2 ^ ((p - 1) / 2) := by
    exact Nat.le_pow (by omega)
  have hmod : 2 ^ ((p - 1) / 2) % 2 = 0 := by
    rw [Nat.pow_mod]
    simp [Nat.zero_pow hh]
  have hb : Odd (2 ^ ((p - 1) / 2) - 1) := by
    rw [Nat.odd_iff]
    omega
  have hc : (2 ^ ((p - 1) / 2) + 1).Coprime
      (2 ^ ((p - 1) / 2) - 1) := by
    have heq : 2 ^ ((p - 1) / 2) + 1 = (2 ^ ((p - 1) / 2) - 1) + 2 := by omega
    rw [heq, Nat.coprime_self_add_left]
    exact hb.coprime_two_left
  have hpw : 2 ^ p = 2 * 2 ^ (p - 1) := by
    have heq : p = (p - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
    omega
  have hsq : 2 ^ (p - 1) = (2 ^ ((p - 1) / 2)) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, he]
  dsimp only
  refine ⟨?_, by omega, hc⟩
  rw [hpw, hsq]
  have heq : 2 ^ ((p - 1) / 2) - 1 + 1 = 2 ^ ((p - 1) / 2) := by omega
  have hprod : (2 ^ ((p - 1) / 2) + 1) * (2 ^ ((p - 1) / 2) - 1) + 1 =
      (2 ^ ((p - 1) / 2)) ^ 2 := by
    nlinarith [congrArg (fun x : ℕ => x * (2 ^ ((p - 1) / 2) + 1)) heq]
  omega
