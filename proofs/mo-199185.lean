import OMAStatements.S_mo_199185

open Polynomial

namespace OMA.P199185

/-- No rational root. -/
def NoRat (a b c : ℤ) : Prop := ∀ q : ℚ, q ^ 3 + a * q ^ 2 + b * q + c ≠ 0

lemma factor_id (a b c : ℤ) (x y z : ℂ) (h1 : x + y + z = -a) (h2 : x * y + y * z + z * x = b)
    (h3 : x * y * z = -c) (w : ℂ) :
    w ^ 3 + a * w ^ 2 + b * w + c = (w - x) * (w - y) * (w - z) := by
  linear_combination (w ^ 2) * h1 - w * h2 + h3

lemma rat_root_contra (a b c : ℤ) (hnr : NoRat a b c) (x y z : ℂ) (h1 : x + y + z = -a)
    (h2 : x * y + y * z + z * x = b) (h3 : x * y * z = -c) (q : ℚ)
    (hq : (q : ℂ) = x ∨ (q : ℂ) = y ∨ (q : ℂ) = z) : False := by
  apply hnr q
  have hf := factor_id a b c x y z h1 h2 h3 (q : ℂ)
  have h0 : (q : ℂ) ^ 3 + a * (q : ℂ) ^ 2 + b * (q : ℂ) + c = 0 := by
    rw [hf]
    rcases hq with h | h | h <;> simp [h]
  exact_mod_cast h0

lemma core (a b c : ℤ) (hnr : NoRat a b c) (x : ℝ) (y z : ℂ) (h1 : (x : ℂ) + y + z = -a)
    (h2 : (x : ℂ) * y + y * z + z * x = b) (h3 : (x : ℂ) * y * z = -c)
    (hy : ‖y‖ = |x|) (hz : ‖z‖ = |x|) : a = 0 ∧ b = 0 := by
  have hroots : ∀ w : ℂ, w ^ 3 + a * w ^ 2 + b * w + c = 0 → w = x ∨ w = y ∨ w = z := by
    intro w hw
    rw [factor_id a b c x y z h1 h2 h3] at hw
    rcases mul_eq_zero.mp hw with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; exact sub_eq_zero.mp h
      · right; left; exact sub_eq_zero.mp h
    · right; right; exact sub_eq_zero.mp h
  by_cases him : y.im = 0
  · -- y real, so z real
    have hzim : z.im = 0 := by
      have := congrArg Complex.im h1
      simpa [him] using this
    have hyr : y = (y.re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hzr : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [hzim]
    have hy' : |y.re| = |x| := by
      rw [← hy, hyr]; simp
    have hz' : |z.re| = |x| := by
      rw [← hz, hzr]; simp
    exfalso
    have hsum : x + y.re + z.re = -a := by
      have := congrArg Complex.re h1
      simpa using this
    rcases abs_eq_abs.mp hy' with hyx | hyx
    · rcases abs_eq_abs.mp hz' with hzx | hzx
      · -- all equal x
        refine rat_root_contra a b c hnr x y z h1 h2 h3 (-(a : ℚ) / 3) (Or.inl ?_)
        have : (x : ℝ) = -(a : ℝ) / 3 := by linarith
        push_cast
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_neg,
          ← Complex.ofReal_div, ← this]
      · refine rat_root_contra a b c hnr x y z h1 h2 h3 (-(a : ℚ)) (Or.inr (Or.inl ?_))
        have : y.re = -(a : ℝ) := by linarith
        rw [hyr, this]; push_cast; simp
    · refine rat_root_contra a b c hnr x y z h1 h2 h3 (-(a : ℚ)) (Or.inr (Or.inr ?_))
      have : z.re = -(a : ℝ) := by linarith
      rw [hzr, this]; push_cast; simp
  · -- y nonreal; conj y is a root, hence z
    have hcy : (starRingEnd ℂ) y = z := by
      have hroot : ((starRingEnd ℂ) y) ^ 3 + a * ((starRingEnd ℂ) y) ^ 2 + b * (starRingEnd ℂ) y
          + c = 0 := by
        have hy0 : y ^ 3 + a * y ^ 2 + b * y + c = 0 := by
          rw [factor_id a b c x y z h1 h2 h3]; simp
        have := congrArg (starRingEnd ℂ) hy0
        simpa using this
      rcases hroots _ hroot with h | h | h
      · exfalso
        apply him
        have := congrArg Complex.im h
        simpa using this
      · exfalso
        apply him
        have := congrArg Complex.im h
        simp at this
        linarith
      · exact h
    have hyz : y * z = (x : ℂ) ^ 2 := by
      rw [← hcy, Complex.mul_conj, Complex.normSq_eq_norm_sq, hy]
      simp [sq_abs]
    have hb : (b : ℂ) = -a * x := by
      have : (x : ℂ) * (y + z) + y * z = b := by linear_combination h2
      have hyz' : y + z = -a - x := by linear_combination h1
      rw [hyz', hyz] at this
      linear_combination -this
    by_cases ha : a = 0
    · refine ⟨ha, ?_⟩
      have : (b : ℂ) = 0 := by rw [hb, ha]; simp
      exact_mod_cast this
    · exfalso
      refine rat_root_contra a b c hnr x y z h1 h2 h3 (-(b : ℚ) / a) (Or.inl ?_)
      have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
      push_cast
      field_simp
      linear_combination -hb


/-- The cubic over `ℚ`. -/
noncomputable def cub (a b c : ℤ) : ℚ[X] :=
  X ^ 3 + C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)

lemma cub_monic (a b c : ℤ) : (cub a b c).Monic := by
  unfold cub
  monicity!

lemma cub_natDegree (a b c : ℤ) : (cub a b c).natDegree = 3 := by
  unfold cub
  compute_degree!

lemma cub_aeval (a b c : ℤ) (α : ℂ) :
    aeval α (cub a b c) = α ^ 3 + a * α ^ 2 + b * α + c := by
  simp [cub]

lemma finrank_cubic (a b c : ℤ) (hirr : Irreducible (cub a b c)) (α : ℂ)
    (hα : α ^ 3 + a * α ^ 2 + b * α + c = 0) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) = 3 := by
  have hroot : aeval α (cub a b c) = 0 := by rw [cub_aeval]; exact hα
  have hint : IsIntegral ℚ α := ⟨cub a b c, cub_monic a b c, by
    rw [← aeval_def]; exact hroot⟩
  have hmin : minpoly ℚ α = cub a b c :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot (cub_monic a b c)).symm
  rw [IntermediateField.adjoin.finrank hint, hmin, cub_natDegree]


lemma stepA (a b c : ℤ) (hnr : NoRat a b c) (hirr : Irreducible (cub a b c)) (α β : ℂ)
    (hα : α ^ 3 + a * α ^ 2 + b * α + c = 0) (hβ : β ^ 3 + a * β ^ 2 + b * β + c = 0)
    (hne : α ≠ β) (m : ℕ) (hm : 0 < m) (hζ : (α / β) ^ m = 1) :
    ∃ s : ℚ, α ^ m = s ∧ β ^ m = s := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    apply hnr 0
    have : (c : ℂ) = 0 := by simpa using hβ
    have hc : c = 0 := by exact_mod_cast this
    simp [hc]
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply hnr 0
    have : (c : ℂ) = 0 := by simpa using hα
    have hc : c = 0 := by exact_mod_cast this
    simp [hc]
  have hpow : α ^ m = β ^ m := by
    rw [div_pow] at hζ
    exact (div_eq_one_iff_eq (pow_ne_zero m hβ0)).mp hζ
  by_contra hcon
  push Not at hcon
  have hs : ¬ ∃ s : ℚ, α ^ m = s := by
    rintro ⟨s, hs⟩
    exact hcon s hs (hpow ▸ hs)
  have hintα : IsIntegral ℚ α := ⟨cub a b c, cub_monic a b c, by
    rw [← aeval_def, cub_aeval]; exact hα⟩
  have hintβ : IsIntegral ℚ β := ⟨cub a b c, cub_monic a b c, by
    rw [← aeval_def, cub_aeval]; exact hβ⟩
  have hKα := finrank_cubic a b c hirr α hα
  have hKβ := finrank_cubic a b c hirr β hβ
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α}) :=
    IntermediateField.adjoin.finiteDimensional hintα
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {β}) :=
    IntermediateField.adjoin.finiteDimensional hintβ
  set K := IntermediateField.adjoin ℚ {α} with hK
  set L := IntermediateField.adjoin ℚ {β} with hL
  set S := IntermediateField.adjoin ℚ {α ^ m} with hS
  have hSK : S ≤ K := by
    rw [hS, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)) m
  have hSL : S ≤ L := by
    rw [hS, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, hpow]
    exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton β)) m
  have hdvd : Module.finrank ℚ S ∣ 3 := by
    rw [← hKα]; exact IntermediateField.finrank_dvd_of_le_right hSK
  have hS3 : Module.finrank ℚ S = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exfalso
      have hbot : S = ⊥ := IntermediateField.finrank_eq_one_iff.mp h
      apply hs
      have hmem : α ^ m ∈ S := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      rw [hbot] at hmem
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
      exact ⟨q, by rw [← hq]; rfl⟩
    · exact h
  have hSKe : S = K := IntermediateField.eq_of_le_of_finrank_eq hSK (by rw [hS3, hKα])
  have hSLe : S = L := IntermediateField.eq_of_le_of_finrank_eq hSL (by rw [hS3, hKβ])
  have hβK : β ∈ K := by
    rw [← hSKe, hSLe]
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton β)
  have hαK : α ∈ K := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)
  have hζK : α / β ∈ K := div_mem hαK hβK
  -- order of the root of unity
  set ζ := α / β with hζdef
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hζ⟩
  have hdpos : 0 < orderOf ζ := hfin.orderOf_pos
  have hprim : IsPrimitiveRoot ζ (orderOf ζ) := IsPrimitiveRoot.orderOf ζ
  have hζint : IsIntegral ℚ ζ := (hprim.isIntegral hdpos).tower_top
  have : NeZero (orderOf ζ) := ⟨hdpos.ne'⟩
  have hminζ : minpoly ℚ ζ = cyclotomic (orderOf ζ) ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hdpos)).symm
  have hfrζ : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) = (orderOf ζ).totient := by
    rw [IntermediateField.adjoin.finrank hζint, hminζ, natDegree_cyclotomic]
  have hle : IntermediateField.adjoin ℚ {ζ} ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]; exact hζK
  have hd3 : (orderOf ζ).totient ∣ 3 := by
    rw [← hfrζ, ← hKα]; exact IntermediateField.finrank_dvd_of_le_right hle
  have hord : orderOf ζ ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hev := Nat.totient_even hgt
    rcases (Nat.dvd_prime Nat.prime_three).mp hd3 with h | h
    · rw [Nat.totient_eq_one_iff] at h
      omega
    · rw [h] at hev
      exact absurd hev (by decide)
  have hζne : ζ ≠ 1 := by
    intro h
    apply hne
    rw [hζdef, div_eq_one_iff_eq hβ0] at h
    exact h
  have hord2 : orderOf ζ = 2 := by
    have h12 : orderOf ζ = 1 ∨ orderOf ζ = 2 := by omega
    rcases h12 with hh | hh
    · exact absurd (orderOf_eq_one_iff.mp hh) hζne
    · exact hh
  have hζsq : ζ ^ 2 = 1 := by rw [← hord2]; exact pow_orderOf_eq_one ζ
  have hζm1 : ζ = -1 := by
    have : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζsq
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hζne
    · exact eq_neg_of_add_eq_zero_left h
  have hαβ : α = -β := by
    have := (div_eq_iff hβ0).mp hζm1
    rw [this]; ring
  -- then c = a b, a rational root -a
  subst hαβ
  have hb2 : β ^ 2 = -b := by
    have h1 : (-β) ^ 3 + a * (-β) ^ 2 + b * (-β) + c = 0 := hα
    have h2 : β * (β ^ 2 + b) = 0 := by linear_combination (-1 / 2 : ℂ) * (hα - hβ)
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hβ0
    · linear_combination h
  have hca : (c : ℂ) = a * b := by
    have : (c : ℂ) = -a * β ^ 2 := by linear_combination (1 / 2 : ℂ) * (hα + hβ)
    rw [this, hb2]; ring
  have hcaZ : c = a * b := by exact_mod_cast hca
  apply hnr (-(a : ℚ))
  have : (c : ℚ) = a * b := by exact_mod_cast hcaZ
  rw [this]; ring


lemma stepB (a b c : ℤ) (hirr : Irreducible (cub a b c)) (α : ℂ)
    (hα : α ^ 3 + a * α ^ 2 + b * α + c = 0) (m : ℕ) (s : ℚ) (hs : α ^ m = s) (w : ℂ)
    (hw : w ^ 3 + a * w ^ 2 + b * w + c = 0) : w ^ m = s := by
  have hroot : aeval α (cub a b c) = 0 := by rw [cub_aeval]; exact hα
  have hmin : minpoly ℚ α = cub a b c :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot (cub_monic a b c)).symm
  have hdvd : cub a b c ∣ (X ^ m - C s : ℚ[X]) := by
    rw [← hmin]
    apply minpoly.dvd
    simp [hs]
  obtain ⟨g, hg⟩ := hdvd
  have hwr : aeval w (cub a b c) = 0 := by rw [cub_aeval]; exact hw
  have := congrArg (aeval w) hg
  simp only [map_sub, map_pow, aeval_X, aeval_C, map_mul, hwr, zero_mul] at this
  exact sub_eq_zero.mp (by simpa using this)

lemma real_root (a b c : ℤ) : ∃ t : ℝ, t ^ 3 + a * t ^ 2 + b * t + c = 0 := by
  set M : ℝ := |(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)| + 1 with hM
  have hM1 : 1 ≤ M := by
    have := abs_nonneg (a : ℝ); have := abs_nonneg (b : ℝ); have := abs_nonneg (c : ℝ)
    linarith
  have hcont : Continuous (fun t : ℝ => t ^ 3 + a * t ^ 2 + b * t + c) := by fun_prop
  have hpos : 0 ≤ M ^ 3 + a * M ^ 2 + b * M + c := by
    have h1 : -(|(a : ℝ)| * M ^ 2) ≤ a * M ^ 2 := by
      have := neg_abs_le (a : ℝ)
      nlinarith [sq_nonneg M]
    have h2 : -(|(b : ℝ)| * M) ≤ b * M := by
      have := neg_abs_le (b : ℝ)
      nlinarith
    have h3 : -|(c : ℝ)| ≤ c := neg_abs_le _
    have hM2 : M ^ 2 ≥ M := by nlinarith
    have hM3 : M ^ 2 ≥ 1 := by nlinarith
    have habs := abs_nonneg (a : ℝ)
    have habs2 := abs_nonneg (b : ℝ)
    have habs3 := abs_nonneg (c : ℝ)
    nlinarith [mul_nonneg habs (sq_nonneg M), mul_nonneg habs2 (sq_nonneg M)]
  have hneg' : (-M) ^ 3 + a * (-M) ^ 2 + b * (-M) + c ≤ 0 := by
    have h1 : a * M ^ 2 ≤ |(a : ℝ)| * M ^ 2 := by
      have := le_abs_self (a : ℝ)
      nlinarith [sq_nonneg M]
    have h2 : b * (-M) ≤ |(b : ℝ)| * M := by
      have := neg_abs_le (b : ℝ)
      nlinarith
    have h3 : (c : ℝ) ≤ |(c : ℝ)| := le_abs_self _
    have hM2 : M ^ 2 ≥ M := by nlinarith
    have hM3 : M ^ 2 ≥ 1 := by nlinarith
    have habs := abs_nonneg (a : ℝ)
    have habs2 := abs_nonneg (b : ℝ)
    have habs3 := abs_nonneg (c : ℝ)
    nlinarith [mul_nonneg habs (sq_nonneg M), mul_nonneg habs2 (sq_nonneg M)]
  have := intermediate_value_Icc (show -M ≤ M by linarith) hcont.continuousOn
  obtain ⟨t, -, ht⟩ := this ⟨hneg', hpos⟩
  exact ⟨t, ht⟩


lemma extract (f : ℤ[X]) (hm : f.Monic) (hd : f.natDegree = 3) :
    f = X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext n
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  by_cases h3 : n = 3
  · subst h3
    have : f.coeff 3 = 1 := by
      have := hm.coeff_natDegree
      rwa [hd] at this
    simp [this]
  · rcases Nat.lt_or_ge 3 n with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h3]
      omega
    · interval_cases n <;> simp_all

lemma map_cub (a b c : ℤ) :
    ((X ^ 3 + C a * X ^ 2 + C b * X + C c : ℤ[X]).map (Int.castRingHom ℚ)) = cub a b c := by
  simp [cub]

lemma forward (a b c : ℤ) (hnr : NoRat a b c) (hirr : Irreducible (cub a b c)) (α β : ℂ)
    (hα : α ^ 3 + a * α ^ 2 + b * α + c = 0) (hβ : β ^ 3 + a * β ^ 2 + b * β + c = 0)
    (hne : α ≠ β) (hfin : IsOfFinOrder (α / β)) : a = 0 ∧ b = 0 := by
  obtain ⟨m, hm, hζ⟩ := (isOfFinOrder_iff_pow_eq_one.mp hfin)
  obtain ⟨s, hsα, hsβ⟩ := stepA a b c hnr hirr α β hα hβ hne m hm hζ
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, γ = -a - α - β := ⟨_, rfl⟩
  have hb : (b : ℂ) = α * β + β * γ + γ * α := by
    have h : (α - β) * (α ^ 2 + α * β + β ^ 2 + a * (α + β) + b) = 0 := by
      linear_combination hα - hβ
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · rw [hγ]; linear_combination h
  have hc : (c : ℂ) = -(α * β * γ) := by
    linear_combination hα - α * hb - α ^ 2 * hγ
  have h1 : α + β + γ = -a := by linear_combination hγ
  have h2 : α * β + β * γ + γ * α = b := hb.symm
  have h3 : α * β * γ = -c := by linear_combination hc
  have hfac := factor_id a b c α β γ h1 h2 h3
  have hγr : γ ^ 3 + a * γ ^ 2 + b * γ + c = 0 := by rw [hfac]; ring
  have hsγ := stepB a b c hirr α hα m s hsα γ hγr
  have hn : ∀ x : ℂ, x ^ m = s → ‖x‖ ^ m = ‖(s : ℂ)‖ := by
    intro x hx; rw [← norm_pow, hx]
  have hαβ : ‖α‖ = ‖β‖ := by
    have := (hn α hsα).trans (hn β hsβ).symm
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne').mp this
  have hαγ : ‖α‖ = ‖γ‖ := by
    have := (hn α hsα).trans (hn γ hsγ).symm
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne').mp this
  obtain ⟨t, ht⟩ := real_root a b c
  have htC : (t : ℂ) ^ 3 + a * (t : ℂ) ^ 2 + b * (t : ℂ) + c = 0 := by exact_mod_cast ht
  rw [hfac] at htC
  have hnt : ‖(t : ℂ)‖ = |t| := by simp
  rcases mul_eq_zero.mp htC with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have e : (t : ℂ) = α := sub_eq_zero.mp h
      refine core a b c hnr t β γ (by rw [e]; exact h1) (by rw [e]; linear_combination h2)
        (by rw [e]; exact h3) ?_ ?_
      · rw [← hnt, e, hαβ]
      · rw [← hnt, e, hαγ]
    · have e : (t : ℂ) = β := sub_eq_zero.mp h
      refine core a b c hnr t α γ (by rw [e]; linear_combination h1)
        (by rw [e]; linear_combination h2) (by rw [e]; linear_combination h3) ?_ ?_
      · rw [← hnt, e, hαβ]
      · rw [← hnt, e, ← hαβ, hαγ]
  · have e : (t : ℂ) = γ := sub_eq_zero.mp h
    refine core a b c hnr t α β (by rw [e]; linear_combination h1)
      (by rw [e]; linear_combination h2) (by rw [e]; linear_combination h3) ?_ ?_
    · rw [← hnt, e, ← hαγ]
    · rw [← hnt, e, ← hαγ, hαβ]

end OMA.P199185

open OMA.P199185
theorem OMA.solution : type_of% @OMA.S_mo_199185.main := by
  intro f hmon hdeg hirr
  have hfe := extract f hmon hdeg
  set a := f.coeff 2 with ha
  set b := f.coeff 1 with hb
  set c := f.coeff 0 with hc
  have hmap : f.map (Int.castRingHom ℚ) = OMA.P199185.cub a b c := by
    rw [hfe]; exact OMA.P199185.map_cub a b c
  rw [hmap] at hirr
  have hnr : OMA.P199185.NoRat a b c := by
    intro q hq
    have hroot : (OMA.P199185.cub a b c).IsRoot q := by
      simp [OMA.P199185.cub, hq]
    have := degree_eq_one_of_irreducible_of_root hirr hroot
    have h3 := OMA.P199185.cub_natDegree a b c
    have h1 : (OMA.P199185.cub a b c).natDegree = 1 := natDegree_eq_of_degree_eq_some this
    omega
  have hev : ∀ x : ℂ, aeval x f = x ^ 3 + a * x ^ 2 + b * x + c := by
    intro x
    rw [hfe]; simp
  constructor
  · rintro ⟨α, β, hne, hα, hβ, hfin⟩
    rw [hev] at hα hβ
    obtain ⟨ha0, hb0⟩ := OMA.P199185.forward a b c hnr hirr α β hα hβ hne hfin
    refine ⟨c, ?_⟩
    rw [hfe, ha0, hb0]; simp
  · rintro ⟨d, hd⟩
    have hd' : a = 0 ∧ b = 0 ∧ c = d := by
      rw [hd] at ha hb hc
      simp only [ha, hb, hc, coeff_add, coeff_X_pow, coeff_C]
      norm_num
    obtain ⟨ha0, hb0, hcd⟩ := hd'
    have hc0 : (c : ℚ) ≠ 0 := by
      have := hnr 0
      simpa using this
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by exact_mod_cast hc0)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (-(c : ℂ)) (show 0 < 3 by norm_num)
    have hα0 : α ≠ 0 := by
      rintro rfl
      apply hcC
      have : -(c : ℂ) = 0 := by rw [← hα]; norm_num
      linear_combination -this
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
      ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
    have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
    have hω1 : ω ≠ 1 := hω.ne_one (by norm_num)
    have hω0 : ω ≠ 0 := by
      rintro rfl
      norm_num at hω3
    refine ⟨α, ω * α, ?_, ?_, ?_, ?_⟩
    · intro h
      have : (1 - ω) * α = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h | h
      · exact hω1 (sub_eq_zero.mp h).symm
      · exact hα0 h
    · rw [hev, ha0, hb0]
      push_cast
      linear_combination hα
    · rw [hev, ha0, hb0]
      push_cast
      linear_combination (ω ^ 3) * hα - (c : ℂ) * hω3
    · have : α / (ω * α) = ω⁻¹ := by field_simp
      rw [this]
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, ?_⟩
      rw [inv_pow, hω3]; simp
