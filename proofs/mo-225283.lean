import OMAStatements.S_mo_225283

open MvPolynomial Module

namespace PBW

noncomputable def deg {ι : Type*} (s : ι →₀ ℕ) : ℕ := s.degree

theorem deg_add {ι : Type*} (s t : ι →₀ ℕ) : deg (s + t) = deg s + deg t := by
  unfold deg; exact map_add Finsupp.degree s t

theorem deg_single {ι : Type*} (k : ι) : deg (Finsupp.single k 1) = 1 := by
  unfold deg; exact Finsupp.degree_single k 1

theorem deg_eq_zero {ι : Type*} {s : ι →₀ ℕ} (h : deg s = 0) : s = 0 := by
  unfold deg at h; exact (Finsupp.degree_eq_zero_iff s).mp h

theorem deg_zero {ι : Type*} : deg (0 : ι →₀ ℕ) = 0 := by
  unfold deg; exact map_zero Finsupp.degree

noncomputable def D (K : Type*) [Field K] (ι : Type*) (d : ℕ) : Submodule K (MvPolynomial ι K) :=
  restrictTotalDegree ι K d

theorem mono_mem_D {K : Type*} [Field K] {ι : Type*} (s : ι →₀ ℕ) (c : K) {d : ℕ}
    (h : deg s ≤ d) : monomial s c ∈ D K ι d := by
  unfold D restrictTotalDegree
  exact (monomial_mem_restrictSupport (R := K)).mpr (Or.inl h)

theorem D_mono {K : Type*} [Field K] {ι : Type*} {d e : ℕ} (h : d ≤ e) :
    D K ι d ≤ D K ι e := by
  unfold D restrictTotalDegree
  apply restrictSupport_mono
  intro s hs
  exact le_trans hs h

theorem D_induction {K : Type*} [Field K] {ι : Type*} {d : ℕ} {P : MvPolynomial ι K → Prop}
    (h0 : P 0) (hadd : ∀ p q, P p → P q → P (p + q)) (hsmul : ∀ (c : K) p, P p → P (c • p))
    (hmono : ∀ s : ι →₀ ℕ, deg s ≤ d → P (monomial s 1)) : ∀ p ∈ D K ι d, P p := by
  intro p hp
  unfold D restrictTotalDegree at hp
  rw [restrictSupport_eq_span] at hp
  induction hp using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; exact hmono s hs
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

theorem D_map {K : Type*} [Field K] {ι : Type*} {d : ℕ}
    (T : MvPolynomial ι K →ₗ[K] MvPolynomial ι K) (E : Submodule K (MvPolynomial ι K))
    (h : ∀ s : ι →₀ ℕ, deg s ≤ d → T (monomial s 1) ∈ E) : ∀ p ∈ D K ι d, T p ∈ E := by
  apply D_induction (P := fun p => T p ∈ E)
  · simp
  · intro p q hp hq; rw [map_add]; exact E.add_mem hp hq
  · intro c p hp; rw [map_smul]; exact E.smul_mem c hp
  · exact h

theorem X_mul_mem_D {K : Type*} [Field K] {ι : Type*} (i : ι) {d : ℕ} {p : MvPolynomial ι K}
    (hp : p ∈ D K ι d) : X i * p ∈ D K ι (d + 1) := by
  unfold D at *
  rw [mem_restrictTotalDegree] at *
  calc (X i * p).totalDegree ≤ (X i : MvPolynomial ι K).totalDegree + p.totalDegree :=
        totalDegree_mul _ _
    _ ≤ 1 + d := by
        apply add_le_add _ hp
        exact (totalDegree_X i).le
    _ = d + 1 := by omega

/-- all indices of `s` are at least `i` -/
def Good {ι : Type*} [LinearOrder ι] (i : ι) (s : ι →₀ ℕ) : Prop := ∀ k ∈ s.support, i ≤ k

theorem Good.single_add {ι : Type*} [LinearOrder ι] {k : ι} {s : ι →₀ ℕ} (h : Good k s) :
    Good k (Finsupp.single k 1 + s) := by
  intro m hm
  have := Finsupp.support_add hm
  rcases Finset.mem_union.mp this with h1 | h1
  · have h2 := Finsupp.support_single_subset h1
    rw [Finset.mem_singleton] at h2; exact le_of_eq h2.symm
  · exact h m h1

theorem good_zero {ι : Type*} [LinearOrder ι] (i : ι) : Good i (0 : ι →₀ ℕ) := by
  intro k hk; simp at hk

theorem good_single_add_iff {ι : Type*} [LinearOrder ι] {i k : ι} {s : ι →₀ ℕ} :
    Good i (Finsupp.single k 1 + s) ↔ i ≤ k ∧ Good i s := by
  constructor
  · intro h
    refine ⟨h k ?_, fun m hm => h m ?_⟩
    · rw [Finsupp.mem_support_iff]; simp
    · rw [Finsupp.mem_support_iff] at *
      by_cases hmk : m = k
      · subst hmk; simp
      · simpa [Finsupp.single_apply, Ne.symm hmk] using hm
  · rintro ⟨h1, h2⟩ m hm
    have := Finsupp.support_add hm
    rcases Finset.mem_union.mp this with h3 | h3
    · have h4 := Finsupp.support_single_subset h3
      rw [Finset.mem_singleton] at h4
      rw [h4]; exact h1
    · exact h2 m h3

theorem exists_decomp {ι : Type*} [LinearOrder ι] {i : ι} {s : ι →₀ ℕ} (h : ¬ Good i s) :
    ∃ (k : ι) (s' : ι →₀ ℕ), Good k s' ∧ k < i ∧ s = Finsupp.single k 1 + s' := by
  unfold Good at h
  push Not at h
  obtain ⟨m, hm, hmi⟩ := h
  have hne : s.support.Nonempty := ⟨m, hm⟩
  set k := s.support.min' hne with hk
  have hkmem : k ∈ s.support := Finset.min'_mem _ _
  have hkm : k ≤ m := Finset.min'_le _ _ hm
  refine ⟨k, s - Finsupp.single k 1, ?_, lt_of_le_of_lt hkm hmi, ?_⟩
  · intro n hn
    have hn' : n ∈ s.support := by
      rw [Finsupp.mem_support_iff] at *
      intro h0; apply hn; simp [h0]
    exact Finset.min'_le _ _ hn'
  · have : Finsupp.single k 1 ≤ s := by
      rw [Finsupp.single_le_iff]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hkmem)
    rw [add_tsub_cancel_of_le this]

theorem decomp_unique {ι : Type*} [LinearOrder ι] {k k' : ι} {s' t : ι →₀ ℕ} (h : Good k s')
    (h' : Good k' t) (e : Finsupp.single k 1 + s' = Finsupp.single k' 1 + t) :
    k = k' ∧ s' = t := by
  have hk : k = k' := by
    have h1 : Good k (Finsupp.single k' 1 + t) := by rw [← e]; exact h.single_add
    have h2 : Good k' (Finsupp.single k 1 + s') := by rw [e]; exact h'.single_add
    exact le_antisymm (h1 k' (by rw [Finsupp.mem_support_iff]; simp))
      (h2 k (by rw [Finsupp.mem_support_iff]; simp))
  subst hk
  exact ⟨rfl, add_left_cancel e⟩

theorem mono_add {K : Type*} [Field K] {ι : Type*} (k : ι) (s : ι →₀ ℕ) :
    monomial (Finsupp.single k 1 + s) (1 : K) = X k * monomial s 1 := by
  rw [X, monomial_mul, one_mul]

section Rep

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [LinearOrder ι]

/-- the linear form attached to an element of `L` -/
noncomputable def lf (b : Basis ι K L) : L →ₗ[K] MvPolynomial ι K := b.constr K (fun i => X i)

omit [LinearOrder ι] in
theorem lf_basis (b : Basis ι K L) (i : ι) : lf b (b i) = X i := by
  simp [lf, Basis.constr_basis]

noncomputable def R0 (b : Basis ι K L) : L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  b.constr K (fun i => LinearMap.mulLeft K (X i))

omit [LinearOrder ι] in
theorem R0_basis (b : Basis ι K L) (i : ι) (p : MvPolynomial ι K) : R0 b (b i) p = X i * p := by
  simp [R0, Basis.constr_basis]

open Classical in
noncomputable def F (b : Basis ι K L) (R : L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K)
    (i : ι) (s : ι →₀ ℕ) : MvPolynomial ι K :=
  if h : ∃ p : ι × (ι →₀ ℕ), Good p.1 p.2 ∧ p.1 < i ∧ s = Finsupp.single p.1 1 + p.2 then
    X h.choose.1 * X i * monomial h.choose.2 1
      + R (b h.choose.1) (R (b i) (monomial h.choose.2 1) - X i * monomial h.choose.2 1)
      + R ⁅b i, b h.choose.1⁆ (monomial h.choose.2 1)
  else X i * monomial s 1

theorem F_good (b : Basis ι K L) (R : L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K)
    {i : ι} {s : ι →₀ ℕ} (hg : Good i s) : F b R i s = X i * monomial s 1 := by
  unfold F
  rw [dif_neg]
  rintro ⟨p, h1, h2, h3⟩
  have : Good i (Finsupp.single p.1 1 + p.2) := h3 ▸ hg
  have := (good_single_add_iff.mp this).1
  exact absurd h2 (not_lt.mpr this)

theorem F_low (b : Basis ι K L) (R : L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K)
    {i k : ι} {s' : ι →₀ ℕ} (hg : Good k s') (hk : k < i) :
    F b R i (Finsupp.single k 1 + s') =
      X k * X i * monomial s' 1 + R (b k) (R (b i) (monomial s' 1) - X i * monomial s' 1)
        + R ⁅b i, b k⁆ (monomial s' 1) := by
  classical
  have hex : ∃ p : ι × (ι →₀ ℕ), Good p.1 p.2 ∧ p.1 < i ∧
      Finsupp.single k 1 + s' = Finsupp.single p.1 1 + p.2 := ⟨(k, s'), hg, hk, rfl⟩
  unfold F
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  have := decomp_unique hg h1 h3
  rw [← this.1, ← this.2]

noncomputable def step (b : Basis ι K L) (R : L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K) :
    L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  b.constr K (fun i => (basisMonomials ι K).constr K (fun s => F b R i s))

theorem step_mono (b : Basis ι K L) (R : L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K)
    (i : ι) (s : ι →₀ ℕ) : step b R (b i) (monomial s 1) = F b R i s := by
  have h : monomial s (1 : K) = basisMonomials ι K s := by simp [coe_basisMonomials]
  rw [step, Basis.constr_basis, h, Basis.constr_basis]

noncomputable def Rn (b : Basis ι K L) : ℕ → L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K
  | 0 => R0 b
  | n + 1 => step b (Rn b n)

theorem Rn_good (b : Basis ι K L) (n : ℕ) {i : ι} {s : ι →₀ ℕ} (hg : Good i s) :
    Rn b n (b i) (monomial s 1) = X i * monomial s 1 := by
  cases n with
  | zero => exact R0_basis b i _
  | succ n => rw [Rn, step_mono, F_good b _ hg]

end Rep

theorem basis_induction {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
    {ι : Type*} (b : Basis ι K L) {P : L → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : K) x, P x → P (c • x)) (hb : ∀ i, P (b i)) : ∀ x, P x := by
  intro x
  have hx : x ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hb i
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

section Rep2

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [LinearOrder ι]

omit [LinearOrder ι] in
theorem R0_eq (b : Basis ι K L) (x : L) (p : MvPolynomial ι K) : R0 b x p = lf b x * p := by
  revert x
  refine basis_induction b ?_ ?_ ?_ ?_
  · simp
  · intro x y hx hy; simp [add_mul, hx, hy]
  · intro c x hx; simp [hx]
  · intro i; rw [R0_basis, lf_basis]

omit [LinearOrder ι] in
theorem lf_mul_mem (b : Basis ι K L) (x : L) {d : ℕ} {p : MvPolynomial ι K}
    (hp : p ∈ D K ι d) : lf b x * p ∈ D K ι (d + 1) := by
  revert x
  refine basis_induction b ?_ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [map_add, add_mul]; exact (D K ι (d + 1)).add_mem hx hy
  · intro c x hx
    rw [map_smul, smul_mul_assoc]; exact (D K ι (d + 1)).smul_mem c hx
  · intro i; rw [lf_basis]; exact X_mul_mem_D i hp

omit [LinearOrder ι] in
theorem extend (b : Basis ι K L) (R : L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K) (N : ℕ)
    (h : ∀ i s, deg s ≤ N → R (b i) (monomial s 1) - X i * monomial s 1 ∈ D K ι (deg s)) :
    ∀ x d, d ≤ N → ∀ p ∈ D K ι d, R x p - lf b x * p ∈ D K ι d := by
  intro x d hd p hp
  have key := D_map (d := d) (R x - LinearMap.mulLeft K (lf b x)) (D K ι d) ?_ p hp
  · simpa using key
  · intro s hs
    have hsN : deg s ≤ N := le_trans hs hd
    have : ∀ y : L, R y (monomial s 1) - lf b y * monomial s 1 ∈ D K ι (deg s) := by
      refine basis_induction b ?_ ?_ ?_ ?_
      · simp
      · intro y z hy hz
        have := (D K ι (deg s)).add_mem hy hz
        convert this using 1
        simp only [map_add, LinearMap.add_apply, add_mul]; abel
      · intro c y hy
        have := (D K ι (deg s)).smul_mem c hy
        convert this using 1
        simp [smul_sub]
      · intro i; rw [lf_basis]; exact h i s hsN
    have := D_mono (K := K) (ι := ι) hs (this x)
    simpa using this

theorem KEY (b : Basis ι K L) (n : ℕ) :
    ∀ i s, deg s ≤ n → Rn b n (b i) (monomial s 1) - X i * monomial s 1 ∈ D K ι (deg s) := by
  induction n with
  | zero =>
    intro i s hs
    have hs0 : s = 0 := deg_eq_zero (Nat.le_zero.mp hs)
    subst hs0
    rw [Rn_good b 0 (good_zero i), sub_self]
    exact (D K ι _).zero_mem
  | succ n ih =>
    intro i s hs
    by_cases hg : Good i s
    · rw [Rn_good b _ hg, sub_self]; exact (D K ι _).zero_mem
    · obtain ⟨k, s', hgk, hki, rfl⟩ := exists_decomp hg
      have hd : deg (Finsupp.single k 1 + s') = deg s' + 1 := by rw [deg_add, deg_single]; omega
      rw [hd] at hs ⊢
      have hBP := extend b (Rn b n) n ih
      rw [Rn, step_mono, F_low b _ hgk hki, mono_add]
      have hm : monomial s' (1 : K) ∈ D K ι (deg s') := mono_mem_D s' 1 le_rfl
      have hw : Rn b n (b i) (monomial s' 1) - X i * monomial s' 1 ∈ D K ι (deg s') :=
        ih i s' (by omega)
      have t1 : Rn b n (b k) (Rn b n (b i) (monomial s' 1) - X i * monomial s' 1)
          ∈ D K ι (deg s' + 1) := by
        have h1 := hBP (b k) (deg s') (by omega) _ hw
        have h2 : lf b (b k) * (Rn b n (b i) (monomial s' 1) - X i * monomial s' 1)
            ∈ D K ι (deg s' + 1) := lf_mul_mem b _ hw
        have := (D K ι (deg s' + 1)).add_mem (D_mono (Nat.le_succ _) h1) h2
        simpa using this
      have t2 : Rn b n ⁅b i, b k⁆ (monomial s' 1) ∈ D K ι (deg s' + 1) := by
        have h1 := hBP ⁅b i, b k⁆ (deg s') (by omega) _ hm
        have h2 : lf b ⁅b i, b k⁆ * monomial s' 1 ∈ D K ι (deg s' + 1) := lf_mul_mem b _ hm
        have := (D K ι (deg s' + 1)).add_mem (D_mono (Nat.le_succ _) h1) h2
        simpa using this
      have e : X k * X i * monomial s' (1 : K)
          + Rn b n (b k) (Rn b n (b i) (monomial s' 1) - X i * monomial s' 1)
          + Rn b n ⁅b i, b k⁆ (monomial s' 1) - X i * (X k * monomial s' 1)
          = Rn b n (b k) (Rn b n (b i) (monomial s' 1) - X i * monomial s' 1)
          + Rn b n ⁅b i, b k⁆ (monomial s' 1) := by ring
      rw [e]
      exact (D K ι _).add_mem t1 t2

end Rep2

section Rep3

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [LinearOrder ι]

omit [LinearOrder ι] in
theorem stab_poly (b : Basis ι K L) (R R' : L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K)
    (n : ℕ) (h : ∀ i s, deg s ≤ n → R (b i) (monomial s 1) = R' (b i) (monomial s 1)) :
    ∀ x, ∀ p ∈ D K ι n, R x p = R' x p := by
  intro x p hp
  have key := D_map (d := n) (R x - R' x) ⊥ ?_ p hp
  · simpa [sub_eq_zero] using key
  · intro s hs
    have : ∀ y : L, R y (monomial s 1) = R' y (monomial s 1) := by
      refine basis_induction b ?_ ?_ ?_ ?_
      · simp
      · intro y z hy hz; simp [hy, hz]
      · intro c y hy; simp [hy]
      · intro i; exact h i s hs
    simp [this x]

theorem Rn_low (b : Basis ι K L) (n : ℕ) {i k : ι} {s' : ι →₀ ℕ} (hgk : Good k s') (hki : k < i) :
    Rn b (n + 1) (b i) (monomial (Finsupp.single k 1 + s') 1) =
      X k * X i * monomial s' 1 + Rn b n (b k) (Rn b n (b i) (monomial s' 1) - X i * monomial s' 1)
        + Rn b n ⁅b i, b k⁆ (monomial s' 1) := by
  rw [Rn, step_mono, F_low b _ hgk hki]

theorem ST (b : Basis ι K L) (n : ℕ) :
    ∀ i s, deg s ≤ n → Rn b (n + 1) (b i) (monomial s 1) = Rn b n (b i) (monomial s 1) := by
  induction n with
  | zero =>
    intro i s hs
    have hs0 : s = 0 := deg_eq_zero (Nat.le_zero.mp hs)
    subst hs0
    rw [Rn_good b 1 (good_zero i), Rn_good b 0 (good_zero i)]
  | succ n ih =>
    intro i s hs
    by_cases hg : Good i s
    · rw [Rn_good b _ hg, Rn_good b _ hg]
    · obtain ⟨k, s', hgk, hki, rfl⟩ := exists_decomp hg
      have hd : deg (Finsupp.single k 1 + s') = deg s' + 1 := by rw [deg_add, deg_single]; omega
      rw [hd] at hs
      have hP := stab_poly b (Rn b (n + 1)) (Rn b n) n ih
      have hw : Rn b n (b i) (monomial s' 1) - X i * monomial s' 1 ∈ D K ι n :=
        D_mono (by omega) (KEY b n i s' (by omega))
      rw [Rn_low b (n + 1) hgk hki, Rn_low b n hgk hki,
        ih i s' (by omega), hP (b k) _ hw, hP ⁅b i, b k⁆ _ (mono_mem_D s' 1 (by omega))]

end Rep3

section Rep4

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [LinearOrder ι]

theorem Rn_stable (b : Basis ι K L) {m n : ℕ} (hmn : m ≤ n) (x : L) (s : ι →₀ ℕ)
    (hs : deg s ≤ m) : Rn b n x (monomial s 1) = Rn b m x (monomial s 1) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [← ih]
    exact stab_poly b (Rn b (n + 1)) (Rn b n) n (ST b n) x _ (mono_mem_D s 1 (le_trans hs hmn))

noncomputable def rho (b : Basis ι K L) : L →ₗ[K] MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  LinearMap.flip ((basisMonomials ι K).constr K
    (fun s => (LinearMap.flip (Rn b (deg s))) (monomial s 1)))

theorem rho_mono (b : Basis ι K L) (x : L) (s : ι →₀ ℕ) :
    rho b x (monomial s 1) = Rn b (deg s) x (monomial s 1) := by
  have h : monomial s (1 : K) = basisMonomials ι K s := by simp [coe_basisMonomials]
  simp only [rho, LinearMap.flip_apply]
  rw [h, Basis.constr_basis]
  rfl

theorem rho_eq (b : Basis ι K L) (n : ℕ) (x : L) : ∀ p ∈ D K ι n, rho b x p = Rn b n x p := by
  have key := D_map (d := n) (rho b x - Rn b n x) ⊥ ?_
  · intro p hp
    have := key p hp
    simpa [sub_eq_zero] using this
  · intro s hs
    simp [rho_mono, Rn_stable b hs]

theorem rho_good (b : Basis ι K L) {i : ι} {s : ι →₀ ℕ} (hg : Good i s) :
    rho b (b i) (monomial s 1) = X i * monomial s 1 := by
  rw [rho_mono, Rn_good b _ hg]

theorem rho_B (b : Basis ι K L) (x : L) {d : ℕ} {p : MvPolynomial ι K} (hp : p ∈ D K ι d) :
    rho b x p - lf b x * p ∈ D K ι d := by
  rw [rho_eq b d x p hp]
  exact extend b (Rn b d) d (KEY b d) x d le_rfl p hp

theorem rho_U (b : Basis ι K L) {i k : ι} {s' : ι →₀ ℕ} (hgk : Good k s') (hki : k < i) :
    rho b (b i) (X k * monomial s' 1) =
      rho b (b k) (rho b (b i) (monomial s' 1)) + rho b ⁅b i, b k⁆ (monomial s' 1) := by
  have hm : monomial s' (1 : K) ∈ D K ι (deg s') := mono_mem_D s' 1 le_rfl
  have hw : Rn b (deg s') (b i) (monomial s' 1) - X i * monomial s' 1 ∈ D K ι (deg s') :=
    KEY b _ i s' le_rfl
  have hgi : Good k (Finsupp.single i 1 + s') :=
    good_single_add_iff.mpr ⟨hki.le, hgk⟩
  have e1 : rho b (b i) (X k * monomial s' 1) = Rn b (deg s' + 1) (b i)
      (monomial (Finsupp.single k 1 + s') 1) := by
    rw [← mono_add, rho_mono, deg_add, deg_single, add_comm]
  have e2 : rho b (b i) (monomial s' 1) = X i * monomial s' 1
      + (Rn b (deg s') (b i) (monomial s' 1) - X i * monomial s' 1) := by
    rw [rho_mono]; abel
  have e3 : rho b (b k) (X i * monomial s' 1) = X k * X i * monomial s' 1 := by
    rw [← mono_add, rho_good b hgi, mono_add, mul_assoc]
  rw [e1, Rn_low b _ hgk hki, e2, map_add, e3, rho_eq b _ _ _ hw, rho_eq b _ _ _ hm]

end Rep4

section Rep5

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [LinearOrder ι]

def Cx (b : Basis ι K L) (x y : L) (p : MvPolynomial ι K) : Prop :=
  rho b x (rho b y p) - rho b y (rho b x p) = rho b ⁅x, y⁆ p

theorem Cx_add (b : Basis ι K L) {x y : L} {p q : MvPolynomial ι K} (h1 : Cx b x y p)
    (h2 : Cx b x y q) : Cx b x y (p + q) := by
  unfold Cx at *
  simp only [map_add]
  linear_combination h1 + h2

theorem Cx_smul (b : Basis ι K L) {x y : L} {p : MvPolynomial ι K} (c : K) (h1 : Cx b x y p) :
    Cx b x y (c • p) := by
  unfold Cx at *
  simp only [map_smul]
  rw [← smul_sub, h1]

theorem Cx_poly (b : Basis ι K L) {d : ℕ} (x y : L)
    (h : ∀ t : ι →₀ ℕ, deg t ≤ d → Cx b x y (monomial t 1)) : ∀ p ∈ D K ι d, Cx b x y p := by
  apply D_induction (P := fun p => Cx b x y p)
  · unfold Cx; simp
  · intro p q hp hq; exact Cx_add b hp hq
  · intro c p hp; exact Cx_smul b c hp
  · exact h

theorem case1 (b : Basis ι K L) {i j : ι} {m : ι →₀ ℕ} (hji : j < i) (hg : Good j m) :
    Cx b (b i) (b j) (monomial m 1) := by
  unfold Cx
  rw [rho_good b hg, rho_U b hg hji]
  abel

theorem case2 (b : Basis ι K L) {i j k : ι} {s' : ι →₀ ℕ} (hgk : Good k s') (hkj : k < j)
    (hji : j < i) (IHp : ∀ x y, ∀ p ∈ D K ι (deg s'), Cx b x y p) :
    Cx b (b i) (b j) (monomial (Finsupp.single k 1 + s') 1) := by
  have hki : k < i := hkj.trans hji
  have hm : monomial s' (1 : K) ∈ D K ι (deg s') := mono_mem_D s' 1 le_rfl
  have hqj : ∀ a c : ι, k < a → k < c →
      Cx b (b c) (b k) (rho b (b a) (monomial s' 1)) := by
    intro a c hka hkc
    have hw := rho_B b (b a) hm
    rw [lf_basis] at hw
    have e : rho b (b a) (monomial s' 1) = X a * monomial s' 1 +
        (rho b (b a) (monomial s' 1) - X a * monomial s' 1) := by abel
    rw [e]
    apply Cx_add
    · rw [← mono_add]
      exact case1 b hkc (good_single_add_iff.mpr ⟨hka.le, hgk⟩)
    · exact IHp _ _ _ hw
  have F1 := hqj j i hkj hki
  have F2 := hqj i j hki hkj
  have F3 := IHp (b i) (b j) _ hm
  have F4 := IHp ⁅b i, b k⁆ (b j) _ hm
  have F5 := IHp (b i) ⁅b j, b k⁆ _ hm
  have F6 := IHp ⁅b i, b j⁆ (b k) _ hm
  unfold Cx at F1 F2 F3 F4 F5 F6 ⊢
  have F3' := congrArg (rho b (b k)) F3
  simp only [map_sub] at F3'
  rw [rho_good b hgk] at F6
  have J : rho b ⁅⁅b i, b k⁆, b j⁆ (monomial s' 1) + rho b ⁅b i, ⁅b j, b k⁆⁆ (monomial s' 1)
      = rho b ⁅⁅b i, b j⁆, b k⁆ (monomial s' 1) := by
    have : ⁅⁅b i, b k⁆, b j⁆ + ⁅b i, ⁅b j, b k⁆⁆ = ⁅⁅b i, b j⁆, b k⁆ := by
      have h := lie_skew (b j) ⁅b i, b k⁆
      rw [leibniz_lie (b i) (b j) (b k), ← h]
      abel
    rw [← this, map_add, LinearMap.add_apply]
  rw [mono_add, rho_U b hgk hkj, rho_U b hgk hki, map_add, map_add]
  linear_combination F1 - F2 + F3' + F4 + F5 - F6 + J

end Rep5

section Rep6

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [LinearOrder ι]

theorem Cx_bilinear (b : Basis ι K L) (p : MvPolynomial ι K) (h : ∀ i j, Cx b (b i) (b j) p) :
    ∀ x y, Cx b x y p := by
  intro x y
  revert x
  refine basis_induction b ?_ ?_ ?_ ?_
  · unfold Cx; simp
  · intro x x' hx hx'
    unfold Cx at *
    simp only [map_add, LinearMap.add_apply, add_lie]
    linear_combination hx + hx'
  · intro c x hx
    unfold Cx at *
    simp only [map_smul, LinearMap.smul_apply, smul_lie]
    rw [← smul_sub, hx]
  · intro i
    revert y
    refine basis_induction b ?_ ?_ ?_ ?_
    · unfold Cx; simp
    · intro y y' hy hy'
      unfold Cx at *
      simp only [map_add, LinearMap.add_apply, lie_add]
      linear_combination hy + hy'
    · intro c y hy
      unfold Cx at *
      simp only [map_smul, LinearMap.smul_apply, lie_smul]
      rw [← smul_sub, hy]
    · exact h i

theorem Cmono (b : Basis ι K L) (d : ℕ) :
    ∀ s : ι →₀ ℕ, deg s = d → ∀ x y, Cx b x y (monomial s 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s hs
    have IHp : ∀ d' < d, ∀ x y, ∀ p ∈ D K ι d', Cx b x y p := fun d' hd' x y =>
      Cx_poly b x y (fun t ht => ih (deg t) (lt_of_le_of_lt ht hd') t rfl x y)
    have hlt : ∀ i j, j < i → Cx b (b i) (b j) (monomial s 1) := by
      intro i j hji
      by_cases hg : Good j s
      · exact case1 b hji hg
      · obtain ⟨k, s', hgk, hkj, rfl⟩ := exists_decomp hg
        have hdeg : deg s' < d := by rw [← hs, deg_add, deg_single]; omega
        exact case2 b hgk hkj hji (IHp (deg s') hdeg)
    apply Cx_bilinear
    intro i j
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact hlt i j hji
    · unfold Cx; simp
    · have := hlt j i hij
      unfold Cx at *
      rw [← lie_skew (b i) (b j), map_neg, LinearMap.neg_apply]
      linear_combination -this

theorem rho_lie (b : Basis ι K L) (x y : L) (p : MvPolynomial ι K) :
    rho b ⁅x, y⁆ p = rho b x (rho b y p) - rho b y (rho b x p) := by
  have hp : p ∈ D K ι p.totalDegree := by
    unfold D; rw [mem_restrictTotalDegree]
  exact (Cx_poly b x y (fun t _ => Cmono b _ t rfl x y) p hp).symm

noncomputable instance instLieRingEndPoly (K : Type*) [Field K] (ι : Type*) :
    LieRing (Module.End K (MvPolynomial ι K)) := LieRing.ofAssociativeRing

noncomputable def rhoLie (b : Basis ι K L) : L →ₗ⁅K⁆ Module.End K (MvPolynomial ι K) :=
  { rho b with
    map_lie' := fun {x y} => by
      refine LinearMap.ext fun p => ?_
      rw [LieRing.of_associative_ring_bracket]
      exact rho_lie b x y p }

end Rep6

section Rep7

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [LinearOrder ι]

noncomputable instance instLieRingU (K : Type*) [Field K] (L : Type*) [LieRing L]
    [LieAlgebra K L] : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing

noncomputable def eU (K : Type*) [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] (x : L) :
    UniversalEnvelopingAlgebra K L := UniversalEnvelopingAlgebra.ι K x

theorem eU_add (x y : L) : eU K (x + y) = eU K x + eU K y := by
  unfold eU; exact map_add (UniversalEnvelopingAlgebra.ι K) x y

theorem eU_smul (c : K) (x : L) : eU K (c • x) = c • eU K x := by
  unfold eU; exact map_smul (UniversalEnvelopingAlgebra.ι K) c x

theorem eU_lie (x y : L) : eU K ⁅x, y⁆ = eU K x * eU K y - eU K y * eU K x := by
  unfold eU
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]

theorem eU_comm (x y : L) : eU K x * eU K y = eU K y * eU K x + eU K ⁅x, y⁆ := by
  rw [eU_lie]; abel

open Classical in
noncomputable def psi0 (b : Basis ι K L) (s : ι →₀ ℕ) : UniversalEnvelopingAlgebra K L :=
  if h : ∃ p : ι × (ι →₀ ℕ), Good p.1 p.2 ∧ s = Finsupp.single p.1 1 + p.2 then
    eU K (b h.choose.1) * psi0 b h.choose.2
  else 1
termination_by deg s
decreasing_by
  have h2 := congrArg deg h.choose_spec.2
  rw [deg_add, deg_single] at h2
  omega

theorem psi0_succ (b : Basis ι K L) {k : ι} {s' : ι →₀ ℕ} (hg : Good k s') :
    psi0 b (Finsupp.single k 1 + s') = eU K (b k) * psi0 b s' := by
  classical
  have hex : ∃ p : ι × (ι →₀ ℕ), Good p.1 p.2 ∧ Finsupp.single k 1 + s' =
      Finsupp.single p.1 1 + p.2 := ⟨(k, s'), hg, rfl⟩
  rw [psi0, dif_pos hex]
  obtain ⟨h1, h3⟩ := hex.choose_spec
  have := decomp_unique hg h1 h3
  rw [← this.1, ← this.2]

theorem psi0_zero (b : Basis ι K L) : psi0 b (0 : ι →₀ ℕ) = 1 := by
  classical
  rw [psi0, dif_neg]
  rintro ⟨p, _, h⟩
  have h2 := congrArg deg h
  rw [deg_add, deg_single, deg_zero] at h2
  omega

theorem decomp_of_ne_zero {s : ι →₀ ℕ} (hs : s ≠ 0) :
    ∃ (k : ι) (s' : ι →₀ ℕ), Good k s' ∧ s = Finsupp.single k 1 + s' := by
  have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs
  set k := s.support.min' hne with hk
  have hkmem : k ∈ s.support := Finset.min'_mem _ _
  refine ⟨k, s - Finsupp.single k 1, ?_, ?_⟩
  · intro n hn
    have hn' : n ∈ s.support := by
      rw [Finsupp.mem_support_iff] at *
      intro h0; apply hn; simp [h0]
    exact Finset.min'_le _ _ hn'
  · have : Finsupp.single k 1 ≤ s := by
      rw [Finsupp.single_le_iff]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hkmem)
    rw [add_tsub_cancel_of_le this]

noncomputable def psi (b : Basis ι K L) : MvPolynomial ι K →ₗ[K] UniversalEnvelopingAlgebra K L :=
  (basisMonomials ι K).constr K (fun s => psi0 b s)

theorem psi_mono (b : Basis ι K L) (s : ι →₀ ℕ) : psi b (monomial s 1) = psi0 b s := by
  have h : monomial s (1 : K) = basisMonomials ι K s := by simp [coe_basisMonomials]
  rw [h, psi, Basis.constr_basis]

noncomputable def Phi (b : Basis ι K L) :
    UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K (MvPolynomial ι K) :=
  UniversalEnvelopingAlgebra.lift K (rhoLie b)

theorem Phi_eU (b : Basis ι K L) (x : L) : Phi b (eU K x) = rho b x := by
  unfold Phi eU
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

theorem theta_psi0 (b : Basis ι K L) (d : ℕ) :
    ∀ s : ι →₀ ℕ, deg s = d → Phi b (psi0 b s) 1 = monomial s 1 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s hs
    by_cases h0 : s = 0
    · subst h0; rw [psi0_zero, map_one (Phi b), Module.End.one_apply]; simp
    · obtain ⟨k, s', hg, rfl⟩ := decomp_of_ne_zero h0
      have hd : deg s' < d := by rw [← hs, deg_add, deg_single]; omega
      rw [psi0_succ b hg, map_mul, Phi_eU, Module.End.mul_apply, ih _ hd s' rfl,
        rho_good b hg, mono_add]

end Rep7

section Rep8

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [LinearOrder ι]

theorem eU_zero : eU K (0 : L) = 0 := by
  unfold eU; exact map_zero (UniversalEnvelopingAlgebra.ι K)

theorem int_poly (b : Basis ι K L) (d : ℕ) (x : L)
    (h : ∀ t : ι →₀ ℕ, deg t ≤ d → eU K x * psi0 b t = psi b (rho b x (monomial t 1))) :
    ∀ p ∈ D K ι d, eU K x * psi b p = psi b (rho b x p) := by
  apply D_induction (P := fun p => eU K x * psi b p = psi b (rho b x p))
  · simp
  · intro p q hp hq; rw [map_add, mul_add, hp, hq, map_add, map_add]
  · intro c p hp; rw [map_smul, mul_smul_comm, hp, map_smul, map_smul]
  · intro t ht; rw [psi_mono]; exact h t ht

theorem int_ext (b : Basis ι K L) (p : MvPolynomial ι K) (u : UniversalEnvelopingAlgebra K L)
    (h : ∀ i, eU K (b i) * u = psi b (rho b (b i) p)) :
    ∀ x, eU K x * u = psi b (rho b x p) := by
  refine basis_induction b ?_ ?_ ?_ ?_
  · rw [eU_zero]; simp
  · intro x y hx hy; rw [eU_add, add_mul, hx, hy, map_add, LinearMap.add_apply, map_add]
  · intro c x hx
    rw [eU_smul, smul_mul_assoc, hx, map_smul, LinearMap.smul_apply, map_smul]
  · exact h

theorem int_mono (b : Basis ι K L) (d : ℕ) :
    ∀ s : ι →₀ ℕ, deg s = d → ∀ x, eU K x * psi0 b s = psi b (rho b x (monomial s 1)) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s hs
    have IHp : ∀ d' < d, ∀ x, ∀ p ∈ D K ι d', eU K x * psi b p = psi b (rho b x p) :=
      fun d' hd' x => int_poly b d' x (fun t ht => ih (deg t) (lt_of_le_of_lt ht hd') t rfl x)
    apply int_ext b (monomial s 1) (psi0 b s)
    intro j
    by_cases hg : Good j s
    · rw [rho_good b hg, ← mono_add, psi_mono, psi0_succ b hg]
    · obtain ⟨k, s', hgk, hkj, rfl⟩ := exists_decomp hg
      have hlt : deg s' < d := by rw [← hs, deg_add, deg_single]; omega
      have IHx : ∀ x, eU K x * psi0 b s' = psi b (rho b x (monomial s' 1)) := ih _ hlt s' rfl
      have hm' : monomial s' (1 : K) ∈ D K ι (deg s') := mono_mem_D s' 1 le_rfl
      obtain ⟨w, hwD, hw⟩ : ∃ w ∈ D K ι (deg s'),
          rho b (b j) (monomial s' 1) = X j * monomial s' 1 + w := by
        refine ⟨rho b (b j) (monomial s' 1) - X j * monomial s' 1, ?_, by abel⟩
        have := rho_B b (b j) hm'
        rwa [lf_basis] at this
      have e3 : eU K (b k) * psi b (X j * monomial s' 1)
          = psi b (rho b (b k) (X j * monomial s' 1)) := by
        have hgj : Good k (Finsupp.single j 1 + s') := good_single_add_iff.mpr ⟨hkj.le, hgk⟩
        rw [← mono_add, psi_mono, rho_good b hgj, ← mono_add, psi_mono, psi0_succ b hgj]
      have e4 : eU K (b k) * psi b w = psi b (rho b (b k) w) :=
        IHp (deg s') hlt (b k) w hwD
      have hq : eU K (b k) * psi b (rho b (b j) (monomial s' 1))
          = psi b (rho b (b k) (rho b (b j) (monomial s' 1))) := by
        simp only [hw, map_add, mul_add, e3, e4]
      rw [psi0_succ b hgk, ← mul_assoc, eU_comm, add_mul, mul_assoc, IHx (b j), IHx ⁅b j, b k⁆,
        hq, ← map_add, mono_add, rho_U b hgk hkj]

end Rep8

section Rep9

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [LinearOrder ι]

theorem int_gen (b : Basis ι K L) (x : L) (p : MvPolynomial ι K) :
    eU K x * psi b p = psi b (rho b x p) := by
  have hp : p ∈ D K ι p.totalDegree := by
    unfold D; rw [mem_restrictTotalDegree]
  exact int_poly b p.totalDegree x (fun t _ => int_mono b _ t rfl x) p hp

theorem mul_psi (b : Basis ι K L) (u : UniversalEnvelopingAlgebra K L) (q : MvPolynomial ι K) :
    u * psi b q = psi b (Phi b u q) := by
  have hsurj : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom K L) :=
    fun u => Quotient.inductionOn' u fun t => ⟨t, rfl⟩
  obtain ⟨t, rfl⟩ := hsurj u
  induction t using TensorAlgebra.induction generalizing q with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Module.algebraMap_end_apply, map_smul]
  | ι x =>
    have : UniversalEnvelopingAlgebra.mkAlgHom K L (TensorAlgebra.ι K x) = eU K x := rfl
    rw [this, Phi_eU, int_gen]
  | mul a c ha hc =>
    rw [map_mul, mul_assoc, hc, ha, map_mul, Module.End.mul_apply]
  | add a c ha hc =>
    rw [map_add, add_mul, ha, hc, map_add, LinearMap.add_apply, map_add]

theorem psi_one (b : Basis ι K L) : psi b 1 = 1 := by
  have h : (1 : MvPolynomial ι K) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h, psi_mono, psi0_zero]

theorem psi_surj (b : Basis ι K L) (u : UniversalEnvelopingAlgebra K L) :
    ∃ p, psi b p = u := by
  refine ⟨Phi b u 1, ?_⟩
  have := mul_psi b u 1
  rw [psi_one, mul_one] at this
  exact this.symm

theorem theta_psi (b : Basis ι K L) (p : MvPolynomial ι K) : Phi b (psi b p) 1 = p := by
  have key : ((LinearMap.applyₗ (1 : MvPolynomial ι K)).comp
      ((Phi b).toLinearMap.comp (psi b))) = LinearMap.id := by
    apply (basisMonomials ι K).ext
    intro s
    have h : basisMonomials ι K s = monomial s (1 : K) := by simp [coe_basisMonomials]
    simp only [LinearMap.comp_apply, h, psi_mono, LinearMap.id_apply, LinearMap.applyₗ_apply_apply]
    exact theta_psi0 b _ s rfl
  exact LinearMap.congr_fun key p

theorem psi_inj (b : Basis ι K L) : Function.Injective (psi b) := by
  intro p q h
  rw [← theta_psi b p, ← theta_psi b q, h]

end Rep9

noncomputable def Dlt (K : Type*) [Field K] (ι : Type*) : ℕ → Submodule K (MvPolynomial ι K)
  | 0 => ⊥
  | d + 1 => D K ι d

theorem Dlt_le_D {K : Type*} [Field K] {ι : Type*} (d : ℕ) : Dlt K ι d ≤ D K ι d := by
  cases d with
  | zero => exact bot_le
  | succ d => exact D_mono (Nat.le_succ d)

theorem Dlt_mono {K : Type*} [Field K] {ι : Type*} {d e : ℕ} (h : d ≤ e) :
    Dlt K ι d ≤ Dlt K ι e := by
  cases d with
  | zero => exact bot_le
  | succ d =>
    cases e with
    | zero => omega
    | succ e => exact D_mono (by omega)

theorem X_mul_Dlt {K : Type*} [Field K] {ι : Type*} (i : ι) {d : ℕ} {r : MvPolynomial ι K}
    (hr : r ∈ Dlt K ι d) : X i * r ∈ Dlt K ι (d + 1) := by
  cases d with
  | zero =>
    have : r = 0 := by simpa [Dlt] using hr
    subst this
    simp
  | succ d => exact X_mul_mem_D i hr

theorem mono_mul_mem {K : Type*} [Field K] {ι : Type*} (s : ι →₀ ℕ) {n : ℕ}
    {q : MvPolynomial ι K} (hq : q ∈ D K ι n) : monomial s 1 * q ∈ D K ι (deg s + n) := by
  unfold D at *
  rw [mem_restrictTotalDegree] at *
  calc (monomial s (1 : K) * q).totalDegree
      ≤ (monomial s (1 : K)).totalDegree + q.totalDegree := totalDegree_mul _ _
    _ ≤ deg s + n := add_le_add (totalDegree_monomial_le s 1) hq

section Rep10

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [LinearOrder ι]

theorem DEG (b : Basis ι K L) (d : ℕ) : ∀ s : ι →₀ ℕ, deg s = d → ∀ n, ∀ q ∈ D K ι n,
    Phi b (psi0 b s) q - monomial s 1 * q ∈ Dlt K ι (deg s + n) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s hs n q hq
    by_cases h0 : s = 0
    · subst h0
      have h1 : (monomial (0 : ι →₀ ℕ) (1 : K)) = 1 := by rw [← C_apply, C_1]
      rw [psi0_zero, map_one (Phi b), Module.End.one_apply, h1, one_mul, sub_self]
      exact (Dlt K ι _).zero_mem
    · obtain ⟨k, s', hg, rfl⟩ := decomp_of_ne_zero h0
      have hd : deg s' < d := by rw [← hs, deg_add, deg_single]; omega
      have IH := ih (deg s') hd s' rfl n q hq
      have hidx : deg (Finsupp.single k 1 + s') + n = (deg s' + n) + 1 := by
        rw [deg_add, deg_single]; omega
      rw [hidx, psi0_succ b hg, map_mul, Phi_eU, Module.End.mul_apply, mono_add]
      set Q := Phi b (psi0 b s') q with hQ
      set r := Q - monomial s' 1 * q with hr
      have hQ' : Q = monomial s' 1 * q + r := by rw [hr]; abel
      have hQD : Q ∈ D K ι (deg s' + n) := by
        rw [hQ']; exact (D K ι _).add_mem (mono_mul_mem s' hq) (Dlt_le_D _ IH)
      have h1 := rho_B b (b k) hQD
      rw [lf_basis] at h1
      have h2 := X_mul_Dlt (K := K) k IH
      have e : rho b (b k) Q - X k * monomial s' 1 * q
          = (rho b (b k) Q - X k * Q) + X k * r := by
        rw [hQ']; ring
      show _ ∈ D K ι (deg s' + n)
      rw [e]
      exact (D K ι _).add_mem h1 h2

theorem DEGp (b : Basis ι K L) (m : ℕ) : ∀ p ∈ D K ι m, ∀ n, ∀ q ∈ D K ι n,
    Phi b (psi b p) q - p * q ∈ Dlt K ι (m + n) := by
  intro p hp n q hq
  revert p
  apply D_induction (P := fun p => Phi b (psi b p) q - p * q ∈ Dlt K ι (m + n))
  · simp
  · intro p p' hp hp'
    have := (Dlt K ι (m + n)).add_mem hp hp'
    convert this using 1
    simp only [map_add, LinearMap.add_apply, add_mul]; abel
  · intro c p hp
    have := (Dlt K ι (m + n)).smul_mem c hp
    convert this using 1
    simp [smul_sub]
  · intro s hs
    rw [psi_mono]
    exact Dlt_mono (by omega) (DEG b _ s rfl n q hq)

theorem nonvanish (b : Basis ι K L) {p q : MvPolynomial ι K} (hp : p ≠ 0) (hq : q ≠ 0) :
    Phi b (psi b p) q ≠ 0 := by
  intro h0
  have hpD : p ∈ D K ι p.totalDegree := by unfold D; rw [mem_restrictTotalDegree]
  have hqD : q ∈ D K ι q.totalDegree := by unfold D; rw [mem_restrictTotalDegree]
  have h := DEGp b _ p hpD _ q hqD
  rw [h0, zero_sub] at h
  have h' : p * q ∈ Dlt K ι (p.totalDegree + q.totalDegree) := by simpa using h
  have hne : p * q ≠ 0 := mul_ne_zero hp hq
  have hdeg := totalDegree_mul_of_isDomain hp hq
  generalize p.totalDegree + q.totalDegree = N at h' hdeg
  cases N with
  | zero => exact hne (by simpa [Dlt] using h')
  | succ a =>
    have : (p * q).totalDegree ≤ a := by
      have h'' : p * q ∈ D K ι a := h'
      unfold D at h''
      rwa [mem_restrictTotalDegree] at h''
    omega

theorem core (b : Basis ι K L) : IsDomain (UniversalEnvelopingAlgebra K L) := by
  have : Nontrivial (UniversalEnvelopingAlgebra K L) :=
    ⟨⟨psi b 0, psi b 1, fun h => zero_ne_one (psi_inj b h)⟩⟩
  have : NoZeroDivisors (UniversalEnvelopingAlgebra K L) := by
    refine ⟨fun {u v} huv => ?_⟩
    obtain ⟨p, rfl⟩ := psi_surj b u
    obtain ⟨q, rfl⟩ := psi_surj b v
    rw [mul_psi] at huv
    have h1 : Phi b (psi b p) q = 0 := psi_inj b (huv.trans (map_zero _).symm)
    by_cases hp : p = 0
    · left; rw [hp, map_zero]
    · by_cases hq : q = 0
      · right; rw [hq, map_zero]
      · exact absurd h1 (nonvanish b hp hq)
  exact NoZeroDivisors.to_isDomain _

end Rep10


end PBW

theorem OMA.solution : type_of% @OMA.S_mo_225283.main := by
  intro K _ L _ _
  classical
  let : LinearOrder (Module.Basis.ofVectorSpaceIndex K L) :=
    linearOrderOfSTO WellOrderingRel
  exact PBW.core (Module.Basis.ofVectorSpace K L)
