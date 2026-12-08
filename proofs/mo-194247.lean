import OMAStatements.S_mo_194247

open OMA.S_mo_194247

abbrev F2 : Type := FreeGroup (Fin 2)

noncomputable def eA : F2 := FreeGroup.of 0

noncomputable def eT : F2 := FreeGroup.of 0 * FreeGroup.of 1

noncomputable def eF (k : ℤ) : F2 := eA ^ k * eT * eA ^ (-k)

noncomputable def eS : Subgroup F2 := Subgroup.closure (Set.range eF)

noncomputable def chi : F2 →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = 0 then Multiplicative.ofAdd 1 else Multiplicative.ofAdd (-1)

noncomputable def iota : FreeGroup (Fin 1) →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd 1

lemma iota_d (x : F2) : iota (d 1 x) = iota (d 0 x) * chi x := by
  have h : iota.comp (d 1) = iota.comp (d 0) * chi := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [d, iota, chi]
  have := congrArg (fun g => g x) h
  simpa using this

lemma chi_of_mem (x : F2) (hx : x ∈ E 1) : chi x = 1 := by
  have h0 : x ∈ MonoidHom.eqLocus (d 0) (d 1) := by
    have := (Subgroup.mem_iInf.mp hx) 1
    simpa using this
  have h : d 0 x = d 1 x := h0
  have := iota_d x
  rw [← h] at this
  simpa using this.symm

lemma conj_mem (m : ℤ) {x : F2} (hx : x ∈ eS) : eA ^ m * x * eA ^ (-m) ∈ eS := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    have h : eA ^ m * eF k * eA ^ (-m) = eF (m + k) := by
      simp only [eF]; group
    rw [h]
    exact Subgroup.subset_closure ⟨m + k, rfl⟩
  | one => simp
  | mul x y _ _ hx hy =>
    have h : eA ^ m * (x * y) * eA ^ (-m) = (eA ^ m * x * eA ^ (-m)) * (eA ^ m * y * eA ^ (-m)) := by
      group
    rw [h]
    exact mul_mem hx hy
  | inv x _ hx =>
    have h : eA ^ m * x⁻¹ * eA ^ (-m) = (eA ^ m * x * eA ^ (-m))⁻¹ := by
      group
    rw [h]
    exact inv_mem hx

def Pd (w : F2) : Prop := ∃ h ∈ eS, ∃ e : ℤ, w = h * eA ^ e ∧ chi w = Multiplicative.ofAdd e

lemma Pd_mul {x y : F2} (hx : Pd x) (hy : Pd y) : Pd (x * y) := by
  obtain ⟨h1, hh1, e1, rfl, c1⟩ := hx
  obtain ⟨h2, hh2, e2, rfl, c2⟩ := hy
  refine ⟨h1 * (eA ^ e1 * h2 * eA ^ (-e1)), mul_mem hh1 (conj_mem e1 hh2), e1 + e2, ?_, ?_⟩
  · group
  · rw [map_mul, c1, c2]; rfl

lemma Pd_inv {x : F2} (hx : Pd x) : Pd x⁻¹ := by
  obtain ⟨h1, hh1, e1, rfl, c1⟩ := hx
  refine ⟨eA ^ (-e1) * h1⁻¹ * eA ^ (-(-e1)), conj_mem (-e1) (inv_mem hh1), -e1, ?_, ?_⟩
  · group
  · rw [map_inv, c1]; rfl

lemma Pd_all (w : F2) : Pd w := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨1, one_mem _, 0, by simp, by simp⟩
  | of x =>
    fin_cases x
    · exact ⟨1, one_mem _, 1, by simp [eA], by simp [chi]⟩
    · refine ⟨eF (-1), Subgroup.subset_closure ⟨-1, rfl⟩, -1, ?_, ?_⟩
      · simp only [eF, eT, eA]; group; rfl
      · simp [chi]
  | inv_of x ih => exact Pd_inv ih
  | mul x y hx hy => exact Pd_mul hx hy

lemma eF_mem_E (k : ℤ) : eF k ∈ E 1 := by
  rw [E, Subgroup.mem_iInf]
  intro i
  fin_cases i
  · simp
  · change d 0 (eF k) = d _ (eF k)
    simp only [eF, eT, eA, map_mul, map_zpow]
    simp [d]
    group

lemma E_eq : E 1 = eS := by
  apply le_antisymm
  · intro x hx
    obtain ⟨h, hh, e, hxe, hc⟩ := Pd_all x
    have h1 := chi_of_mem x hx
    rw [hc] at h1
    have he : e = 0 := by
      have := congrArg Multiplicative.toAdd h1
      simpa using this
    rw [hxe, he]
    simpa using hh
  · rw [eS, Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    exact eF_mem_E k

noncomputable def eH (N : ℕ) : Subgroup F2 :=
  Subgroup.closure (eF '' Set.Icc (-(N : ℤ)) N)

lemma eH_mono {N M : ℕ} (h : N ≤ M) : eH N ≤ eH M := by
  apply Subgroup.closure_mono
  apply Set.image_mono
  intro k hk
  constructor <;> [have := hk.1; have := hk.2] <;> omega

lemma exists_bound {g : F2} (hg : g ∈ eS) : ∃ N : ℕ, g ∈ eH N := by
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    refine ⟨k.natAbs, Subgroup.subset_closure ⟨k, ⟨?_, ?_⟩, rfl⟩⟩ <;> omega
  | one => exact ⟨0, one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, mul_mem (eH_mono (le_max_left _ _) hN) (eH_mono (le_max_right _ _) hM)⟩
  | inv x _ hx =>
    obtain ⟨N, hN⟩ := hx
    exact ⟨N, inv_mem hN⟩

lemma exists_bound_finset (T : Finset F2) (hT : ∀ g ∈ T, g ∈ eS) :
    ∃ N : ℕ, ∀ g ∈ T, g ∈ eH N := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a T ha ih =>
    obtain ⟨N, hN⟩ := ih (fun g hg => hT g (Finset.mem_insert_of_mem hg))
    obtain ⟨M, hM⟩ := exists_bound (hT a (Finset.mem_insert_self a T))
    refine ⟨max N M, ?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact eH_mono (le_max_right _ _) hM
    · exact eH_mono (le_max_left _ _) (hN g hg)

noncomputable def phi : F2 →* Equiv.Perm ℤ :=
  FreeGroup.lift fun i => if i = 0 then Equiv.addRight (1 : ℤ)
    else (Equiv.addRight (1 : ℤ))⁻¹ * Equiv.swap 0 1

lemma phi_a (k : ℤ) (m : ℤ) : (phi (eA ^ k)) m = m + k := by
  rw [map_zpow]
  have : phi eA = Equiv.addRight (1 : ℤ) := by simp [phi, eA]
  rw [this]
  induction k using Int.induction_on generalizing m with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    simp; ring
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    have : ((Equiv.addRight (1 : ℤ))⁻¹) m = m - 1 := by simp [sub_eq_add_neg]
    rw [this, ih]; ring

lemma phi_t : phi eT = Equiv.swap 0 1 := by
  ext m
  simp [phi, eT]

lemma phi_F (k m : ℤ) : (phi (eF k)) m = (Equiv.swap k (k + 1)) m := by
  have h : phi (eF k) = phi (eA ^ k) * Equiv.swap 0 1 * phi (eA ^ (-k)) := by
    simp only [eF, map_mul, phi_t]
  rw [h]
  simp only [Equiv.Perm.mul_apply, phi_a]
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_194247.main := by
  rintro ⟨T, hT⟩
  have hTS : ∀ g ∈ T, g ∈ eS := fun g hg => by
    rw [← E_eq, ← hT]; exact Subgroup.subset_closure hg
  obtain ⟨N, hN⟩ := exists_bound_finset T hTS
  have h1 : eF ((N : ℤ) + 1) ∈ eH N := by
    have h2 : eF ((N : ℤ) + 1) ∈ eS := Subgroup.subset_closure ⟨_, rfl⟩
    rw [← E_eq, ← hT] at h2
    exact (Subgroup.closure_le _).2 (fun g hg => hN g hg) h2
  let K : Subgroup (Equiv.Perm ℤ) :=
    { carrier := {σ | ∀ m, m ∉ Set.Icc (-(N : ℤ)) ((N : ℤ) + 1) → σ m = m}
      mul_mem' := by
        intro σ τ hσ hτ m hm
        simp only [Equiv.Perm.mul_apply]
        rw [hτ m hm, hσ m hm]
      one_mem' := by
        intro m _
        rfl
      inv_mem' := by
        intro σ hσ m hm
        rw [Equiv.Perm.inv_eq_iff_eq]
        exact (hσ m hm).symm }
  have hle : eH N ≤ K.comap phi := by
    rw [eH, Subgroup.closure_le]
    rintro _ ⟨k, hk, rfl⟩
    show phi (eF k) ∈ K
    intro m hm
    rw [phi_F, Equiv.swap_apply_of_ne_of_ne]
    · intro h
      apply hm
      constructor <;> [have := hk.1; have := hk.2] <;> omega
    · intro h
      apply hm
      constructor <;> [have := hk.1; have := hk.2] <;> omega
  have h3 : phi (eF ((N : ℤ) + 1)) ∈ K := hle h1
  have h4 := h3 ((N : ℤ) + 2) (by
    intro h; have := h.2; omega)
  rw [phi_F, show (N : ℤ) + 2 = (N : ℤ) + 1 + 1 by ring, Equiv.swap_apply_right] at h4
  omega
