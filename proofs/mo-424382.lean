import OMAStatements.S_mo_424382

open OMA.S_mo_424382
open Cardinal Set

lemma card_closed_le : Cardinal.mk {C : Set ℝ // IsClosed C} ≤ Cardinal.continuum := by
  have hcount : Cardinal.mk (TopologicalSpace.countableBasis ℝ) ≤ Cardinal.aleph0 :=
    (TopologicalSpace.countable_countableBasis ℝ).le_aleph0
  let φ : {C : Set ℝ // IsClosed C} → Set (TopologicalSpace.countableBasis ℝ) :=
    fun C => {s | (s : Set ℝ) ⊆ C.1ᶜ}
  have hinj : Function.Injective φ := by
    intro C D h
    apply Subtype.ext
    have hC := (TopologicalSpace.isBasis_countableBasis ℝ).open_eq_sUnion' C.2.isOpen_compl
    have hD := (TopologicalSpace.isBasis_countableBasis ℝ).open_eq_sUnion' D.2.isOpen_compl
    have : C.1ᶜ = D.1ᶜ := by
      rw [hC, hD]
      congr 1
      ext s
      constructor
      · rintro ⟨hs, hsub⟩
        have := (Set.ext_iff.mp h) ⟨s, hs⟩
        exact ⟨hs, this.mp hsub⟩
      · rintro ⟨hs, hsub⟩
        have := (Set.ext_iff.mp h) ⟨s, hs⟩
        exact ⟨hs, this.mpr hsub⟩
    simpa using this
  calc Cardinal.mk {C : Set ℝ // IsClosed C} ≤ Cardinal.mk (Set (TopologicalSpace.countableBasis ℝ)) :=
        Cardinal.mk_le_of_injective hinj
    _ = 2 ^ Cardinal.mk (TopologicalSpace.countableBasis ℝ) := Cardinal.mk_set
    _ ≤ 2 ^ Cardinal.aleph0 := Cardinal.power_le_power_left two_ne_zero hcount
    _ = Cardinal.continuum := Cardinal.two_power_aleph0

lemma card_perfect_ge (P : Set ℝ) (hP : Perfect P) (hne : P.Nonempty) :
    Cardinal.continuum ≤ Cardinal.mk P := by
  obtain ⟨f, hfP, -, hfi⟩ := hP.exists_nat_bool_injection hne
  have h1 : Cardinal.mk (ℕ → Bool) ≤ Cardinal.mk P :=
    Cardinal.mk_le_of_injective (f := fun a => (⟨f a, hfP ⟨a, rfl⟩⟩ : P))
      (fun a b h => hfi (by simpa using h))
  have h2 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
    simp
  rwa [h2] at h1

lemma exists_fresh (P : Set ℝ) (hP : Perfect P) (hne : P.Nonempty) (S : Set ℝ)
    (hS : Cardinal.mk S < Cardinal.continuum) : ∃ x ∈ P, x ∉ S := by
  by_contra hcon
  push Not at hcon
  have hsub : P ⊆ S := hcon
  have := Cardinal.mk_le_mk_of_subset hsub
  have h3 := card_perfect_ge P hP hne
  exact absurd (lt_of_le_of_lt (h3.trans this) hS) (lt_irrefl _)

lemma exists_inj_seq (P : (Cardinal.continuum.{0}).ord.ToType → Set ℝ)
    (hP : ∀ k, Perfect (P k) ∧ (P k).Nonempty) :
    ∃ x : (Cardinal.continuum.{0}).ord.ToType → ℝ, (∀ k, x k ∈ P k) ∧ Function.Injective x := by
  classical
  let κ := (Cardinal.continuum.{0}).ord.ToType
  let step : ∀ k : κ, (∀ j, j < k → ℝ) → ℝ := fun k ih =>
    if h : ∃ y ∈ P k, y ∉ Set.range (fun j : Set.Iio k => ih j.1 j.2) then h.choose else 0
  let x : κ → ℝ := WellFounded.fix wellFounded_lt step
  have hx : ∀ k, x k = step k (fun j _ => x j) := fun k => WellFounded.fix_eq _ _ _
  have hfresh : ∀ k, x k ∈ P k ∧ x k ∉ Set.range (fun j : Set.Iio k => x j.1) := by
    intro k
    have hex : ∃ y ∈ P k, y ∉ Set.range (fun j : Set.Iio k => x j.1) := by
      apply exists_fresh (P k) (hP k).1 (hP k).2
      calc Cardinal.mk (Set.range (fun j : Set.Iio k => x j.1)) ≤ Cardinal.mk (Set.Iio k) :=
            Cardinal.mk_range_le
        _ < Cardinal.mk κ := Cardinal.mk_Iio_lt k (by simp)
        _ = Cardinal.continuum := Cardinal.mk_ord_toType _
    have h2 := hx k
    simp only [step] at h2
    rw [dif_pos hex] at h2
    rw [h2]
    exact hex.choose_spec
  refine ⟨x, fun k => (hfresh k).1, ?_⟩
  intro j k hjk
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hfresh k).2 ⟨⟨j, h⟩, hjk⟩
  · exact (hfresh j).2 ⟨⟨k, h⟩, hjk.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_424382.main := by
  classical
  intro K _ _ hKu F hF
  by_cases hFe : F = ∅
  · exact ⟨fun _ => 0, fun f hf => by simp [hFe] at hf⟩
  obtain ⟨a, ha⟩ : ∃ a, a ∉ K := by
    by_contra h
    push Not at h
    exact hKu (Set.eq_univ_of_forall h)
  let ι := {p : Set ℝ × (ℝ → ℝ) // Perfect p.1 ∧ p.1.Nonempty ∧ p.2 ∈ F}
  have hιne : Nonempty ι := by
    obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr hFe
    exact ⟨⟨(Set.univ, f), PerfectSpace.univ_perfect ℝ, Set.univ_nonempty, hf⟩⟩
  have hιcard : Cardinal.mk ι ≤ Cardinal.continuum := by
    let ψ : ι → {C : Set ℝ // IsClosed C} × F :=
      fun p => (⟨p.1.1, p.2.1.1⟩, ⟨p.1.2, p.2.2.2⟩)
    have hψ : Function.Injective ψ := by
      intro p q h
      apply Subtype.ext
      have h1 := congrArg (fun z => z.1.1) h
      have h2 := congrArg (fun z => z.2.1) h
      exact Prod.ext h1 h2
    calc Cardinal.mk ι ≤ Cardinal.mk ({C : Set ℝ // IsClosed C} × F) := Cardinal.mk_le_of_injective hψ
      _ = Cardinal.mk {C : Set ℝ // IsClosed C} * Cardinal.mk F := by rw [Cardinal.mk_prod]; simp
      _ ≤ Cardinal.continuum * Cardinal.continuum := mul_le_mul' card_closed_le hF
      _ = Cardinal.continuum := Cardinal.mul_eq_self Cardinal.aleph0_le_continuum
  let κ := (Cardinal.continuum.{0}).ord.ToType
  have hκ : Cardinal.mk κ = Cardinal.continuum := Cardinal.mk_ord_toType _
  obtain ⟨e⟩ : Nonempty (ι ↪ κ) := by
    rw [← Cardinal.le_def, hκ]; exact hιcard
  let σ : κ → ι := Function.invFun e
  have hσ : Function.Surjective σ := Function.invFun_surjective e.injective
  have hPσ : ∀ k, Perfect (σ k).1.1 ∧ (σ k).1.1.Nonempty := fun k => ⟨(σ k).2.1, (σ k).2.2.1⟩
  obtain ⟨x, hxP, hxi⟩ := exists_inj_seq (fun k => (σ k).1.1) hPσ
  let g : ℝ → ℝ := fun y =>
    if h : ∃ k, x k = y then a - (σ h.choose).1.2 y else 0
  refine ⟨g, ?_⟩
  intro f hf P hP hPne hsub
  obtain ⟨k, hk⟩ := hσ ⟨(P, f), hP, hPne, hf⟩
  have hk1 : (σ k).1.1 = P := by rw [hk]
  have hk2 : (σ k).1.2 = f := by rw [hk]
  have hmem : x k ∈ P := hk1 ▸ hxP k
  have hex : ∃ k', x k' = x k := ⟨k, rfl⟩
  have hck : hex.choose = k := hxi hex.choose_spec
  have hg : g (x k) = a - f (x k) := by
    simp only [g]
    rw [dif_pos hex]
    rw [hck, hk2]
  have := hsub ⟨x k, hmem, rfl⟩
  simp only [hg] at this
  apply ha
  simpa using this
