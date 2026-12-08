import OMAStatements.S_mo_416850

open OMA.S_mo_416850

abbrev XsA := Option (Set ℕ)

lemma card_countable_le (C : Set (Set ℕ)) (hC : C.Countable) :
    Cardinal.mk C ≤ Cardinal.aleph 1 :=
  le_trans (Cardinal.mk_le_aleph0_iff.2 hC.to_subtype) (Cardinal.aleph0_le_aleph 1)

instance topXsA : TopologicalSpace XsA where
  IsOpen U := none ∈ U → Cardinal.mk {s : Set ℕ | some s ∉ U} ≤ Cardinal.aleph 1
  isOpen_univ := by
    intro _
    have : {s : Set ℕ | some s ∉ (Set.univ : Set XsA)} = ∅ := by
      ext s; simp
    rw [this]
    simp
  isOpen_inter := by
    intro U V hU hV h
    have hU' := hU h.1
    have hV' := hV h.2
    have hsub : {s : Set ℕ | some s ∉ U ∩ V} ⊆ {s : Set ℕ | some s ∉ U} ∪ {s : Set ℕ | some s ∉ V} := by
      intro s hs
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, not_and_or] at hs
      exact hs
    refine le_trans (Cardinal.mk_le_mk_of_subset hsub) (le_trans (Cardinal.mk_union_le _ _) ?_)
    calc _ ≤ Cardinal.aleph 1 + Cardinal.aleph 1 := add_le_add hU' hV'
      _ = Cardinal.aleph 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨U, hUS, hnU⟩ := Set.mem_sUnion.1 h
    refine le_trans (Cardinal.mk_le_mk_of_subset ?_) (hS U hUS hnU)
    intro s hs
    simp only [Set.mem_ofPred_eq, Set.mem_sUnion, not_exists, not_and] at hs ⊢
    exact hs U hUS

lemma isOpen_iff_XsA (U : Set XsA) :
    IsOpen U ↔ (none ∈ U → Cardinal.mk {s : Set ℕ | some s ∉ U} ≤ Cardinal.aleph 1) := Iff.rfl

lemma isOpen_singleton_some (s : Set ℕ) : IsOpen ({some s} : Set XsA) := by
  rw [isOpen_iff_XsA]
  intro h
  simp at h

lemma some_mem_closure (s : Set ℕ) (A : Set XsA) (h : some s ∈ closure A) : some s ∈ A := by
  rw [mem_closure_iff] at h
  obtain ⟨x, hx1, hx2⟩ := h {some s} (isOpen_singleton_some s) rfl
  rw [Set.mem_singleton_iff.1 hx1] at hx2
  exact hx2

lemma none_mem_closure_iff (A : Set XsA) :
    none ∈ closure A ↔ none ∈ A ∨ Cardinal.aleph 1 < Cardinal.mk {s : Set ℕ | some s ∈ A} := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨hn, hc⟩ := hcon
    rw [mem_closure_iff] at h
    have hopen : IsOpen Aᶜ := by
      rw [isOpen_iff_XsA]
      intro _
      have : {s : Set ℕ | some s ∉ Aᶜ} = {s : Set ℕ | some s ∈ A} := by
        ext s; simp
      rw [this]
      exact hc
    obtain ⟨x, hx1, hx2⟩ := h Aᶜ hopen hn
    exact hx1 hx2
  · intro h
    rw [mem_closure_iff]
    intro o ho hno
    rcases h with h | h
    · exact ⟨none, hno, h⟩
    · have h1 := ho hno
      have : ¬ ({s : Set ℕ | some s ∈ A} ⊆ {s : Set ℕ | some s ∉ o}) := by
        intro hsub
        have := Cardinal.mk_le_mk_of_subset hsub
        exact absurd (lt_of_lt_of_le h (le_trans this h1)) (lt_irrefl _)
      rw [Set.not_subset] at this
      obtain ⟨s, hsA, hso⟩ := this
      simp only [Set.mem_ofPred_eq, not_not] at hsA hso
      exact ⟨some s, hso, hsA⟩

lemma t2_XsA : T2Space XsA := by
  refine ⟨?_⟩
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hxy
    | some t =>
      refine ⟨({some t} : Set XsA)ᶜ, {some t}, ?_, isOpen_singleton_some t, ?_, rfl, ?_⟩
      · rw [isOpen_iff_XsA]
        intro _
        refine le_trans (Cardinal.mk_le_mk_of_subset (t := ({t} : Set (Set ℕ))) ?_) ?_
        · intro s hs
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not, Set.mem_singleton_iff] at hs ⊢
          exact Option.some_injective _ hs
        · exact card_countable_le _ (Set.countable_singleton t)
      · simp
      · exact disjoint_compl_left
  | some s =>
    cases y with
    | none =>
      refine ⟨{some s}, ({some s} : Set XsA)ᶜ, isOpen_singleton_some s, ?_, rfl, ?_, ?_⟩
      · rw [isOpen_iff_XsA]
        intro _
        refine le_trans (Cardinal.mk_le_mk_of_subset (t := ({s} : Set (Set ℕ))) ?_) ?_
        · intro u hu
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not, Set.mem_singleton_iff] at hu ⊢
          exact Option.some_injective _ hu
        · exact card_countable_le _ (Set.countable_singleton s)
      · simp
      · exact disjoint_compl_right
    | some t =>
      refine ⟨{some s}, {some t}, isOpen_singleton_some s, isOpen_singleton_some t, rfl, rfl, ?_⟩
      rw [Set.disjoint_singleton]
      exact hxy

theorem OMA.solution : type_of% @OMA.S_mo_416850.main := by
  refine ⟨XsA, topXsA, t2_XsA, ?_, ?_⟩
  · intro hCH A x hx
    cases x with
    | some s => exact ⟨{some s}, by simpa using some_mem_closure s A hx, Set.countable_singleton _,
        subset_closure rfl⟩
    | none =>
      rcases (none_mem_closure_iff A).1 hx with h | h
      · exact ⟨{none}, by simpa using h, Set.countable_singleton _, subset_closure rfl⟩
      · exfalso
        have h2 : Cardinal.mk {s : Set ℕ | some s ∈ A} ≤ Cardinal.continuum := by
          refine le_trans (Cardinal.mk_set_le _) ?_
          rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]
        rw [hCH] at h2
        exact absurd h (not_lt_of_ge h2)
  · intro hne hct
    obtain ⟨B, hBA, hBc, hB⟩ := hct (Set.range some) none (by
      rw [none_mem_closure_iff]
      right
      have : {s : Set ℕ | some s ∈ Set.range (some : Set ℕ → XsA)} = Set.univ := by
        ext s; simp
      rw [this, Cardinal.mk_univ, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]
      exact lt_of_le_of_ne Cardinal.aleph_one_le_continuum (Ne.symm hne))
    rcases (none_mem_closure_iff B).1 hB with h | h
    · obtain ⟨s, hs⟩ := hBA h
      exact Option.some_ne_none _ hs
    · have hc : ({s : Set ℕ | some s ∈ B}).Countable := hBc.preimage (Option.some_injective _)
      exact absurd (card_countable_le _ hc) (not_le_of_gt h)
