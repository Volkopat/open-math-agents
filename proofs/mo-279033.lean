import OMAStatements.S_mo_279033

open OMA.S_mo_279033

lemma mo279033_prod {H : Type} [CommMonoid H] (f : H → H) (hf : ∀ a, Associated a (f a))
    (s : Multiset H) : ∃ u : Hˣ, s.prod = (s.map f).prod * u := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons a s ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := hf a
    have h1 : a = f a * ((v⁻¹ : Hˣ) : H) := by
      rw [← hv]
      calc a = a * ((v * v⁻¹ : Hˣ) : H) := by simp
        _ = a * v * ((v⁻¹ : Hˣ) : H) := by rw [Units.val_mul, mul_assoc]
    refine ⟨u * v⁻¹, ?_⟩
    simp only [Multiset.prod_cons, Multiset.map_cons, Units.val_mul]
    calc a * s.prod = (f a * ((v⁻¹ : Hˣ) : H)) * s.prod := by rw [← h1]
      _ = _ := by rw [hu]; ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_279033.main := by
  intro H _ hat hfin hcan x hx
  classical
  obtain ⟨g, hg⟩ : ∃ g : Associates H → H, ∀ c, Associates.mk (g c) = c :=
    ⟨fun c => Classical.choose (Associates.mk_surjective c),
      fun c => Classical.choose_spec (Associates.mk_surjective c)⟩
  obtain ⟨f, hfd⟩ : ∃ f : H → H, ∀ a, f a = g (Associates.mk a) := ⟨_, fun _ => rfl⟩
  have hf : ∀ a, Associated a (f a) := fun a => by
    rw [← Associates.mk_eq_mk_iff_associated, hfd, hg]
  have hfirr : ∀ a, Irreducible a → Irreducible (f a) := fun a ha =>
    (Associated.irreducible_iff (hf a)).mp ha
  have hRs : (f '' {a : H | Irreducible a}).Finite := by
    refine (hfin.image g).subset ?_
    rintro r ⟨a, ha, rfl⟩
    exact ⟨Associates.mk a, ⟨a, ha, rfl⟩, (hfd a).symm⟩
  obtain ⟨s0, hs0, hs0p⟩ := hat x hx
  refine ⟨?_, ⟨_, s0, hs0, hs0p, rfl⟩⟩
  by_contra hinf
  set L := {k : ℕ | ∃ s : Multiset H, (∀ a ∈ s, Irreducible a) ∧ s.prod = x ∧
        Multiset.card s = k} with hL
  have hLinf : L.Infinite := hinf
  have hex : ∀ n : ℕ, ∃ s : Multiset H, (∀ a ∈ s, Irreducible a) ∧ s.prod = x ∧
      Multiset.card s = (hLinf.natEmbedding L n : ℕ) := fun n => (hLinf.natEmbedding L n).2
  choose S hS1 hS2 hS3 using hex
  have : Finite (f '' {a : H | Irreducible a}) := hRs.to_subtype
  let F : ℕ → ((f '' {a : H | Irreducible a}) → ℕ) :=
    fun n r => ((S n).map f).count r.1
  obtain ⟨m, n, hmn, hle⟩ :=
    (Set.isPWO_of_wellQuasiOrderedLE (Set.range F)).exists_lt (f := F) (fun n => ⟨n, rfl⟩)
  have hsub : (S m).map f ≤ (S n).map f := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ f '' {a : H | Irreducible a}
    · exact hle ⟨a, ha⟩
    · have h0 : a ∉ (S m).map f := by
        intro h
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp h
        exact ha ⟨b, hS1 m b hb, rfl⟩
      rw [Multiset.count_eq_zero_of_notMem h0]
      exact Nat.zero_le _
  obtain ⟨D, hD⟩ := Multiset.le_iff_exists_add.mp hsub
  obtain ⟨u, hu⟩ := mo279033_prod f hf (S m)
  obtain ⟨u', hu'⟩ := mo279033_prod f hf (S n)
  have hDne : D ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hD
    have hc := congrArg Multiset.card hD
    rw [Multiset.card_map, Multiset.card_map, hS3, hS3] at hc
    have hmn' : m = n := (hLinf.natEmbedding L).injective (Subtype.ext hc.symm)
    omega
  have hDirr : ∀ d ∈ D, Irreducible d := by
    intro d hd
    have : d ∈ (S n).map f := by rw [hD]; exact Multiset.mem_add.mpr (Or.inr hd)
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp this
    exact hfirr b (hS1 n b hb)
  have hx1 : x = ((S m).map f).prod * (u : H) := by rw [← hS2 m, hu]
  have hx2 : x = ((S m).map f).prod * D.prod * (u' : H) := by
    rw [← hS2 n, hu', hD, Multiset.prod_add]
  have e : (u : H) * ((u⁻¹ : Hˣ) : H) = 1 := by simp
  have hw : x * (D.prod * ((u' * u⁻¹ : Hˣ) : H)) = x := by
    calc x * (D.prod * ((u' * u⁻¹ : Hˣ) : H))
        = (((S m).map f).prod * (u : H)) * (D.prod * ((u' * u⁻¹ : Hˣ) : H)) := by rw [← hx1]
      _ = ((S m).map f).prod * D.prod * (u' : H) * ((u : H) * ((u⁻¹ : Hˣ) : H)) := by
          simp only [Units.val_mul]; ac_rfl
      _ = x := by rw [e, mul_one, ← hx2]
  have hunit := hcan x _ hw
  have hDu : IsUnit D.prod := isUnit_of_mul_isUnit_left hunit
  obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hDne
  exact (hDirr d hd).not_isUnit (isUnit_of_dvd_unit (Multiset.dvd_prod hd) hDu)
