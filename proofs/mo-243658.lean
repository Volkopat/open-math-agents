import OMAStatements.S_mo_243658

open OMA.S_mo_243658

lemma mo243658_list_bound {G : Type} [Group G] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (l : List G) :
    ‖π l.prod v - v‖ ≤ (l.map fun x => ‖π x v - v‖).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 : π (x * l.prod) v - v = π x (π l.prod v - v) + (π x v - v) := by
      rw [map_mul, map_sub]
      simp
    rw [List.prod_cons, h1, List.map_cons, List.sum_cons]
    calc ‖π x (π l.prod v - v) + (π x v - v)‖
        ≤ ‖π x (π l.prod v - v)‖ + ‖π x v - v‖ := norm_add_le _ _
      _ = ‖π l.prod v - v‖ + ‖π x v - v‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ _ := by linarith

lemma mo243658_avg {G : Type} [Group G] [Fintype G] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (D : ℝ)
    (hD : ∀ g : G, ‖π g v - v‖ ≤ D) :
    ∃ w : V, (∀ k : G, π k w = w) ∧ ‖v - w‖ ≤ D := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨(Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g v, ?_, ?_⟩
  · intro k
    rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ ?_
    intro g
    simp [map_mul]
  · have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have h2 : v - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g v
        = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (v - π g v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [h2, norm_smul]
    have h3 : ‖∑ g : G, (v - π g v)‖ ≤ (Fintype.card G : ℝ) * D := by
      calc ‖∑ g : G, (v - π g v)‖ ≤ ∑ g : G, ‖v - π g v‖ := norm_sum_le _ _
        _ ≤ ∑ _g : G, D := Finset.sum_le_sum fun g _ => by rw [norm_sub_rev]; exact hD g
        _ = (Fintype.card G : ℝ) * D := by simp
    have h4 : ‖((Fintype.card G : ℂ)⁻¹)‖ = ((Fintype.card G : ℝ))⁻¹ := by
      rw [norm_inv]; simp
    rw [h4]
    calc ((Fintype.card G : ℝ))⁻¹ * ‖∑ g : G, (v - π g v)‖
        ≤ ((Fintype.card G : ℝ))⁻¹ * ((Fintype.card G : ℝ) * D) :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hpos.le)
      _ = D := by field_simp

theorem OMA.solution : type_of% @OMA.S_mo_243658.main := by
  intro G _ _ n hn H S ε hε hK hprod V _ _ π v
  classical
  have : Fintype G := Fintype.ofFinite G
  -- fixed vectors for each factor
  have hw : ∀ i, ∃ w : V, (∀ h : H i, (π.comp (H i).subtype) h w = w) ∧
      ∀ δ : ℝ, (∀ s ∈ S i, ‖(π.comp (H i).subtype) s v - v‖ ≤ δ) → ε * ‖v - w‖ ≤ δ :=
    fun i => hK i V (π.comp (H i).subtype) v
  choose w hwfix hwb using hw
  set D : ℝ := ∑ i : Fin n, 2 * ‖v - w i‖ with hDdef
  have hfac : ∀ (i : Fin n) (h : H i), ‖π (h : G) v - v‖ ≤ 2 * ‖v - w i‖ := by
    intro i h
    have hf : π (h : G) (w i) = w i := hwfix i h
    have e : π (h : G) v - v = π (h : G) (v - w i) - (v - w i) := by
      rw [map_sub, hf]; abel
    rw [e]
    calc ‖π (h : G) (v - w i) - (v - w i)‖ ≤ ‖π (h : G) (v - w i)‖ + ‖v - w i‖ := norm_sub_le _ _
      _ = 2 * ‖v - w i‖ := by rw [LinearIsometryEquiv.norm_map]; ring
  have hgD : ∀ g : G, ‖π g v - v‖ ≤ D := by
    intro g
    obtain ⟨h, rfl⟩ := hprod g
    refine (mo243658_list_bound π v _).trans ?_
    rw [List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_le_sum fun i _ => hfac i (h i)
  obtain ⟨w0, hw0, hw0b⟩ := mo243658_avg π v D hgD
  refine ⟨w0, hw0, ?_⟩
  intro δ hδ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : ∀ i, ε * ‖v - w i‖ ≤ δ := by
    intro i
    apply hwb i δ
    intro s hs
    exact hδ (s : G) (Set.mem_iUnion.mpr ⟨i, s, hs, rfl⟩)
  have hεD : ε * D ≤ 2 * n * δ := by
    calc ε * D = ∑ i : Fin n, 2 * (ε * ‖v - w i‖) := by
          rw [hDdef, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ _i : Fin n, 2 * δ := Finset.sum_le_sum fun i _ => by linarith [hi i]
      _ = 2 * n * δ := by simp; ring
  have hfin : ε / (2 * n) * ‖v - w0‖ ≤ δ := by
    have h1 : ε * ‖v - w0‖ ≤ ε * D := mul_le_mul_of_nonneg_left hw0b hε.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact hfin
