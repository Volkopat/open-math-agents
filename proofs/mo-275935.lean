import OMAStatements.S_mo_275935

open OMA.S_mo_275935 MeasureTheory Filter Topology

namespace Aux275935

noncomputable def ind {n : ℕ} (F : Finset (Sym2 (Fin n))) (ω : Sym2 (Fin n) → Bool) : ℝ :=
  if ∀ e ∈ F, ω e = true then 1 else 0

lemma bern_true (p : ℝ) : bern p {true} = ENNReal.ofReal p := by
  simp [bern]

lemma bern_univ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : bern p Set.univ = 1 := by
  simp only [bern, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  simp

lemma bern_prob (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (bern p) :=
  ⟨bern_univ p hp0 hp1⟩

lemma gnp_prob {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (gnp n p) := by
  have := bern_prob p hp0 hp1
  unfold gnp
  infer_instance

lemma gnp_event {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset (Sym2 (Fin n))) :
    gnp n p {ω | ∀ e ∈ F, ω e = true} = ENNReal.ofReal p ^ F.card := by
  have := bern_prob p hp0 hp1
  have h : {ω : Sym2 (Fin n) → Bool | ∀ e ∈ F, ω e = true} =
      Set.pi Set.univ (fun e => if e ∈ F then ({true} : Set Bool) else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hω e
      by_cases he : e ∈ F
      · simp [he, hω e he]
      · simp [he]
    · intro hω e he
      have := hω e
      simpa [he] using this
  rw [h, gnp, Measure.pi_pi]
  have h2 : ∀ e : Sym2 (Fin n), bern p (if e ∈ F then ({true} : Set Bool) else Set.univ) =
      if e ∈ F then ENNReal.ofReal p else 1 := by
    intro e
    by_cases he : e ∈ F
    · rw [if_pos he, if_pos he]
      exact bern_true p
    · rw [if_neg he, if_neg he]
      exact bern_univ p hp0 hp1
  simp only [h2]
  rw [Finset.prod_ite_mem]
  simp

lemma integral_ind {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset (Sym2 (Fin n))) :
    ∫ ω, ind F ω ∂(gnp n p) = p ^ F.card := by
  have := gnp_prob (n := n) p hp0 hp1
  have h : (fun ω => ind F ω) =
      Set.indicator {ω : Sym2 (Fin n) → Bool | ∀ e ∈ F, ω e = true} (fun _ => (1 : ℝ)) := by
    ext ω
    simp [ind, Set.indicator]
  rw [h, integral_indicator MeasurableSet.of_discrete, setIntegral_const]
  simp only [measureReal_def, gnp_event p hp0 hp1, smul_eq_mul, mul_one]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hp0]

lemma ind_mul {n : ℕ} (F G : Finset (Sym2 (Fin n))) (ω : Sym2 (Fin n) → Bool) :
    ind F ω * ind G ω = ind (F ∪ G) ω := by
  have key : (∀ e ∈ F ∪ G, ω e = true) ↔ (∀ e ∈ F, ω e = true) ∧ (∀ e ∈ G, ω e = true) := by
    simp [Finset.mem_union, or_imp, forall_and]
  unfold ind
  by_cases h1 : ∀ e ∈ F, ω e = true
  · by_cases h2 : ∀ e ∈ G, ω e = true
    · rw [if_pos h1, if_pos h2, if_pos (key.2 ⟨h1, h2⟩)]
      norm_num
    · rw [if_neg h2, if_neg (fun h => h2 (key.1 h).2)]
      norm_num
  · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
    norm_num

noncomputable def edges {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  S.sym2.filter (fun e => ¬ e.IsDiag)

lemma mk_mem_edges {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    s(a, b) ∈ edges S ↔ a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  simp [edges, Finset.mem_sym2_iff, and_assoc]

lemma ind_clique {n : ℕ} (S : Finset (Fin n)) (ω : Sym2 (Fin n) → Bool) :
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ω s(a, b) = true) ↔ ∀ e ∈ edges S, ω e = true := by
  constructor
  · intro h e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mk_mem_edges] at he
      exact h a he.1 b he.2.1 he.2.2
  · intro h a ha b hb hab
    exact h _ ((mk_mem_edges S a b).2 ⟨ha, hb, hab⟩)

lemma card_edges {n : ℕ} (S : Finset (Fin n)) : (edges S).card = S.card.choose 2 := by
  have h1 : S.sym2.filter (fun e => e.IsDiag) = S.image (fun a => s(a, a)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mk_isDiag_iff, Finset.mem_image,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk]
      constructor
      · rintro ⟨⟨ha, hb⟩, rfl⟩
        exact ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩
      · rintro ⟨x, hx, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> exact ⟨⟨hx, hx⟩, rfl⟩
  have h2 : (S.image (fun a => s(a, a))).card = S.card :=
    Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)
  have h3 := Finset.card_filter_add_card_filter_not (s := S.sym2) (fun e => e.IsDiag)
  rw [h1, h2, Finset.card_sym2] at h3
  unfold edges
  have h4 : (S.card + 1).choose 2 = S.card + S.card.choose 2 := by
    rw [Nat.choose_succ_succ]
    simp
  omega

abbrev sets (n r : ℕ) : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard r

noncomputable def Xc {n : ℕ} (r : ℕ) (ω : Sym2 (Fin n) → Bool) : ℝ :=
  ∑ S ∈ sets n r, ind (edges S) ω

lemma cliqueCount_eq {n : ℕ} (r : ℕ) (ω : Sym2 (Fin n) → Bool) :
    (cliqueCount n r ω : ℝ) = Xc r ω := by
  unfold cliqueCount Xc
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro S _
  unfold ind
  by_cases h : ∀ e ∈ edges S, ω e = true
  · rw [if_pos h, if_pos ((ind_clique S ω).2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((ind_clique S ω).1 h'))]

lemma integral_Xc {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    ∫ ω, Xc r ω ∂(gnp n p) = (n.choose r : ℝ) * p ^ (r.choose 2) := by
  have := gnp_prob (n := n) p hp0 hp1
  unfold Xc
  rw [integral_finsetSum _ (fun S _ => Integrable.of_finite)]
  have h : ∀ S ∈ sets n r, ∫ ω, ind (edges S) ω ∂(gnp n p) = p ^ (r.choose 2) := by
    intro S hS
    rw [integral_ind p hp0 hp1, card_edges, (Finset.mem_powersetCard.1 hS).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  simp

lemma integral_Xc_sq {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    ∫ ω, (Xc r ω) ^ 2 ∂(gnp n p) =
      ∑ S ∈ sets n r, ∑ T ∈ sets n r, p ^ (edges S ∪ edges T).card := by
  have := gnp_prob (n := n) p hp0 hp1
  have h : ∀ ω, (Xc r ω) ^ 2 = ∑ S ∈ sets n r, ∑ T ∈ sets n r, ind (edges S ∪ edges T) ω := by
    intro ω
    unfold Xc
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro T _
    exact ind_mul _ _ _
  simp_rw [h]
  rw [integral_finsetSum _ (fun S _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro S _
  rw [integral_finsetSum _ (fun T _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro T _
  exact integral_ind p hp0 hp1 _

lemma edges_disjoint {n : ℕ} (S T : Finset (Fin n)) (h : (S ∩ T).card < 2) :
    Disjoint (edges S) (edges T) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | _ a b =>
    rw [mk_mem_edges] at he1 he2
    have hsub : ({a, b} : Finset (Fin n)) ⊆ S ∩ T := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_inter]
      rcases hx with rfl | rfl
      · exact ⟨he1.1, he2.1⟩
      · exact ⟨he1.2.1, he2.2.1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair he1.2.2] at this
    omega

lemma pair_term {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) (S T : Finset (Fin n))
    (hS : S ∈ sets n r) (hT : T ∈ sets n r) :
    p ^ (edges S ∪ edges T).card - p ^ (2 * r.choose 2) ≤
      if 2 ≤ (S ∩ T).card then 1 else 0 := by
  by_cases h : 2 ≤ (S ∩ T).card
  · rw [if_pos h]
    have h1 : p ^ (edges S ∪ edges T).card ≤ 1 := pow_le_one₀ hp0 hp1
    have h2 : 0 ≤ p ^ (2 * r.choose 2) := pow_nonneg hp0 _
    linarith
  · rw [if_neg h]
    have hd := edges_disjoint S T (by omega)
    rw [Finset.card_union_of_disjoint hd, card_edges, card_edges,
      (Finset.mem_powersetCard.1 hS).2, (Finset.mem_powersetCard.1 hT).2, two_mul]
    simp

lemma variance_le {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    ProbabilityTheory.variance (Xc r) (gnp n p) ≤
      (((sets n r ×ˢ sets n r).filter (fun x => 2 ≤ (x.1 ∩ x.2).card)).card : ℝ) := by
  have := gnp_prob (n := n) p hp0 hp1
  rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete]
  have e1 : ∫ ω, (Xc r ^ 2) ω ∂(gnp n p) = ∫ ω, (Xc r ω) ^ 2 ∂(gnp n p) := rfl
  rw [e1, integral_Xc_sq p hp0 hp1, integral_Xc p hp0 hp1, mul_pow, ← pow_mul]
  have e3 : ((n.choose r : ℝ)) ^ 2 * p ^ (r.choose 2 * 2) =
      ∑ S ∈ sets n r, ∑ T ∈ sets n r, p ^ (2 * r.choose 2) := by
    rw [Finset.sum_const, Finset.sum_const, Finset.card_powersetCard]
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm (r.choose 2) 2]
    ring
  rw [e3, ← Finset.sum_sub_distrib]
  have e4 : (((sets n r ×ˢ sets n r).filter (fun x => 2 ≤ (x.1 ∩ x.2).card)).card : ℝ) =
      ∑ S ∈ sets n r, ∑ T ∈ sets n r, (if 2 ≤ (S ∩ T).card then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, ← Finset.sum_product']
    push_cast
    rfl
  rw [e4]
  apply Finset.sum_le_sum
  intro S hS
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro T hT
  exact pair_term p hp0 hp1 r S T hS hT

lemma card_sup {n r : ℕ} (hr : 2 ≤ r) (a b : Fin n) (hab : a ≠ b) :
    ((sets n r).filter (fun S => a ∈ S ∧ b ∈ S)).card ≤ (n - 2).choose (r - 2) := by
  have hb : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
    Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
  have hcard : ((((Finset.univ : Finset (Fin n)).erase a).erase b).powersetCard (r - 2)).card =
      (n - 2).choose (r - 2) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hb,
      Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp only [Finset.card_univ, Fintype.card_fin]
    congr 1
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun S => (S.erase a).erase b)
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard, Finset.mem_coe] at hS ⊢
    obtain ⟨⟨_, hcS⟩, haS, hbS⟩ := hS
    refine ⟨Finset.erase_subset_erase b (Finset.erase_subset_erase a (Finset.subset_univ S)), ?_⟩
    have hb' : b ∈ S.erase a := Finset.mem_erase.2 ⟨hab.symm, hbS⟩
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem haS, hcS]
    omega
  · intro S hS T hT h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS hT
    have h' : (S.erase a).erase b = (T.erase a).erase b := h
    ext x
    by_cases hxa : x = a
    · subst hxa; exact ⟨fun _ => hT.2.1, fun _ => hS.2.1⟩
    · by_cases hxb : x = b
      · subst hxb; exact ⟨fun _ => hT.2.2, fun _ => hS.2.2⟩
      · have := congrArg (fun U => x ∈ U) h'
        simp only [Finset.mem_erase, eq_iff_iff] at this
        constructor
        · intro hx
          exact (this.1 ⟨hxb, hxa, hx⟩).2.2
        · intro hx
          exact (this.2 ⟨hxb, hxa, hx⟩).2.2

lemma card_pairs_le {n r : ℕ} (hr : 2 ≤ r) :
    ((sets n r ×ˢ sets n r).filter (fun x => 2 ≤ (x.1 ∩ x.2).card)).card ≤
      n * (n - 1) * ((n - 2).choose (r - 2)) ^ 2 := by
  have hsub : (sets n r ×ˢ sets n r).filter (fun x => 2 ≤ (x.1 ∩ x.2).card) ⊆
      (Finset.univ : Finset (Fin n)).offDiag.biUnion (fun ab =>
        ((sets n r).filter (fun S => ab.1 ∈ S ∧ ab.2 ∈ S)) ×ˢ
          ((sets n r).filter (fun S => ab.1 ∈ S ∧ ab.2 ∈ S))) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨hS, hT⟩, h2⟩ := hx
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
    rw [Finset.mem_inter] at ha hb
    rw [Finset.mem_biUnion]
    refine ⟨(a, b), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩, ?_⟩
    simp only [Finset.mem_product, Finset.mem_filter]
    exact ⟨⟨hS, ha.1, hb.1⟩, ⟨hT, ha.2, hb.2⟩⟩
  calc ((sets n r ×ˢ sets n r).filter (fun x => 2 ≤ (x.1 ∩ x.2).card)).card
      ≤ ((Finset.univ : Finset (Fin n)).offDiag.biUnion (fun ab =>
        ((sets n r).filter (fun S => ab.1 ∈ S ∧ ab.2 ∈ S)) ×ˢ
          ((sets n r).filter (fun S => ab.1 ∈ S ∧ ab.2 ∈ S)))).card := Finset.card_le_card hsub
    _ ≤ ∑ ab ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (((sets n r).filter (fun S => ab.1 ∈ S ∧ ab.2 ∈ S)) ×ˢ
          ((sets n r).filter (fun S => ab.1 ∈ S ∧ ab.2 ∈ S))).card := Finset.card_biUnion_le
    _ ≤ ∑ ab ∈ (Finset.univ : Finset (Fin n)).offDiag, ((n - 2).choose (r - 2)) ^ 2 := by
        apply Finset.sum_le_sum
        intro ab hab
        rw [Finset.card_product, pow_two]
        have := card_sup hr ab.1 ab.2 (Finset.mem_offDiag.1 hab).2.2
        exact Nat.mul_le_mul this this
    _ = n * (n - 1) * ((n - 2).choose (r - 2)) ^ 2 := by
        rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Nat.mul_sub_one]

lemma choose_identity (n r : ℕ) (hr : 2 ≤ r) (hn : r ≤ n) :
    r * (r - 1) * n.choose r = n * (n - 1) * (n - 2).choose (r - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq (m + 1) (k + 1)
  have h2 := Nat.add_one_mul_choose_eq m k
  have e1 := congrArg (fun x => (m + 2) * x) h2
  have e2 := congrArg (fun x => (k + 1) * x) h1
  simp only [Nat.add_sub_cancel, Nat.add_one_sub_one]
  nlinarith [e1, e2]

lemma part1 {n r : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : r ≤ n) :
    ∫ ω, cliqueDensity n r ω ∂(gnp n p) = p ^ (r.choose 2) := by
  have hN : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have h : ∀ ω, cliqueDensity n r ω = Xc r ω / (n.choose r : ℝ) := by
    intro ω
    unfold cliqueDensity
    rw [cliqueCount_eq]
  simp_rw [h]
  rw [integral_div, integral_Xc p hp0 hp1]
  field_simp

lemma part2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => gnp n p {ω | ε ≤ |cliqueDensity n r ω - p ^ (r.choose 2)|})
      atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((r : ℝ) * ((r : ℝ) - 1)) ^ 2 / ε ^ 2 := ⟨_, rfl⟩
  have hKn : Tendsto (fun n : ℕ => ENNReal.ofReal (K / n)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat K)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKn
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  have hn2 : 2 ≤ n := le_trans hr hn
  have hprob := gnp_prob (n := n) p hp0 hp1
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (n.choose r : ℝ) := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hNdef]; exact_mod_cast Nat.choose_pos hn
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((n - 2).choose (r - 2) : ℝ) := ⟨_, rfl⟩
  have hset : {ω | ε ≤ |cliqueDensity n r ω - p ^ (r.choose 2)|} =
      {ω | ε * N ≤ |Xc r ω - ∫ ω, Xc r ω ∂(gnp n p)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [integral_Xc p hp0 hp1, ← hNdef]
    have h : cliqueDensity n r ω - p ^ (r.choose 2) =
        (Xc r ω - N * p ^ (r.choose 2)) / N := by
      unfold cliqueDensity
      rw [cliqueCount_eq, ← hNdef]
      field_simp
    rw [h, abs_div, abs_of_pos hNpos, le_div_iff₀ hNpos, mul_comm]
  rw [hset]
  refine (ProbabilityTheory.meas_ge_le_variance_div_sq MemLp.of_discrete
    (by positivity : 0 < ε * N)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hvar := variance_le (n := n) p hp0 hp1 r
  have hcard : ((((sets n r ×ˢ sets n r).filter (fun x => 2 ≤ (x.1 ∩ x.2).card)).card : ℕ) : ℝ) ≤
      (n : ℝ) * ((n : ℝ) - 1) * D ^ 2 := by
    have h1 := card_pairs_le (n := n) hr
    have h2 : ((((sets n r ×ˢ sets n r).filter (fun x => 2 ≤ (x.1 ∩ x.2).card)).card : ℕ) : ℝ) ≤
        ((n * (n - 1) * ((n - 2).choose (r - 2)) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n)] at h2
    rw [hD]
    simpa using h2
  have hid : (r : ℝ) * ((r : ℝ) - 1) * N = (n : ℝ) * ((n : ℝ) - 1) * D := by
    have h1 := choose_identity n r hr hn
    have h2 : ((r * (r - 1) * n.choose r : ℕ) : ℝ) =
        ((n * (n - 1) * (n - 2).choose (r - 2) : ℕ) : ℝ) := by rw [h1]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ n)] at h2
    rw [hNdef, hD]
    simpa using h2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hc : 0 < (n : ℝ) * ((n : ℝ) - 1) := by positivity
  have hDe : D = (r : ℝ) * ((r : ℝ) - 1) * N / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [eq_div_iff hc.ne', hid]
    ring
  calc ProbabilityTheory.variance (Xc r) (gnp n p) / (ε * N) ^ 2
      ≤ ((n : ℝ) * ((n : ℝ) - 1) * D ^ 2) / (ε * N) ^ 2 := by
        gcongr
        exact hvar.trans hcard
    _ = ((r : ℝ) * ((r : ℝ) - 1)) ^ 2 / ε ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        rw [hDe]
        field_simp
    _ ≤ ((r : ℝ) * ((r : ℝ) - 1)) ^ 2 / ε ^ 2 / (n : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) hnpos
        nlinarith
    _ = K / n := by rw [hK]

end Aux275935

theorem OMA.solution : type_of% @OMA.S_mo_275935.main := by
  intro p hp0 hp1 r hr
  exact ⟨fun _ hn => Aux275935.part1 p hp0 hp1 hn, fun ε hε => Aux275935.part2 p hp0 hp1 r hr ε hε⟩
