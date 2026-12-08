import OMAStatements.S_mo_139549

open OMA.S_mo_139549

private lemma frontier_of_walk {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {s : Finset V} :
    ∀ {u v : V}, G.Walk u v → u ∈ s → v ∉ s →
      ∃ x, Frontier G s x := by
  intro u v w
  induction w with
  | nil =>
      intro hu hv
      exact (hv hu).elim
  | @cons u a b h p ih =>
      intro hu hb
      by_cases ha : a ∈ s
      · exact ih ha hb
      · exact ⟨a, ha, u, hu, h⟩

private lemma eq_univ_of_no_frontier {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {s : Finset V}
    (hs : s.Nonempty) (h : ∀ v, ¬ Frontier G s v) :
    s = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro v
  by_contra hv
  obtain ⟨u, hu⟩ := hs
  obtain ⟨w⟩ := hG.preconnected u v
  obtain ⟨x, hx⟩ := frontier_of_walk G w hu hv
  exact h x hx

private lemma card_add_length_of_plan {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) :
    ∀ (s : Finset V) (vs : List V), s.Nonempty → Plan G s vs →
      s.card + vs.length = Fintype.card V := by
  intro s vs
  induction vs generalizing s with
  | nil =>
      intro hs h
      have hsu : s = Finset.univ := eq_univ_of_no_frontier G hG hs h
      simp [hsu]
  | cons v vs ih =>
      intro _hs h
      have hv : Frontier G s v := h.1
      have hp : Plan G (insert v s) vs := h.2
      have hc := ih (insert v s) (by simp) hp
      simp [hv.1] at hc
      simp only [List.length_cons]
      omega

private lemma exists_plan {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∀ (n : ℕ) (s : Finset V), (Finset.univ \ s).card = n →
      ∃ vs, Plan G s vs := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro s hn
      by_cases h : ∃ v, Frontier G s v
      · obtain ⟨v, hv⟩ := h
        have hmem : v ∈ Finset.univ \ s := by
          simp [hv.1]
        have hdiff : Finset.univ \ insert v s = (Finset.univ \ s).erase v := by
          ext x
          simp
        have hlt : (Finset.univ \ insert v s).card < (Finset.univ \ s).card := by
          rw [hdiff]
          exact Finset.card_erase_lt_of_mem hmem
        have hltn : (Finset.univ \ insert v s).card < n := by
          omega
        obtain ⟨vs, hvs⟩ := ih _ hltn (insert v s) rfl
        exact ⟨v :: vs, hv, hvs⟩
      · exact ⟨[], fun v hv => h ⟨v, hv⟩⟩

private lemma sum_map_fst_div (l : List (ℚ × ℕ)) :
    (l.map (fun x => x.1 / 2)).sum = (l.map Prod.fst).sum / 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring

private lemma sum_map_law_step (l : List (ℚ × ℕ)) :
    (l.map (fun x => (x.1 / 2) * (((1 + 2 * x.2 : ℕ)) : ℚ))).sum =
      (l.map Prod.fst).sum / 2 +
        (l.map (fun x => x.1 * (x.2 : ℚ))).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      push_cast
      ring

private lemma law_probability {α : Type*} :
    ∀ (l : List α), ((law l).map Prod.fst).sum = 1 := by
  intro l
  induction l with
  | nil => simp [law]
  | cons _a l ih =>
      simp only [law, List.map_cons, List.map_map, Function.comp_def,
        List.sum_cons]
      rw [sum_map_fst_div, ih]
      norm_num

private lemma law_expectation {α : Type*} :
    ∀ (l : List α),
      ((law l).map (fun x => x.1 * (x.2 : ℚ))).sum = (l.length : ℚ) + 1 := by
  intro l
  induction l with
  | nil => simp [law]
  | cons _a l ih =>
      simp only [law, List.map_cons, List.map_map, Function.comp_def,
        List.sum_cons]
      rw [sum_map_law_step, law_probability, ih]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_139549.main := by
  intro V _ _ G hG start
  obtain ⟨ws, hws⟩ :=
    exists_plan G (Finset.univ \ {start}).card {start} rfl
  refine ⟨⟨ws, hws⟩, ?_⟩
  intro vs hvs
  refine ⟨law_probability vs, ?_⟩
  rw [law_expectation]
  have hc := card_add_length_of_plan G hG {start} vs (by simp) hvs
  simp only [Finset.card_singleton] at hc
  have hn : vs.length + 1 = Fintype.card V := by
    omega
  rw [← hn]
  simp
