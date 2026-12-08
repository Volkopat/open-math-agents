import OMAStatements.S_mo_477815

open OMA.S_mo_477815

namespace OMA.S_mo_477815.Aux

theorem gordan {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (h : ¬ ∃ y : Fin n → ℝ, ∀ i, 0 < B.mulVec y i) :
    ∃ l : Fin n → ℝ, (∀ i, 0 ≤ l i) ∧ (∃ i, l i ≠ 0) ∧ ∀ j, ∑ i, l i * B i j = 0 := by
  classical
  let S : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Ioi 0)
  have hSo : IsOpen S := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
  have hSc : Convex ℝ S := convex_pi (fun _ _ => convex_Ioi 0)
  let T : Submodule ℝ (Fin n → ℝ) := LinearMap.range (Matrix.mulVecLin B)
  have hdisj : Disjoint S (T : Set (Fin n → ℝ)) := by
    rw [Set.disjoint_left]
    rintro v hv ⟨y, rfl⟩
    exact h ⟨y, fun i => by simpa using hv i trivial⟩
  obtain ⟨f, u, hs, ht⟩ := geometric_hahn_banach_open hSc hSo T.convex hdisj
  have hu : u ≤ 0 := by
    have := ht 0 T.zero_mem
    simpa using this
  have hfT : ∀ y : Fin n → ℝ, f (B.mulVec y) = 0 := by
    intro y
    by_contra hne
    have hmem : ∀ r : ℝ, r • B.mulVec y ∈ (T : Set (Fin n → ℝ)) := by
      intro r
      exact T.smul_mem r ⟨y, rfl⟩
    have h1 := ht _ (hmem (-(|u| + 1) / f (B.mulVec y)))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
    have := neg_abs_le u
    linarith
  let g : (Fin n → ℝ) →ₗ[ℝ] ℝ := (f : (Fin n → ℝ) →L[ℝ] ℝ)
  have hg : ∀ v, f v = g v := fun v => rfl
  let ei : Fin n → (Fin n → ℝ) := fun i j => if i = j then 1 else 0
  let l : Fin n → ℝ := fun i => - g (ei i)
  have hsum : ∀ v : Fin n → ℝ, f v = - ∑ i, v i * l i := by
    intro v
    rw [hg, LinearMap.pi_apply_eq_sum_univ g v]
    simp [l, ei, Finset.sum_neg_distrib]
  have hpos : ∀ v : Fin n → ℝ, (∀ i, 0 < v i) → 0 < ∑ i, v i * l i := by
    intro v hv
    have := hs v (fun i _ => hv i)
    rw [hsum] at this
    linarith
  have hnn : ∀ i, 0 ≤ l i := by
    intro i
    by_contra hneg
    push Not at hneg
    set S0 : ℝ := ∑ j, l j with hS0
    set δ : ℝ := -l i / (2 * (|S0| + 1)) with hδ
    have hδpos : 0 < δ := by
      have : 0 < 2 * (|S0| + 1) := by positivity
      exact div_pos (by linarith) this
    have h1 := hpos (fun j => (if i = j then 1 else 0) + δ) (by
      intro j
      split_ifs <;> linarith)
    have h2 : ∑ j, ((if i = j then (1 : ℝ) else 0) + δ) * l j = l i + δ * S0 := by
      simp [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hS0]
    rw [h2] at h1
    have h3 : δ * S0 ≤ δ * |S0| := mul_le_mul_of_nonneg_left (le_abs_self S0) hδpos.le
    have h4 : δ * (2 * (|S0| + 1)) = -l i := by
      rw [hδ]; field_simp
    have h5 : 0 ≤ |S0| := abs_nonneg _
    nlinarith
  refine ⟨l, hnn, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    have := hpos (fun _ => 1) (fun _ => one_pos)
    simp [hall] at this
  · intro j
    have h1 := hfT (ei j)
    rw [hsum] at h1
    have h2 : ∀ i, B.mulVec (ei j) i = B i j := by
      intro i
      simp [Matrix.mulVec, dotProduct, ei]
    simp only [h2] at h1
    have : ∑ i, B i j * l i = 0 := by linarith
    simpa [mul_comm] using this


theorem no_circ {n : ℕ} (N : Fin n → Fin n → ℝ) (C : Fin n → ℝ) (hN : ∀ i j, 0 ≤ N i j)
    (hC : ∀ i, 0 < C i)
    (hconn : ∀ i m, Relation.ReflTransGen (fun u v => 0 < N u v) i m)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hsi : ∀ i, C i * s i < ∑ m, N m i * s m)
    (l : Fin n → ℝ) (hl0 : ∀ i, 0 ≤ l i) (hl : ∃ i, l i ≠ 0)
    (hlj : ∀ j, C j * l j = ∑ i, l i * N i j) : False := by
  obtain ⟨i0, hi0⟩ := hl
  have hi0' : 0 < l i0 := lt_of_le_of_ne (hl0 i0) (Ne.symm hi0)
  have hpos : ∀ m, 0 < l m := by
    intro m
    induction hconn i0 m with
    | refl => exact hi0'
    | @tail u v _ hstep ih =>
      have h1 : l u * N u v ≤ ∑ i, l i * N i v :=
        Finset.single_le_sum (f := fun i => l i * N i v)
          (fun i _ => mul_nonneg (hl0 i) (hN i v)) (Finset.mem_univ u)
      have h2 : 0 < l u * N u v := mul_pos ih hstep
      have h3 := hlj v
      have h4 := hC v
      by_contra hle
      push Not at hle
      nlinarith
  obtain ⟨i1, -, hi1⟩ := Finset.exists_min_image Finset.univ (fun i => l i / s i)
    ⟨i0, Finset.mem_univ _⟩
  set t : ℝ := l i1 / s i1 with ht
  have htpos : 0 < t := div_pos (hpos i1) (hs i1)
  have hle : ∀ i, t * s i ≤ l i := by
    intro i
    have := hi1 i (Finset.mem_univ i)
    rw [le_div_iff₀ (hs i)] at this
    exact this
  have heq : l i1 = t * s i1 := by
    rw [ht]; field_simp [(hs i1).ne']
  have h1 : ∑ i, (t * s i) * N i i1 ≤ ∑ i, l i * N i i1 :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hle i) (hN i i1))
  have h2 : ∑ i, (t * s i) * N i i1 = t * ∑ m, N m i1 * s m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h3 := hsi i1
  have h4 := hlj i1
  have h5 : t * (C i1 * s i1) < t * ∑ m, N m i1 * s m := mul_lt_mul_of_pos_left h3 htpos
  have h6 : C i1 * l i1 = t * (C i1 * s i1) := by rw [heq]; ring
  linarith

theorem sum_count {n : ℕ} (l : List (Fin n)) (y : Fin n → ℝ) :
    ∑ v, ((l.count v : ℕ) : ℝ) * y v = (l.map y).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have : ∀ v, (((a :: l).count v : ℕ) : ℝ) = (l.count v : ℝ) + if a = v then 1 else 0 := by
      intro v
      by_cases h : a = v
      · subst h; simp
      · simp [h]
    simp only [this, add_mul, Finset.sum_add_distrib, ih]
    simp [add_comm]

/-- One step of the monotone iteration. -/
noncomputable def step {n : ℕ} : Eqn n → ℝ → (Fin n → ℝ) → ℝ
  | .prod j k, c, x => c + x j * x k
  | .lin j, c, x => c + x j
  | .sq j, c, x => Real.sqrt (c + x j)

theorem step_mono {n : ℕ} (E : Eqn n) (c : ℝ) (x y : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hxy : ∀ j, x j ≤ y j) : step E c x ≤ step E c y := by
  cases E with
  | prod j k =>
    simp only [step]
    have := mul_le_mul (hxy j) (hxy k) (hx k) ((hx j).trans (hxy j))
    linarith
  | lin j => simp only [step]; linarith [hxy j]
  | sq j => simp only [step]; exact Real.sqrt_le_sqrt (by linarith [hxy j])

theorem step_nonneg {n : ℕ} (E : Eqn n) (c : ℝ) (hc : 0 ≤ c) (x : Fin n → ℝ)
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ step E c x := by
  cases E with
  | prod j k => simp only [step]; have := mul_nonneg (hx j) (hx k); linarith
  | lin j => simp only [step]; linarith [hx j]
  | sq j => exact Real.sqrt_nonneg _

theorem step_pos {n : ℕ} (E : Eqn n) (c : ℝ) (hc : 0 < c) :
    0 < step E c (fun _ => (0 : ℝ)) := by
  cases E with
  | prod j k => simpa [step] using hc
  | lin j => simpa [step] using hc
  | sq j => simpa [step] using hc

theorem step_le {n : ℕ} (E : Eqn n) (c : ℝ) (X : Fin n → ℝ) (xi : ℝ) (hxi : 0 < xi)
    (h : c ≤ E.val xi X) : step E c X ≤ xi := by
  cases E with
  | prod j k => simp only [step, Eqn.val] at h ⊢; linarith
  | lin j => simp only [step, Eqn.val] at h ⊢; linarith
  | sq j =>
    simp only [step, Eqn.val] at h ⊢
    exact Real.sqrt_le_iff.2 ⟨hxi.le, by linarith⟩

theorem step_tendsto {n : ℕ} (E : Eqn n) (c : ℝ) (xs : ℕ → Fin n → ℝ) (L : Fin n → ℝ)
    (hx : ∀ j, Filter.Tendsto (fun k => xs k j) Filter.atTop (nhds (L j))) :
    Filter.Tendsto (fun k => step E c (xs k)) Filter.atTop (nhds (step E c L)) := by
  cases E with
  | prod j k => exact tendsto_const_nhds.add ((hx j).mul (hx k))
  | lin j => exact tendsto_const_nhds.add (hx j)
  | sq j => exact (tendsto_const_nhds.add (hx j)).sqrt

theorem step_fix {n : ℕ} (E : Eqn n) (c : ℝ) (L : Fin n → ℝ) (Li : ℝ) (hL : ∀ j, 0 ≤ L j)
    (hc : 0 ≤ c) (h : Li = step E c L) : E.val Li L = c := by
  cases E with
  | prod j k => simp only [step, Eqn.val] at h ⊢; linarith
  | lin j => simp only [step, Eqn.val] at h ⊢; linarith
  | sq j =>
    simp only [step, Eqn.val] at h ⊢
    have h0 : 0 ≤ c + L j := by linarith [hL j]
    have : Li ^ 2 = c + L j := by rw [h]; exact Real.sq_sqrt h0
    linarith

theorem fixed_point {n : ℕ} (e : Fin n → Eqn n) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (X : Fin n → ℝ) (hX : ∀ i, 0 < X i) (hXs : ∀ i, c i ≤ (e i).val (X i) X) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (e i).val (x i) x = c i := by
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => step (e i) (c i) x
  let xs : ℕ → Fin n → ℝ := fun k => Φ^[k] (fun _ => 0)
  have hXn : ∀ j, 0 ≤ X j := fun j => (hX j).le
  have hinv : ∀ k, (∀ i, 0 ≤ xs k i) ∧ (∀ i, xs k i ≤ X i) ∧ (∀ i, xs k i ≤ xs (k + 1) i) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i => le_rfl, fun i => hXn i, fun i => ?_⟩
      show (0 : ℝ) ≤ Φ (fun _ => 0) i
      exact step_nonneg _ _ (hc i).le _ (fun _ => le_rfl)
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hs : ∀ i, xs (k + 1) i = Φ (xs k) i := fun i => by
        simp only [xs, Function.iterate_succ_apply']
      have hs2 : ∀ i, xs (k + 2) i = Φ (xs (k + 1)) i := fun i => by
        simp only [xs, Function.iterate_succ_apply']
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
      · rw [hs]; exact step_nonneg _ _ (hc i).le _ h1
      · rw [hs]
        exact (step_mono _ _ _ _ h1 h2).trans (step_le _ _ X (X i) (hX i) (hXs i))
      · rw [hs2, hs (i := i)]
        exact step_mono _ _ _ _ h1 h3
  have hmono : ∀ i, Monotone (fun k => xs k i) := fun i =>
    monotone_nat_of_le_succ (fun k => (hinv k).2.2 i)
  have hbdd : ∀ i, BddAbove (Set.range (fun k => xs k i)) := fun i =>
    ⟨X i, by rintro _ ⟨k, rfl⟩; exact (hinv k).2.1 i⟩
  let L : Fin n → ℝ := fun i => ⨆ k, xs k i
  have hlim : ∀ i, Filter.Tendsto (fun k => xs k i) Filter.atTop (nhds (L i)) :=
    fun i => tendsto_atTop_ciSup (hmono i) (hbdd i)
  have hLle : ∀ i k, xs k i ≤ L i := fun i k => le_ciSup (hbdd i) k
  have hL0 : ∀ i, 0 ≤ L i := fun i => (hinv 0).1 i |>.trans (hLle i 0)
  have hfix : ∀ i, L i = step (e i) (c i) L := by
    intro i
    have h1 : Filter.Tendsto (fun k => xs (k + 1) i) Filter.atTop (nhds (L i)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).2 (hlim i)
    have h2 : Filter.Tendsto (fun k => xs (k + 1) i) Filter.atTop (nhds (step (e i) (c i) L)) := by
      have := step_tendsto (e i) (c i) xs L hlim
      refine this.congr (fun k => ?_)
      simp only [xs, Function.iterate_succ_apply']
      rfl
    exact tendsto_nhds_unique h1 h2
  refine ⟨L, fun i => ?_, fun i => step_fix _ _ _ _ hL0 (hc i).le (hfix i)⟩
  have h1 : 0 < xs 1 i := by
    show 0 < Φ (fun _ => 0) i
    exact step_pos _ _ (hc i)
  exact lt_of_lt_of_le h1 (hLle i 1)

end OMA.S_mo_477815.Aux

theorem OMA.solution : type_of% @OMA.S_mo_477815.main := by
  intro n e a ha hne hconn hcons
  obtain ⟨s0, hs0, hs0i⟩ := hcons
  have hCpos : ∀ i, 0 < (e i).coef := by
    intro i
    cases h : e i <;> simp [Eqn.coef]
  let N : Fin n → Fin n → ℝ := fun i j => (((e i).subVars.count j : ℕ) : ℝ)
  let C : Fin n → ℝ := fun i => (e i).coef
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (if i = j then C i else 0) - N i j
  have hy : ∃ y : Fin n → ℝ, ∀ i, 0 < B.mulVec y i := by
    by_contra hno
    obtain ⟨l, hl0, hl, hlj⟩ := Aux.gordan B hno
    refine Aux.no_circ N C (fun i j => Nat.cast_nonneg _) hCpos ?_ s0 hs0 hs0i l hl0 hl ?_
    · intro i m
      refine Relation.ReflTransGen.mono (fun u v huv => ?_) i m (hconn i m)
      show 0 < (((e u).subVars.count v : ℕ) : ℝ)
      exact Nat.cast_pos.2 (List.count_pos_iff.2 huv)
    · intro j
      have h := hlj j
      simp only [B, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib] at h
      have h2 : ∑ i, l i * (if i = j then C i else 0) = l j * C j := by
        simp
      rw [h2] at h
      have h3 : C j * l j = l j * C j := mul_comm _ _
      linarith
  obtain ⟨y, hy⟩ := hy
  have hy' : ∀ i, 0 < (e i).coef * y i - ((e i).subVars.map y).sum := by
    intro i
    have h := hy i
    have h2 : B.mulVec y i = C i * y i - ∑ j, N i j * y j := by
      simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      simp
    rw [h2] at h
    have h3 : ∑ j, N i j * y j = ((e i).subVars.map y).sum := Aux.sum_count _ y
    rw [h3] at h
    exact h
  let X : Fin n → ℝ := fun i => Real.exp (y i)
  have hXpos : ∀ i, 0 < X i := fun i => Real.exp_pos _
  have hf : ∀ i, 0 < (e i).val (X i) X := by
    intro i
    have h := hy' i
    cases hei : e i with
    | prod j k =>
      rw [hei] at h
      simp only [Eqn.coef, Eqn.subVars, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at h
      simp only [Eqn.val, X]
      have : Real.exp (y j) * Real.exp (y k) < Real.exp (y i) := by
        rw [← Real.exp_add]
        exact Real.exp_lt_exp.2 (by linarith)
      linarith
    | lin j =>
      rw [hei] at h
      simp only [Eqn.coef, Eqn.subVars, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at h
      simp only [Eqn.val, X]
      have : Real.exp (y j) < Real.exp (y i) := Real.exp_lt_exp.2 (by linarith)
      linarith
    | sq j =>
      rw [hei] at h
      simp only [Eqn.coef, Eqn.subVars, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at h
      simp only [Eqn.val, X]
      have : Real.exp (y j) < Real.exp (y i) ^ 2 := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_lt_exp.2 (by push_cast; linarith)
      linarith
  set K : ℝ := 1 + ∑ i, s0 i / (a i * (e i).val (X i) X) with hK
  have hterm : ∀ i, 0 < s0 i / (a i * (e i).val (X i) X) := fun i =>
    div_pos (hs0 i) (mul_pos (ha i) (hf i))
  have hKpos : 0 < K := by
    have : 0 ≤ ∑ i, s0 i / (a i * (e i).val (X i) X) :=
      Finset.sum_nonneg (fun i _ => (hterm i).le)
    linarith
  have hKi : ∀ i, s0 i / (a i * (e i).val (X i) X) ≤ K := by
    intro i
    have : s0 i / (a i * (e i).val (X i) X) ≤ ∑ i, s0 i / (a i * (e i).val (X i) X) :=
      Finset.single_le_sum (f := fun i => s0 i / (a i * (e i).val (X i) X))
        (fun i _ => (hterm i).le) (Finset.mem_univ i)
    linarith
  set ε : ℝ := 1 / K with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨x, hxpos, hxv⟩ := Aux.fixed_point e (fun i => ε * s0 i / a i)
    (fun i => div_pos (mul_pos hεpos (hs0 i)) (ha i)) X hXpos (by
      intro i
      show ε * s0 i / a i ≤ (e i).val (X i) X
      rw [div_le_iff₀ (ha i)]
      have h1 := hKi i
      rw [div_le_iff₀ (mul_pos (ha i) (hf i))] at h1
      rw [hε, one_div, inv_mul_eq_div, div_le_iff₀ hKpos]
      nlinarith)
  have hv : ∀ i, a i * (e i).val (x i) x = ε * s0 i := by
    intro i
    rw [hxv i]
    field_simp [(ha i).ne']
  refine ⟨x, hxpos, fun i => ?_, fun i => ?_⟩
  · rw [hv i]; exact mul_pos hεpos (hs0 i)
  · simp only [hv]
    have h := hs0i i
    have h2 : ∑ m, (((e m).subVars.count i : ℕ) : ℝ) * (ε * s0 m)
        = ε * ∑ m, (((e m).subVars.count i : ℕ) : ℝ) * s0 m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    rw [h2]
    have h3 := mul_lt_mul_of_pos_left h hεpos
    linarith
