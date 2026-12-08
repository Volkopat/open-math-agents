import OMAStatements.S_mo_114015

open OMA.S_mo_114015

lemma lagr_id (m : ℕ) (x : ℕ → ℚ) (t : ℚ) (hx : Set.InjOn x (Finset.range (m + 1) : Set ℕ))
    (ht : ∀ k ∈ Finset.range (m + 1), t ≠ x k) :
    ∑ k ∈ Finset.range (m + 1), (∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j))⁻¹ * (t - x k)⁻¹
      = (∏ j ∈ Finset.range (m + 1), (t - x j))⁻¹ := by
  have h1 := Lagrange.interpolate_one (s := Finset.range (m + 1)) (v := x) (F := ℚ) hx
    ⟨0, by simp⟩
  have h2 := Lagrange.eval_interpolate_not_at_node (s := Finset.range (m + 1)) (v := x)
    (fun _ => (1 : ℚ)) ht
  have h3 : (fun _ : ℕ => (1 : ℚ)) = (1 : ℕ → ℚ) := rfl
  rw [h3, h1, Polynomial.eval_one, Lagrange.eval_nodal] at h2
  have hne : ∏ j ∈ Finset.range (m + 1), (t - x j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero_of_ne (ht j hj)
  have h4 : ∑ i ∈ Finset.range (m + 1), Lagrange.nodalWeight (Finset.range (m + 1)) x i *
      (t - x i)⁻¹ * 1 = ∑ k ∈ Finset.range (m + 1),
        (∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j))⁻¹ * (t - x k)⁻¹ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Lagrange.nodalWeight, Finset.prod_inv_distrib]
  rw [h4] at h2
  exact eq_inv_of_mul_eq_one_right h2.symm

lemma spectator (H : ℚ → (ℕ → ℚ) → ℚ) (s : ℕ) :
    ∀ (l : List ℕ), (∀ i ∈ l, i ≠ s ∧ i + 1 ≠ s) → ∀ x : ℕ → ℚ,
      (l.foldr (fun i G => divDiff i G) (fun y => H (y s) y)) x =
        (l.foldr (fun i G => divDiff i G) (H (x s))) x := by
  intro l
  induction l with
  | nil => intro _ x; rfl
  | cons i l ih =>
    intro hl x
    have hi := hl i (by simp)
    have hl' : ∀ j ∈ l, j ≠ s ∧ j + 1 ≠ s := fun j hj => hl j (by simp [hj])
    have hsw : (x ∘ Equiv.swap i (i + 1)) s = x s := by
      simp only [Function.comp]
      rw [Equiv.swap_apply_of_ne_of_ne hi.1.symm hi.2.symm]
    simp only [List.foldr_cons, divDiff]
    rw [ih hl' x, ih hl' (x ∘ Equiv.swap i (i + 1)), hsw]

lemma coxeterOp_succ (m : ℕ) (F : (ℕ → ℚ) → ℚ) :
    coxeterOp (m + 1) F = coxeterOp m (divDiff m F) := by
  unfold coxeterOp
  rw [List.range_succ, List.foldr_append]
  rfl

lemma step (m : ℕ) (f : ℚ → ℚ) (x : ℕ → ℚ) (IH : ∀ (g : ℚ → ℚ) (x : ℕ → ℚ),
      Set.InjOn x (Finset.range (m + 1) : Set ℕ) →
      coxeterOp m (fun y => g (y m)) x = (-1) ^ m * ∑ k ∈ Finset.range (m + 1),
        g (x k) / ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j))
    (hx : Set.InjOn x (Finset.range (m + 1 + 1) : Set ℕ)) :
    coxeterOp (m + 1) (fun y => f (y (m + 1))) x =
      (-1) ^ (m + 1) * ∑ k ∈ Finset.range (m + 1 + 1),
        f (x k) / ∏ j ∈ (Finset.range (m + 1 + 1)).erase k, (x k - x j) := by
  have hx' : Set.InjOn x (Finset.range (m + 1) : Set ℕ) :=
    hx.mono (by intro a ha; simp only [Finset.coe_range, Set.mem_Iio] at ha ⊢; omega)
  have ht : ∀ k ∈ Finset.range (m + 1), x (m + 1) ≠ x k := by
    intro k hk h
    have := hx (by simp) (by simp at hk ⊢; omega) h
    simp at hk
    omega
  rw [coxeterOp_succ]
  have hF : divDiff m (fun y => f (y (m + 1))) =
      fun y => (fun t (z : ℕ → ℚ) => (f t - f (z m)) / (z m - t)) (y (m + 1)) y := by
    funext y
    simp only [divDiff, Function.comp]
    rw [Equiv.swap_apply_right]
  rw [hF]
  unfold coxeterOp
  have hsp : ∀ i ∈ List.range m, i ≠ m + 1 ∧ i + 1 ≠ m + 1 := by
    intro i hi
    simp at hi
    omega
  rw [spectator (fun t (z : ℕ → ℚ) => (f t - f (z m)) / (z m - t)) (m + 1) (List.range m) hsp x]
  have := IH (fun u => (f (x (m + 1)) - f u) / (u - x (m + 1))) x hx'
  unfold coxeterOp at this
  rw [this]
  -- algebra
  have hs := lagr_id m x (x (m + 1)) hx' ht
  rw [Finset.sum_range_succ (fun k => f (x k) / ∏ j ∈ (Finset.range (m + 1 + 1)).erase k, (x k - x j))]
  have hE : (Finset.range (m + 1 + 1)).erase (m + 1) = Finset.range (m + 1) := by
    ext a; simp; omega
  rw [hE]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      f (x k) / ∏ j ∈ (Finset.range (m + 1 + 1)).erase k, (x k - x j) =
        - ((f (x k) / ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)) / (x (m + 1) - x k)) := by
    intro k hk
    have hk' : k ≠ m + 1 := by simp at hk; omega
    have hE2 : (Finset.range (m + 1 + 1)).erase k = insert (m + 1) ((Finset.range (m + 1)).erase k) := by
      ext a; simp; omega
    rw [hE2, Finset.prod_insert (by simp)]
    have : x k - x (m + 1) ≠ 0 := sub_ne_zero_of_ne (Ne.symm (ht k hk))
    have : x (m + 1) - x k ≠ 0 := sub_ne_zero_of_ne (ht k hk)
    have hp : ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      simp at hj
      exact sub_ne_zero_of_ne (fun h => hj.1 (hx' (by simp at hk ⊢; omega) (by simp at hj ⊢; omega) h).symm)
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  have e1 : ∀ k ∈ Finset.range (m + 1),
      (f (x (m + 1)) - f (x k)) / (x k - x (m + 1)) / ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)
      = -(f (x (m + 1)) * ((∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j))⁻¹ * (x (m + 1) - x k)⁻¹))
        + (f (x k) / ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)) / (x (m + 1) - x k) := by
    intro k hk
    have h1 : x (m + 1) - x k ≠ 0 := sub_ne_zero_of_ne (ht k hk)
    have h2 : x k - x (m + 1) ≠ 0 := sub_ne_zero_of_ne (Ne.symm (ht k hk))
    have hp : ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      simp at hj
      exact sub_ne_zero_of_ne (fun h => hj.1 (hx' (by simp at hk ⊢; omega) (by simp at hj ⊢; omega) h).symm)
    field_simp
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hs,
    Finset.sum_neg_distrib, pow_succ]
  have hne : ∏ j ∈ Finset.range (m + 1), (x (m + 1) - x j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero_of_ne (ht j hj)
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_114015.main := by
  intro m
  induction m with
  | zero =>
    intro f x _
    simp [coxeterOp]
  | succ m ih =>
    intro f x hx
    exact step m f x ih hx
