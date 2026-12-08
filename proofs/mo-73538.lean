import OMAStatements.S_mo_73538

open MvPolynomial

lemma mo73538_chain (φ : Fin 3 → Polynomial ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    Polynomial.derivative (aeval φ p) = ∑ i, Polynomial.derivative (φ i) * aeval φ (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, hp, pderiv_mul, pderiv_X, Pi.single_apply,
      map_add, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    simp [mul_comm, mul_left_comm]

lemma mo73538_uni (q : Polynomial ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => q.eval t) ↔
      ∀ t, 0 ≤ (Polynomial.derivative (Polynomial.derivative q)).eval t := by
  have h1 : deriv (fun t : ℝ => q.eval t) = fun t => (Polynomial.derivative q).eval t := by
    funext t; exact Polynomial.deriv q
  have h2 : deriv (fun t : ℝ => (Polynomial.derivative q).eval t) =
      fun t => (Polynomial.derivative (Polynomial.derivative q)).eval t := by
    funext t; exact Polynomial.deriv _
  constructor
  · intro h t
    have hm := h.monotoneOn_deriv (fun x _ => q.differentiableAt)
    rw [h1] at hm
    have := (monotone_iff_forall_lt.mpr (fun a b hab => hm (Set.mem_univ a) (Set.mem_univ b) hab.le)).deriv_nonneg
      (x := t)
    rw [h2] at this
    exact this
  · intro h
    apply convexOn_univ_of_deriv2_nonneg q.differentiable
    · rw [h1]; exact (Polynomial.differentiable _)
    · intro t
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
      rw [h1, h2]; exact h t


noncomputable def mo73538L (x v : Fin 3 → ℝ) : Fin 3 → Polynomial ℝ :=
  fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X

lemma mo73538_line_eval (x v : Fin 3 → ℝ) (t : ℝ) (f : MvPolynomial (Fin 3) ℝ) :
    (aeval (mo73538L x v) f).eval t = eval (fun i => x i + t * v i) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, hp, eval_X, mo73538L, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    ring

lemma mo73538_line_d2 (x v : Fin 3 → ℝ) (t : ℝ) (f : MvPolynomial (Fin 3) ℝ) :
    (Polynomial.derivative (Polynomial.derivative (aeval (mo73538L x v) f))).eval t =
      ∑ i, ∑ j, v i * v j * eval (fun k => x k + t * v k) (pderiv i (pderiv j f)) := by
  have hd : ∀ i, Polynomial.derivative (mo73538L x v i) = Polynomial.C (v i) := by
    intro i; simp [mo73538L]
  rw [mo73538_chain]
  simp only [hd, Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, mo73538_chain, Finset.mul_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, mo73538_line_eval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem OMA.solution : type_of% @OMA.S_mo_73538.main := by
  intro f
  have key : ∀ x v : Fin 3 → ℝ, ConvexOn ℝ Set.univ (fun t : ℝ => (aeval (mo73538L x v) f).eval t) ↔
      ∀ t, 0 ≤ ∑ i, ∑ j, v i * v j * eval (fun k => x k + t * v k) (pderiv i (pderiv j f)) := by
    intro x v
    rw [mo73538_uni]
    simp only [mo73538_line_d2]
  constructor
  · intro h x v
    have hl : ConvexOn ℝ Set.univ (fun t : ℝ => (aeval (mo73538L x v) f).eval t) := by
      simp only [mo73538_line_eval]
      let g : ℝ →ᵃ[ℝ] (Fin 3 → ℝ) :=
        { toFun := fun t => fun i => x i + t * v i
          linear := (LinearMap.pi fun i => v i • LinearMap.id)
          map_vadd' := by
            intro p w; funext i; simp [vadd_eq_add]; ring }
      exact h.comp_affineMap g
    have := (key x v).1 hl 0
    simpa using this
  · intro h
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hl := (key x (y - x)).2 (fun t => h _ _) 
    have := hl.2 (Set.mem_univ 0) (Set.mem_univ 1) ha hb hab
    simp only [mo73538_line_eval, smul_eq_mul] at this
    obtain rfl : a = 1 - b := by linarith
    have e1 : (fun i => x i + ((1 - b) * 0 + b * 1) * (y - x) i) = (1 - b) • x + b • y := by
      funext i; simp; ring
    have e0 : (fun i => x i + (0:ℝ) * (y - x) i) = x := by
      funext i; simp
    have e2 : (fun i => x i + (1:ℝ) * (y - x) i) = y := by
      funext i; simp
    rw [e1, e0, e2] at this
    exact this
