import OMAStatements.S_mo_449400

open OMA.S_mo_449400

theorem OMA.solution : type_of% @OMA.S_mo_449400.main := by
  intro n F Y hY h0 hder hcons x u v
  set Yf : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun p => Y p.1 p.2 with hYf
  have hYd : Differentiable ℝ Yf := hY.differentiable (by norm_num)
  have hDY : ContDiff ℝ 1 (fderiv ℝ Yf) := hY.fderiv_right (by norm_num)
  have hDYd : Differentiable ℝ (fderiv ℝ Yf) := hDY.differentiable (by norm_num)
  -- F in terms of the flow
  have hF : ∀ y, F y = fderiv ℝ Yf (0, y) (1, 0) := by
    intro y
    have h1 : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × EuclideanSpace ℝ (Fin n))) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 y)
    have h2 := (hYd (0, y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 := hder 0 y
    rw [h0 y] at h3
    exact h3.unique h2
  -- symmetry of the spatial derivative of the flow for t ≥ 0
  have hsym : ∀ t : ℝ, 0 ≤ t → ∀ a b : EuclideanSpace ℝ (Fin n),
      inner ℝ (fderiv ℝ Yf (t, x) (0, a)) b = inner ℝ (fderiv ℝ Yf (t, x) (0, b)) a := by
    intro t ht a b
    obtain ⟨φ, hφ⟩ := hcons t ht
    have hYt : ∀ y, HasFDerivAt (fun z => Yf (t, z))
        ((fderiv ℝ Yf (t, y)).comp ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ _))) y := by
      intro y
      exact (hYd (t, y)).hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    let T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv
    have hf' : ∀ y, HasFDerivAt φ (T (Yf (t, y))) y := fun y => hφ y
    have hx := T.hasFDerivAt.comp x (hYt x)
    have := second_derivative_symmetric hf' hx a b
    simpa [T] using this
  set D2 := fderiv ℝ (fderiv ℝ Yf) (0, x) with hD2
  have hD2sym : ∀ a b, D2 a b = D2 b a :=
    second_derivative_symmetric (f := Yf) (f' := fderiv ℝ Yf) (f'' := D2)
      (fun y => (hYd y).hasFDerivAt) (hDYd (0, x)).hasFDerivAt
  have hH : ∀ p, HasFDerivAt (fun q => fderiv ℝ Yf q ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))))
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).comp (fderiv ℝ (fderiv ℝ Yf) p)) p := by
    intro p
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).hasFDerivAt.comp p (hDYd p).hasFDerivAt
  have hFd : HasFDerivAt F (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).comp (fderiv ℝ (fderiv ℝ Yf) (0, x))).comp
        ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))) x := by
    have hFe : F = fun y => fderiv ℝ Yf (0, y) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) :=
      funext hF
    rw [hFe]
    exact (hH (0, x)).comp x ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x))
  have hFu : ∀ a, fderiv ℝ F x a = D2 (0, a) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) := by
    intro a
    rw [hFd.fderiv]
    simp [D2]
  have hderiv : ∀ a b : EuclideanSpace ℝ (Fin n),
      HasDerivAt (fun t : ℝ => inner ℝ (fderiv ℝ Yf (t, x) (0, a)) b)
        (inner ℝ (D2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (0, a)) b) 0 := by
    intro a b
    have h1 : HasDerivAt (fun t : ℝ => ((t, x) : ℝ × EuclideanSpace ℝ (Fin n)))
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x)
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ Yf (t, x))
        (D2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))) 0 :=
      (hDYd (0, x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ Yf (t, x) (0, a))
        (D2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (0, a)) 0 :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ((0 : ℝ), a)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) h2
    have h4 := h3.inner ℝ (hasDerivAt_const (0 : ℝ) b)
    simpa using h4
  have hg := (hderiv u v).sub (hderiv v u)
  have hzero : HasDerivWithinAt (fun t : ℝ => inner ℝ (fderiv ℝ Yf (t, x) (0, u)) v
      - inner ℝ (fderiv ℝ Yf (t, x) (0, v)) u) 0 (Set.Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)).congr ?_ ?_
    · intro t ht
      simp only [sub_eq_zero]
      exact hsym t ht u v
    · simp only [sub_eq_zero]
      exact hsym 0 le_rfl u v
  have key := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hg.hasDerivWithinAt hzero
  have e : inner ℝ (D2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (0, u)) v
      = inner ℝ (D2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (0, v)) u := sub_eq_zero.mp key
  rw [hFu, hFu, hD2sym (0, u), hD2sym (0, v), e, real_inner_comm]
