import OMAStatements.S_mo_272593

open OMA.S_mo_272593
open MvPolynomial

private lemma cone_entries_aux : cone entries := by
  intro a b c d
  change Ideal.Quotient.mk minors (X (a, c) * X (b, d)) =
    Ideal.Quotient.mk minors (X (a, d) * X (b, c))
  apply Ideal.Quotient.eq.mpr
  exact Ideal.subset_span ⟨a, b, c, d, rfl⟩

private lemma rel_homogeneous_aux {R : Type} [CommRing R] (x : Mat R) :
    ∀ a b c, (rel x a b c).IsHomogeneous 1 := by
  intro a b c
  unfold rel
  exact ((isHomogeneous_C (R := R) (σ := I) (x a c)).mul
    (isHomogeneous_X (R := R) (σ := I) b)).sub
    ((isHomogeneous_C (R := R) (σ := I) (x b c)).mul
      (isHomogeneous_X (R := R) (σ := I) a))

private lemma relations_eval_aux {R : Type} [CommRing R] (x : Mat R) :
    ∀ u : I → R, relations x ≤ RingHom.ker (eval u) ↔ inc x u := by
  intro u
  constructor
  · intro h a b c
    have hmem : rel x a b c ∈ relations x :=
      Ideal.subset_span ⟨a, b, c, rfl⟩
    have hz := h hmem
    change eval u (rel x a b c) = 0 at hz
    have hz' : x a c * u b - x b c * u a = 0 := by
      simpa [rel] using hz
    exact sub_eq_zero.mp hz'
  · intro h
    apply Ideal.span_le.mpr
    intro p hp
    obtain ⟨a, b, c, rfl⟩ := hp
    change eval u (rel x a b c) = 0
    simp [rel, h a b c]

private lemma cone_transpose_aux {R : Type} [CommRing R] (x : Mat R) :
    cone x ↔ cone (fun i j => x j i) := by
  constructor <;> intro h a b c d <;>
    simpa [mul_comm] using h c d a b

private lemma normalized_chart_aux {R : Type} [CommRing R] (x : Mat R) :
    ∀ i (u : I → R), u i = 1 →
      ((cone x ∧ inc x u) ↔ ∃! v : I → R, ∀ a c, x a c = u a * v c) := by
  intro i u hi
  constructor
  · rintro ⟨hc, hinc⟩
    refine ⟨fun c => x i c, ?_, ?_⟩
    · intro a c
      have h := hinc a i c
      rw [hi, mul_one] at h
      calc
        x a c = x i c * u a := h
        _ = u a * x i c := mul_comm _ _
    · intro v hv
      funext c
      have h := hv i c
      rw [hi, one_mul] at h
      exact h.symm
  · rintro ⟨v, hv, -⟩
    constructor
    · intro a b c d
      rw [hv a c, hv b d, hv a d, hv b c]
      ring
    · intro a b c
      rw [hv a c, hv b c]
      ring

private lemma exists_normalized_aux {R : Type} [CommRing R] (x : Mat R) :
    ∀ i j, cone x → IsUnit (x i j) →
      ∃! u : I → R, u i = 1 ∧ inc x u := by
  intro i j hc hij
  obtain ⟨z, hz⟩ := hij
  let u : I → R := fun a => x a j * (↑z⁻¹ : R)
  have hui : u i = 1 := by
    change x i j * (↑z⁻¹ : R) = 1
    rw [← hz]
    simp
  have hinc : inc x u := by
    intro a b c
    dsimp [u]
    calc
      x a c * (x b j * (↑z⁻¹ : R)) =
          (x a c * x b j) * (↑z⁻¹ : R) := by ring
      _ = (x a j * x b c) * (↑z⁻¹ : R) := by rw [hc a b c j]
      _ = x b c * (x a j * (↑z⁻¹ : R)) := by ring
  refine ⟨u, ⟨hui, hinc⟩, ?_⟩
  intro y hy
  funext a
  change y a = x a j * (↑z⁻¹ : R)
  have h := hy.2 a i j
  rw [hy.1, mul_one, ← hz] at h
  calc
    y a = y a * ((↑z : R) * (↑z⁻¹ : R)) := by simp
    _ = ((↑z : R) * y a) * (↑z⁻¹ : R) := by ring
    _ = x a j * (↑z⁻¹ : R) := by rw [← h]

private lemma unit_normalized_aux {R : Type} [CommRing R] (x : Mat R) :
    ∀ i j k u, u k = 1 → inc x u → IsUnit (x i j) → IsUnit (u i) := by
  intro i j k u hk hinc hij
  obtain ⟨z, hz⟩ := hij
  have h := hinc i k j
  rw [hk, mul_one, ← hz] at h
  have hmul : u i * (x k j * (↑z⁻¹ : R)) = 1 := by
    calc
      u i * (x k j * (↑z⁻¹ : R)) =
          (x k j * u i) * (↑z⁻¹ : R) := by ring
      _ = (↑z : R) * (↑z⁻¹ : R) := by rw [← h]
      _ = 1 := by simp
  refine ⟨⟨u i, x k j * (↑z⁻¹ : R), hmul, ?_⟩, rfl⟩
  rw [mul_comm]
  exact hmul

private lemma zero_inc_aux {R : Type} [CommRing R] :
    ∀ u : I → R, inc (fun _ _ => (0 : R)) u := by
  intro u a b c
  simp

private lemma jac_det_aux {R : Type} [CommRing R] :
    ∀ (s q t : R) (v : I → R), s * q = 1 → (jac s q t v).det = -1 := by
  intro s q t v hs
  have htri : ∀ {m n : Fin 5}, m < n → jac s q t v m n = 0 := by
    intro m n hmn
    fin_cases m <;> fin_cases n <;> simp_all [jac]
  calc
    (jac s q t v).det = ∏ m, jac s q t v m m := by
      apply Matrix.det_of_isLowerTriangular
      intro i j hij
      exact htri hij
    _ = -((q * s) * (q * s) * (q * s)) := by
      simp [jac, Fin.prod_univ_five] <;> ring
    _ = -1 := by
      have hqs : q * s = 1 := by
        simpa [mul_comm] using hs
      rw [hqs]
      norm_num

private lemma factor_aux {R : Type} [CommRing R] (x : Mat R) :
    ∀ i j u w, u i = 1 → w j = 1 → inc x u →
      inc (fun a b => x b a) w →
      ∀ k l, x k l = x i j * (u k * w l) := by
  intro i j u w hi hj hu hw k l
  have hik := hu k i l
  rw [hi, mul_one] at hik
  have hjl := hw l j i
  rw [hj, mul_one] at hjl
  change x i l = x i j * w l at hjl
  calc
    x k l = x i l * u k := hik
    _ = (x i j * w l) * u k := by rw [hjl]
    _ = x i j * (u k * w l) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_272593.main := by
  refine ⟨cone_entries_aux, ?_⟩
  intro R _ x
  exact ⟨rel_homogeneous_aux x, relations_eval_aux x, cone_transpose_aux x,
    normalized_chart_aux x, exists_normalized_aux x, unit_normalized_aux x,
    zero_inc_aux, jac_det_aux, factor_aux x⟩
