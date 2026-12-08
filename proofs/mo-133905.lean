import OMAStatements.S_mo_133905

open OMA.S_mo_133905

namespace OMA.S_mo_133905

section pre

variable {p n : ℕ} {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]

lemma alg_eq [NeZero p] (r : ZMod (p ^ n)) : algebraMap (ZMod (p ^ n)) A r = ((r.val : ℕ) : A) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val r]
  rw [map_natCast]

lemma rsmul_eq [NeZero p] (r : ZMod (p ^ n)) (a : A) : r • a = ((r.val : ℕ) : A) * a := by
  rw [Algebra.smul_def, alg_eq]

include n in
lemma p_pow_zero : ((p : ℕ) : A) ^ n = 0 := by
  have h : (((p ^ n : ℕ) : ZMod (p ^ n))) = 0 := ZMod.natCast_self _
  have := congrArg (algebraMap (ZMod (p ^ n)) A) h
  rw [map_natCast, map_zero] at this
  rw [← this]; push_cast; rfl

include n in
lemma adic : IsAdicComplete (Ideal.span {((p : ℕ) : A)}) A := by
  have hI : ∀ k, n ≤ k → ((Ideal.span {((p : ℕ) : A)}) ^ k • ⊤ : Submodule A A) = ⊥ := by
    intro k hk
    have h1 : (Ideal.span {((p : ℕ) : A)}) ^ k = ⊥ := by
      rw [Ideal.span_singleton_pow]
      have : ((p : ℕ) : A) ^ k = 0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [pow_add, p_pow_zero, zero_mul]
      rw [this]; exact Ideal.span_zero
    rw [h1]; exact Submodule.bot_smul _
  have h1 : IsHausdorff (Ideal.span {((p : ℕ) : A)}) A := by
    refine ⟨fun x hx => ?_⟩
    have := hx n
    rw [hI n le_rfl] at this
    simpa using this
  have h2 : IsPrecomplete (Ideal.span {((p : ℕ) : A)}) A := by
    refine ⟨fun f hf => ?_⟩
    refine ⟨f n, fun k => ?_⟩
    by_cases hk : n ≤ k
    · have := hf hk
      rw [hI n le_rfl] at this
      have h2 : f n = f k := by simpa using this
      rw [h2]
    · exact hf (le_of_lt (not_le.mp hk))
  exact { toIsHausdorff := h1, toIsPrecomplete := h2 }

open Polynomial in
lemma hensel_quad [NeZero p] (s t : ZMod (p ^ n)) (hD : IsUnit (s ^ 2 - 4 * t)) (y0 : A)
    (h : y0 * y0 - ((s.val : ℕ) : A) * y0 + ((t.val : ℕ) : A) ∈ Ideal.span {((p : ℕ) : A)}) :
    ∃ y : A, y * y - ((s.val : ℕ) : A) * y + ((t.val : ℕ) : A) = 0 ∧
      y - y0 ∈ Ideal.span {((p : ℕ) : A)} := by
  have : IsAdicComplete (Ideal.span {((p : ℕ) : A)}) A := adic (n := n)
  set I : Ideal A := Ideal.span {((p : ℕ) : A)} with hI
  set a : A := ((s.val : ℕ) : A) with ha
  set b : A := ((t.val : ℕ) : A) with hb
  let f : A[X] := X ^ 2 - C a * X + C b
  have hmon : f.Monic := by
    simp only [f]
    monicity!
  have hev : ∀ z : A, f.eval z = z * z - a * z + b := by
    intro z; simp [f, sq]
  have hder : ∀ z : A, f.derivative.eval z = 2 * z - a := by
    intro z; simp [f]; ring
  have hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval y0)) := by
    rw [hder]
    have hsq : (2 * y0 - a) ^ 2 = algebraMap (ZMod (p ^ n)) A (s ^ 2 - 4 * t) + 4 * (y0 * y0 - a * y0 + b) := by
      rw [map_sub, map_pow, map_mul, map_ofNat, alg_eq s, alg_eq t]
      ring
    have h0 : Ideal.Quotient.mk I (y0 * y0 - a * y0 + b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    have : IsUnit (Ideal.Quotient.mk I (2 * y0 - a) ^ 2) := by
      rw [← map_pow, hsq, map_add, map_mul, h0, mul_zero, add_zero]
      exact (hD.map (algebraMap (ZMod (p ^ n)) A)).map _
    exact (isUnit_pow_iff (by norm_num)).mp this
  obtain ⟨y, hy1, hy2⟩ := HenselianRing.is_henselian (R := A) (I := I) f hmon y0
    (by rw [hev]; exact h) (by rw [hder] at hu ⊢; exact hu)
  refine ⟨y, ?_, hy2⟩
  have := hy1
  rw [Polynomial.IsRoot, hev] at this
  exact this

end pre

section quad

variable {p n : ℕ} [Fact (1 < p ^ n)] {M : Type} [CommRing M] [Algebra (ZMod (p ^ n)) M]

omit [Fact (1 < p ^ n)] in
lemma span_top_of (x : M) (h : ∀ a : M, ∃ α β : ZMod (p ^ n), a = α • (1 : M) + β • x) :
    ⊤ ≤ Submodule.span (ZMod (p ^ n)) (Set.range ![(1 : M), x]) := by
  intro a _
  obtain ⟨α, β, rfl⟩ := h a
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

lemma disc_c [NeZero p] (b : Module.Basis (Fin 2) (ZMod (p ^ n)) M) (x : M) (s t : ZMod (p ^ n))
    (hx : x * x = s • x - t • (1 : M))
    (h : ∀ a : M, ∃ α β : ZMod (p ^ n), a = α • (1 : M) + β • x) :
    Algebra.discr (ZMod (p ^ n)) ![(1 : M), x] = s ^ 2 - 4 * t := by
  have hsp := span_top_of x h
  have hcard : Fintype.card (Fin 2) = Module.finrank (ZMod (p ^ n)) M := by
    rw [Module.finrank_eq_card_basis b]
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hsp hcard
  let bc : Module.Basis (Fin 2) (ZMod (p ^ n)) M := Module.Basis.mk hli hsp
  have hb0 : bc 0 = 1 := by simp [bc]
  have hb1 : bc 1 = x := by simp [bc]
  have htr : ∀ a : M, Algebra.trace (ZMod (p ^ n)) M a =
      bc.repr (a * 1) 0 + bc.repr (a * x) 1 := by
    intro a
    rw [Algebra.trace_eq_matrix_trace bc a, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, hb0, hb1]
  have t1 : Algebra.trace (ZMod (p ^ n)) M 1 = 2 := by
    rw [htr, mul_one, one_mul, ← hb0, ← hb1]
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
    norm_num
  have tx : Algebra.trace (ZMod (p ^ n)) M x = s := by
    rw [htr, mul_one, hx, ← hb0, ← hb1]
    simp [Module.Basis.repr_self]
  have txx : Algebra.trace (ZMod (p ^ n)) M (x * x) = s ^ 2 - 2 * t := by
    rw [hx, map_sub, map_smul, map_smul, t1, tx]
    simp only [smul_eq_mul]
    ring
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  simp [t1, tx, txx]
  ring

omit [Fact (1 < p ^ n)] in
lemma span_of_unit (b0 b1 : M) (u v : ZMod (p ^ n)) (hu : IsUnit u)
    (h1 : (1 : M) = u • b0 + v • b1) (hsp : ∀ a : M, ∃ c0 c1 : ZMod (p ^ n), a = c0 • b0 + c1 • b1) :
    ∀ a : M, ∃ α β : ZMod (p ^ n), a = α • (1 : M) + β • b1 := by
  intro a
  obtain ⟨c0, c1, ha⟩ := hsp a
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hb0 : b0 = w • (1 : M) - (w * v) • b1 := by
    have : b0 = (w * u) • b0 := by rw [mul_comm, hw, one_smul]
    rw [this, mul_smul]
    have h2 : u • b0 = 1 - v • b1 := by rw [h1]; abel
    rw [h2, smul_sub, mul_smul]
  refine ⟨c0 * w, c1 - c0 * (w * v), ?_⟩
  rw [ha, hb0]
  module

omit [Fact (1 < p ^ n)] in
lemma nonunit_dvd [Fact p.Prime] (r : ZMod (p ^ n)) (hr : ¬ IsUnit r) : p ∣ r.val := by
  by_contra hd
  apply hr
  rw [← ZMod.natCast_zmod_val r, ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).mpr hd).symm

lemma quad [NeZero p] [Fact p.Prime] (b : Module.Basis (Fin 2) (ZMod (p ^ n)) M)
    (hb : IsUnit (Algebra.discr (ZMod (p ^ n)) b)) :
    ∃ (x : M) (s t : ZMod (p ^ n)), (∀ a : M, ∃ α β : ZMod (p ^ n), a = α • (1 : M) + β • x) ∧
      x * x = s • x - t • (1 : M) ∧ IsUnit (s ^ 2 - 4 * t) := by
  have hsum : ∀ a : M, a = b.repr a 0 • b 0 + b.repr a 1 • b 1 := by
    intro a
    have := b.sum_repr a
    rw [Fin.sum_univ_two] at this
    exact this.symm
  have hsp : ∀ a : M, ∃ c0 c1 : ZMod (p ^ n), a = c0 • b 0 + c1 • b 1 :=
    fun a => ⟨_, _, hsum a⟩
  have h1 := hsum 1
  have hor : IsUnit (b.repr 1 0) ∨ IsUnit (b.repr 1 1) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hu, hv⟩ := hcon
    obtain ⟨u', hu'⟩ := nonunit_dvd _ hu
    obtain ⟨v', hv'⟩ := nonunit_dvd _ hv
    have h2 : (1 : M) = ((p : ℕ) : M) * (((u' : ℕ) : M) * b 0 + ((v' : ℕ) : M) * b 1) := by
      conv_lhs => rw [h1]
      rw [rsmul_eq, rsmul_eq, hu', hv']
      push_cast
      ring
    have h3 : (1 : M) = 0 := by
      have h4 : (1 : M) = 1 ^ n := (one_pow n).symm
      rw [h4]
      conv_lhs => rw [h2]
      rw [mul_pow, p_pow_zero (n := n), zero_mul]
    have hsub : Subsingleton M := by
      refine ⟨fun a c => ?_⟩
      rw [← one_mul a, ← one_mul c, h3, zero_mul, zero_mul]
    have := b.injective (Subsingleton.elim (b 0) (b 1))
    exact absurd this (by decide)
  obtain ⟨x, hx⟩ : ∃ x : M, ∀ a : M, ∃ α β : ZMod (p ^ n), a = α • (1 : M) + β • x := by
    rcases hor with hu | hv
    · exact ⟨b 1, span_of_unit (b 0) (b 1) _ _ hu h1 hsp⟩
    · refine ⟨b 0, span_of_unit (b 1) (b 0) (b.repr 1 1) (b.repr 1 0) hv ?_ ?_⟩
      · exact h1.trans (add_comm _ _)
      · intro a
        obtain ⟨c0, c1, h⟩ := hsp a
        exact ⟨c1, c0, by rw [h, add_comm]⟩
  obtain ⟨α, β, hxx⟩ := hx (x * x)
  have hxx' : x * x = β • x - (-α) • (1 : M) := by
    rw [hxx]; module
  refine ⟨x, β, -α, hx, hxx', ?_⟩
  have hd := disc_c b x β (-α) hxx' hx
  choose A' B' hAB using fun i => hx (b i)
  let Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)) := !![A' 0, B' 0; A' 1, B' 1]
  have hQ : Matrix.mulVec (Q.map (algebraMap (ZMod (p ^ n)) M)) ![(1 : M), x] = ⇑b := by
    ext i
    fin_cases i
    · simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Algebra.smul_def, hAB 0]
    · simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Algebra.smul_def, hAB 1]
  have := Algebra.discr_of_matrix_mulVec (A := ZMod (p ^ n)) ![(1 : M), x] Q
  rw [hQ, hd] at this
  rw [this] at hb
  have h5 := isUnit_of_mul_isUnit_right hb
  exact h5

end quad

section assemble

open Polynomial

variable {p n : ℕ} [Fact (1 < p ^ n)] {M : Type} [CommRing M] [Algebra (ZMod (p ^ n)) M]

lemma bij_of_surj (bM : Module.Basis (Fin 2) (ZMod (p ^ n)) M) (f : (ZMod (p ^ n))[X])
    (hf : f.Monic) (hdeg : f.natDegree = 2) (φ : AdjoinRoot f →ₐ[ZMod (p ^ n)] M)
    (hφ : Function.Surjective φ) : Function.Bijective φ := by
  let pb := AdjoinRoot.powerBasis' hf
  have hdim : pb.dim = 2 := by
    rw [AdjoinRoot.powerBasis'_dim]; exact hdeg
  have hfin : Module.Finite (ZMod (p ^ n)) (AdjoinRoot f) := Module.Finite.of_basis pb.basis
  let ψ : M ≃ₗ[ZMod (p ^ n)] AdjoinRoot f := bM.equiv pb.basis (finCongr hdim.symm)
  let g : AdjoinRoot f →ₗ[ZMod (p ^ n)] AdjoinRoot f := ψ.toLinearMap ∘ₗ φ.toLinearMap
  have hg : Function.Surjective g := ψ.surjective.comp hφ
  have hginj : Function.Injective g :=
    OrzechProperty.injective_of_surjective_endomorphism g hg
  refine ⟨fun a b hab => hginj ?_, hφ⟩
  simp only [g, LinearMap.comp_apply]
  exact congrArg ψ hab

omit [Fact (1 < p ^ n)] in
lemma nak_sub [NeZero p] (S : Subalgebra (ZMod (p ^ n)) M)
    (hbase : ∀ b : M, ∃ s ∈ S, b - s ∈ Ideal.span {((p : ℕ) : M)}) : ∀ b : M, b ∈ S := by
  have key : ∀ k : ℕ, ∀ b : M, ∃ s ∈ S, ∃ w : M, b = s + ((p : ℕ) : M) ^ k * w := by
    intro k
    induction k with
    | zero => intro b; exact ⟨0, S.zero_mem, b, by simp⟩
    | succ k ih =>
      intro b
      obtain ⟨s, hs, w, hw⟩ := ih b
      obtain ⟨s', hs', hw'⟩ := hbase w
      obtain ⟨w', hw''⟩ := Ideal.mem_span_singleton'.mp hw'
      refine ⟨s + ((p : ℕ) : M) ^ k * s', S.add_mem hs (S.mul_mem (S.pow_mem (S.natCast_mem p) k) hs'), w', ?_⟩
      have : w = s' + ((p : ℕ) : M) * w' := by
        rw [mul_comm] at hw''
        linear_combination -hw''
      rw [hw, this]
      ring
  intro b
  obtain ⟨s, hs, w, hw⟩ := key n b
  rw [hw, p_pow_zero (n := n), zero_mul, add_zero]
  exact hs

end assemble

end OMA.S_mo_133905

theorem OMA.solution : type_of% @OMA.S_mo_133905.main := by
  intro p n hp hn A B _ _ _ _ hA hB e
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' hp.out.one_lt⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨bA, hbA⟩ := hA
  obtain ⟨bB, _⟩ := hB
  obtain ⟨x, s, t, hxsp, hxx, hD⟩ := quad bA hbA
  have hxx_c : x * x = ((s.val : ℕ) : A) * x - ((t.val : ℕ) : A) := by
    rw [hxx, rsmul_eq, rsmul_eq, mul_one]
  let f : Polynomial (ZMod (p ^ n)) :=
    Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C t
  have hfm : f.Monic := by
    simp only [f]
    monicity!
  have hfd : f.natDegree = 2 := by
    simp only [f]
    compute_degree!
  have hroot : ∀ {M : Type} [CommRing M] [Algebra (ZMod (p ^ n)) M] (z : M),
      z * z - ((s.val : ℕ) : M) * z + ((t.val : ℕ) : M) = 0 →
      Polynomial.eval₂ (algebraMap (ZMod (p ^ n)) M) z f = 0 := by
    intro M _ _ z hz
    rw [← Polynomial.aeval_def]
    simp only [f, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, alg_eq]
    linear_combination hz
  have hxz : x * x - ((s.val : ℕ) : A) * x + ((t.val : ℕ) : A) = 0 := by
    rw [hxx_c]; ring
  let ΨA : AdjoinRoot f →ₐ[ZMod (p ^ n)] A := AdjoinRoot.liftAlgHom f (Algebra.ofId (ZMod (p ^ n)) A) x (hroot x hxz)
  have hΨAr : ΨA (AdjoinRoot.root f) = x := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hΨA : Function.Surjective ΨA := by
    intro a
    obtain ⟨α, β, rfl⟩ := hxsp a
    exact ⟨α • (1 : AdjoinRoot f) + β • AdjoinRoot.root f, by
      simp only [map_add, map_smul, map_one, hΨAr]⟩
  -- lift to B
  obtain ⟨y0, hy0⟩ := Ideal.Quotient.mk_surjective (e (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)}) x))
  have hmem : y0 * y0 - ((s.val : ℕ) : B) * y0 + ((t.val : ℕ) : B) ∈
      Ideal.span {((p : ℕ) : B)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : B)}) (y0 * y0 - ((s.val : ℕ) : B) * y0 + ((t.val : ℕ) : B))
        = e (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)}) (x * x - ((s.val : ℕ) : A) * x + ((t.val : ℕ) : A))) := by
      simp only [map_add, map_sub, map_mul, map_natCast, hy0]
    rw [h1, hxz, map_zero, map_zero]
  obtain ⟨y, hy, hyy0⟩ := hensel_quad (A := B) s t hD y0 hmem
  have hy' : y * y - ((s.val : ℕ) : B) * y + ((t.val : ℕ) : B) = 0 := hy
  let ΨB : AdjoinRoot f →ₐ[ZMod (p ^ n)] B := AdjoinRoot.liftAlgHom f (Algebra.ofId (ZMod (p ^ n)) B) y (hroot y hy')
  have hΨBr : ΨB (AdjoinRoot.root f) = y := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hΨB : Function.Surjective ΨB := by
    have hyk : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : B)}) y =
        e (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)}) x) := by
      rw [← hy0]; exact Ideal.Quotient.eq.mpr hyy0
    have hall := nak_sub (n := n) ΨB.range (by
      intro b
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
        (e.symm (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : B)}) b))
      obtain ⟨α, β, rfl⟩ := hxsp a
      refine ⟨α • (1 : B) + β • y, (AlgHom.mem_range ΨB).mpr
        ⟨α • (1 : AdjoinRoot f) + β • AdjoinRoot.root f, by
          simp only [map_add, map_smul, map_one, hΨBr]⟩, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h2 : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : B)}) b =
          e (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : A)}) (α • (1 : A) + β • x)) := by
        rw [ha]; simp
      rw [map_sub, h2, rsmul_eq, rsmul_eq, rsmul_eq, rsmul_eq]
      simp only [map_add, map_mul, map_natCast, hyk, mul_one, sub_self])
    intro b
    obtain ⟨c, hc⟩ := hall b
    exact ⟨c, hc⟩
  have hbA' := bij_of_surj bA f hfm hfd ΨA hΨA
  have hbB' := bij_of_surj bB f hfm hfd ΨB hΨB
  exact ⟨(AlgEquiv.ofBijective ΨA hbA').symm.trans (AlgEquiv.ofBijective ΨB hbB')⟩
