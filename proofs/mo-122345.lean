import OMAStatements.S_mo_122345
import Mathlib
open OMA.S_mo_122345
open Polynomial

def GoodForm (K : Type) [Field K] (M : Type) [AddCommGroup M] [Module K M] [Module K[X] M] : Prop :=
  ∃ B : LinearMap.BilinForm K M, (∀ x y, B x y = B y x) ∧ (∀ x, (∀ y, B x y = 0) → x = 0) ∧
    ∀ x y, B ((X : K[X]) • x) y = B x ((X : K[X]) • y)

lemma good_equiv (K : Type) [Field K] {M N : Type} [AddCommGroup M] [Module K M] [Module K[X] M]
    [IsScalarTower K K[X] M] [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (e : M ≃ₗ[K[X]] N) (h : GoodForm K N) : GoodForm K M := by
  obtain ⟨B, hs, hn, hx⟩ := h
  let ek : M →ₗ[K] N := e.toLinearMap.restrictScalars K
  refine ⟨B.compl₁₂ ek ek, ?_, ?_, ?_⟩
  · intro x y
    simp [ek, hs]
  · intro x hx0
    apply e.injective
    rw [map_zero]
    apply hn
    intro y
    have := hx0 (e.symm y)
    simpa [ek] using this
  · intro x y
    simp [ek, hx]

lemma good_pi (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (N : ι → Type)
    [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)] [∀ i, Module K[X] (N i)]
    (h : ∀ i, GoodForm K (N i)) : GoodForm K (∀ i, N i) := by
  choose B hs hn hx using h
  refine ⟨∑ i, (B i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i), ?_, ?_, ?_⟩
  · intro x y
    simp [LinearMap.sum_apply, hs _ (x _)]
  · intro x hx0
    funext i
    apply hn i
    intro z
    have := hx0 (Pi.single i z)
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro x y
    simp [LinearMap.sum_apply, hx]

lemma cyc_good (K : Type) [Field K] (q : K[X]) (hq : q.Monic) :
    GoodForm K (K[X] ⧸ (Ideal.span {q} : Ideal K[X])) := by
  classical
  set d := q.natDegree with hd
  let lam : (K[X] ⧸ (Ideal.span {q} : Ideal K[X])) →ₗ[K] K :=
    (Polynomial.lcoeff K (d - 1)).comp (AdjoinRoot.modByMonicHom hq)
  have hlam : ∀ f : K[X], lam (Ideal.Quotient.mk _ f) = (f %ₘ q).coeff (d - 1) := by
    intro f
    exact congrArg (fun r : K[X] => r.coeff (d - 1)) (AdjoinRoot.modByMonicHom_mk hq f)
  refine ⟨(LinearMap.mul K (K[X] ⧸ (Ideal.span {q} : Ideal K[X]))).compr₂ lam, ?_, ?_, ?_⟩
  · intro x y
    simp [mul_comm]
  · intro a ha
    by_contra hne
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hr : Ideal.Quotient.mk (Ideal.span {q}) (p %ₘ q) = Ideal.Quotient.mk (Ideal.span {q}) p := by
      have := AdjoinRoot.mk_leftInverse hq (AdjoinRoot.mk q p)
      rwa [AdjoinRoot.modByMonicHom_mk] at this
    rw [← hr] at hne ha
    set r := p %ₘ q with hrdef
    have hr0 : r ≠ 0 := by
      intro h0
      apply hne
      rw [h0, map_zero]
    have hlt : r.natDegree < d := Polynomial.natDegree_lt_natDegree hr0 (Polynomial.degree_modByMonic_lt p hq)
    obtain ⟨m, hm⟩ : ∃ m, m = d - 1 - r.natDegree := ⟨_, rfl⟩
    have hb := ha (Ideal.Quotient.mk _ (X ^ m))
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply'] at hb
    rw [← map_mul, hlam, (Polynomial.modByMonic_eq_self_iff hq).mpr] at hb
    · have e1 : d - 1 = r.natDegree + m := by omega
      rw [e1, Polynomial.coeff_mul_X_pow] at hb
      exact hr0 (Polynomial.leadingCoeff_eq_zero.mp hb)
    · apply Polynomial.degree_lt_degree
      rw [Polynomial.natDegree_mul_X_pow _ hr0]
      omega
  · intro x y
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply']
    rw [smul_mul_assoc, mul_smul_comm]

lemma cyc_gen (K : Type) [Field K] (q : K[X]) (hq : q ≠ 0) :
    GoodForm K (K[X] ⧸ Submodule.span K[X] {q}) := by
  set q' : K[X] := C (q.leadingCoeff⁻¹) * q with hq'
  have hm : q'.Monic := by
    rw [hq']
    exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by
      simp [Polynomial.leadingCoeff_eq_zero, hq])
  have hs : Submodule.span K[X] {q} = Submodule.span K[X] {q'} := by
    have := Ideal.span_singleton_mul_left_unit
      (Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq)).isUnit) q
    exact this.symm
  let e : (K[X] ⧸ Submodule.span K[X] {q}) ≃ₗ[K[X]] (K[X] ⧸ (Ideal.span {q'} : Ideal K[X])) :=
    Submodule.quotEquivOfEq _ _ hs
  exact good_equiv K e (cyc_good K q' hm)

theorem key (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    ∃ B : LinearMap.BilinForm K (Fin n → K), (∀ x y, B x y = B y x) ∧
      (∀ x, (∀ y, B x y = 0) → x = 0) ∧ ∀ x y, B (A.mulVec x) y = B x (A.mulVec y) := by
  classical
  let φ : Module.End K (Fin n → K) := Matrix.toLin' A
  have hT : Module.IsTorsion K[X] (Module.AEval' φ) :=
    Module.AEval.isTorsion_of_finiteDimensional K (Fin n → K) φ
  obtain ⟨ι, hι, p, hp, e, ⟨iso⟩⟩ := Module.equiv_directSum_of_isTorsion hT
  have hg : GoodForm K (∀ i, K[X] ⧸ Submodule.span K[X] {p i ^ e i}) :=
    good_pi K _ (fun i => cyc_gen K _ (pow_ne_zero _ (hp i).ne_zero))
  have hM : GoodForm K (Module.AEval' φ) :=
    good_equiv K (iso.trans (DirectSum.linearEquivFunOnFintype K[X] ι _)) hg
  obtain ⟨B, hs, hn, hx⟩ := hM
  let ek : (Fin n → K) →ₗ[K] Module.AEval' φ := (Module.AEval'.of φ).toLinearMap
  refine ⟨B.compl₁₂ ek ek, ?_, ?_, ?_⟩
  · intro x y
    simp [ek, hs]
  · intro x hx0
    apply (Module.AEval'.of φ).injective
    rw [map_zero]
    apply hn
    intro y
    have := hx0 ((Module.AEval'.of φ).symm y)
    simpa [ek] using this
  · intro x y
    have h1 : ∀ v : Fin n → K, ek (A.mulVec v) = (X : K[X]) • ek v := by
      intro v
      simp only [ek]
      rw [LinearEquiv.coe_coe, Module.AEval'.X_smul_of]
      rfl
    simp only [LinearMap.compl₁₂_apply, h1, hx]

theorem final (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    ∃ P : Matrix (Fin n) (Fin n) K, IsUnit P.det ∧ A = P * Matrix.transpose A * P⁻¹ := by
  classical
  obtain ⟨B, hs, hn, hx⟩ := key K n A
  let G : Matrix (Fin n) (Fin n) K := fun i j => B (Pi.single i 1) (Pi.single j 1)
  have hB : ∀ x y, B x y = x ⬝ᵥ G.mulVec y := by
    intro x y
    have hx' : x = ∑ i, x i • (Pi.single i 1 : Fin n → K) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hy' : y = ∑ i, y i • (Pi.single i 1 : Fin n → K) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx', hy']
    simp [map_sum, LinearMap.sum_apply, dotProduct, Matrix.mulVec, G, Finset.mul_sum, mul_comm,
      mul_left_comm]
    exact Finset.sum_comm
  have hcomm : Matrix.transpose A * G = G * A := by
    ext i j
    have := hx (Pi.single i 1) (Pi.single j 1)
    rw [hB, hB] at this
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] at this ⊢
    exact this
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv
    apply hn
    intro y
    rw [hs, hB, hv0]
    simp
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨G⁻¹, Matrix.isUnit_nonsing_inv_det G hu, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv G hu, mul_assoc, hcomm, ← mul_assoc, Matrix.nonsing_inv_mul G hu,
    one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_122345.main := by
  intro K n _ A
  exact final K n A
