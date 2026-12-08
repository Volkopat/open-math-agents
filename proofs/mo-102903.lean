import OMAStatements.S_mo_102903

open OMA.S_mo_102903
open scoped ComplexOrder

namespace MO102903

variable {B : Type} [CStarAlgebra B]

lemma sub_add_aux (y : B) (c : ℂ) :
    (y - c • (1 : B)) * (y + c • (1 : B)) = y * y - (c * c) • (1 : B) := by
  rw [sub_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
  abel

lemma star_mul_aux (y : B) (hsa : IsSelfAdjoint y) (s : ℝ) :
    star (y + (Complex.I * (s : ℂ)) • (1 : B)) * (y + (Complex.I * (s : ℂ)) • (1 : B))
      = y * y + ((s : ℂ) ^ 2) • (1 : B) := by
  have e : star (Complex.I * (s : ℂ)) = -(Complex.I * (s : ℂ)) := by simp
  rw [star_add, hsa.star_eq, star_smul, star_one, e, neg_smul, ← sub_eq_add_neg, sub_add_aux]
  have : (Complex.I * (s : ℂ)) * (Complex.I * (s : ℂ)) = -((s : ℂ) ^ 2) := by
    ring_nf; simp
  rw [this, neg_smul, sub_neg_eq_add]

lemma state_nonneg [PartialOrder B] [StarOrderedRing B] [Nontrivial B] (φ : B →L[ℂ] ℂ)
    (h1 : φ 1 = 1) (hn : ‖φ‖ ≤ 1) (y : B) (hy : 0 ≤ y) : 0 ≤ φ y := by
  have hsa : IsSelfAdjoint y := .of_nonneg hy
  have hb : ∀ z : B, ‖φ z‖ ≤ ‖z‖ := fun z => by
    calc ‖φ z‖ ≤ ‖φ‖ * ‖z‖ := φ.le_opNorm z
      _ ≤ 1 * ‖z‖ := by gcongr
      _ = ‖z‖ := one_mul _
  have key : ∀ s : ℝ, (φ y).re ^ 2 + ((φ y).im + s) ^ 2 ≤ ‖y‖ ^ 2 + s ^ 2 := by
    intro s
    have hz := hb (y + (Complex.I * (s : ℂ)) • (1 : B))
    have hphi : φ (y + (Complex.I * (s : ℂ)) • (1 : B)) = φ y + Complex.I * (s : ℂ) := by
      rw [map_add, map_smul, h1, smul_eq_mul, mul_one]
    have hnz : ‖y + (Complex.I * (s : ℂ)) • (1 : B)‖ ^ 2 ≤ ‖y‖ ^ 2 + s ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self, star_mul_aux y hsa s]
      calc ‖y * y + ((s : ℂ) ^ 2) • (1 : B)‖ ≤ ‖y * y‖ + ‖((s : ℂ) ^ 2) • (1 : B)‖ :=
            norm_add_le _ _
        _ ≤ ‖y‖ ^ 2 + s ^ 2 := by
          have h2 : ‖y * y‖ ≤ ‖y‖ ^ 2 := by rw [sq]; exact norm_mul_le _ _
          have h3 : ‖((s : ℂ) ^ 2) • (1 : B)‖ = s ^ 2 := by
            rw [norm_smul, norm_one, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              sq_abs]
          linarith
    have h4 : ‖φ y + Complex.I * (s : ℂ)‖ ^ 2 = (φ y).re ^ 2 + ((φ y).im + s) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    rw [hphi] at hz
    have h5 : ‖φ y + Complex.I * (s : ℂ)‖ ^ 2
        ≤ ‖y + (Complex.I * (s : ℂ)) • (1 : B)‖ ^ 2 := by
      gcongr
    linarith
  have him : (φ y).im = 0 := by
    by_contra hne
    have hk := key ((‖y‖ ^ 2 + 1) / (φ y).im)
    have : (φ y).im * ((‖y‖ ^ 2 + 1) / (φ y).im) = ‖y‖ ^ 2 + 1 := by field_simp
    nlinarith [sq_nonneg (φ y).re, sq_nonneg (φ y).im]
  have hre : 0 ≤ (φ y).re := by
    have hle : y ≤ algebraMap ℝ B ‖y‖ := hsa.le_algebraMap_norm_self
    have hnn : 0 ≤ algebraMap ℝ B ‖y‖ - y := sub_nonneg.mpr hle
    have hle2 : algebraMap ℝ B ‖y‖ - y ≤ algebraMap ℝ B ‖y‖ := by
      simpa using hy
    have hnorm : ‖algebraMap ℝ B ‖y‖ - y‖ ≤ ‖y‖ := by
      calc ‖algebraMap ℝ B ‖y‖ - y‖ ≤ ‖algebraMap ℝ B ‖y‖‖ :=
            CStarAlgebra.norm_le_norm_of_nonneg_of_le hnn hle2
        _ = ‖y‖ := by simp
    have h7 := hb (algebraMap ℝ B ‖y‖ - y)
    have hv : φ (algebraMap ℝ B ‖y‖ - y) = (‖y‖ : ℂ) - φ y := by
      rw [map_sub, Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, h1]
      simp
    rw [hv] at h7
    have h6 := Complex.re_le_norm ((‖y‖ : ℂ) - φ y)
    simp only [Complex.sub_re, Complex.ofReal_re] at h6
    linarith
  exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

lemma exists_state [PartialOrder B] [StarOrderedRing B] [Nontrivial B] (x : B) (hx : 0 ≤ x) :
    ∃ φ : B →L[ℂ] ℂ, φ 1 = 1 ∧ ‖φ‖ ≤ 1 ∧ φ x = (‖x‖ : ℂ) := by
  set t : ℂ := (‖x‖ : ℂ) with ht
  have htmem : t ∈ spectrum ℂ x := by
    have h := CStarAlgebra.norm_mem_spectrum_of_nonneg hx
    exact spectrum.algebraMap_mem ℂ h
  let aev : Polynomial ℂ →ₗ[ℂ] B := (Polynomial.aeval x).toLinearMap
  let ev : Polynomial ℂ →ₗ[ℂ] ℂ := Polynomial.leval t
  have hmem : ∀ q : Polynomial ℂ, q.eval t ∈ spectrum ℂ (aev q) := by
    intro q
    have : spectrum ℂ (Polynomial.aeval x q) = (fun k => q.eval k) '' spectrum ℂ x :=
      spectrum.map_polynomial_aeval x q
    show q.eval t ∈ spectrum ℂ (Polynomial.aeval x q)
    rw [this]
    exact ⟨t, htmem, rfl⟩
  have hbd : ∀ q : Polynomial ℂ, ‖ev q‖ ≤ ‖aev q‖ := fun q =>
    spectrum.norm_le_norm_of_mem (hmem q)
  have hker : LinearMap.ker aev ≤ LinearMap.ker ev := by
    intro q hq
    have h0 : aev q = 0 := hq
    have := hbd q
    rw [h0, norm_zero] at this
    exact norm_le_zero_iff.mp this
  let ψ : LinearMap.range aev →ₗ[ℂ] ℂ :=
    ((LinearMap.ker aev).liftQ ev hker) ∘ₗ aev.quotKerEquivRange.symm.toLinearMap
  have hψ : ∀ q : Polynomial ℂ, ψ ⟨aev q, LinearMap.mem_range_self aev q⟩ = ev q := by
    intro q
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image aev q (LinearMap.mem_range_self aev q)]
    rfl
  obtain ⟨g, hg, hle⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm
    (LinearMap.range aev) ψ (p := normSeminorm ℂ B) continuous_norm (fun y => by
      obtain ⟨y', q, rfl⟩ := y
      have h := hψ q
      change ‖ψ ⟨aev q, LinearMap.mem_range_self aev q⟩‖ ≤ ‖aev q‖
      rw [h]
      exact hbd q)
  refine ⟨g, ?_, ?_, ?_⟩
  · have h := hg ⟨aev 1, LinearMap.mem_range_self aev 1⟩
    rw [hψ 1] at h
    have e1 : aev 1 = 1 := map_one (Polynomial.aeval x)
    have e2 : ev 1 = 1 := by simp [ev]
    rw [e2] at h
    rw [← e1]
    exact h
  · exact g.opNorm_le_bound zero_le_one (fun y => by simpa using hle y)
  · have h := hg ⟨aev Polynomial.X, LinearMap.mem_range_self aev Polynomial.X⟩
    rw [hψ Polynomial.X] at h
    have e1 : aev Polynomial.X = x := Polynomial.aeval_X x
    have e2 : ev Polynomial.X = t := by simp [ev]
    rw [e2] at h
    rw [← e1]
    exact h

/-- the weights of the convex combination -/
noncomputable def wt (n : ℕ) : ℝ := 1 / 2 / 2 ^ n

lemma hasSum_wt : HasSum wt 1 := hasSum_geometric_two' 1

lemma wt_pos (n : ℕ) : 0 < wt n := by unfold wt; positivity

lemma summable_wt_smul (ψ : ℕ → (B →L[ℂ] ℂ)) (hψ : ∀ n, ‖ψ n‖ ≤ 1) :
    Summable fun n => (wt n : ℂ) • ψ n := by
  refine Summable.of_norm_bounded hasSum_wt.summable (fun n => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt_pos n)]
  calc wt n * ‖ψ n‖ ≤ wt n * 1 := mul_le_mul_of_nonneg_left (hψ n) (wt_pos n).le
    _ = wt n := mul_one _

lemma hasSum_apply (ψ : ℕ → (B →L[ℂ] ℂ)) (hψ : ∀ n, ‖ψ n‖ ≤ 1) (y : B) :
    HasSum (fun n => (wt n : ℂ) * ψ n y) ((∑' n, (wt n : ℂ) • ψ n) y) := by
  have h := (summable_wt_smul ψ hψ).hasSum
  have := (ContinuousLinearMap.apply ℂ ℂ y).hasSum h
  simpa using this

open PositiveLinearMap InnerProductSpace in
lemma exists_rep [PartialOrder B] [StarOrderedRing B] [Nontrivial B]
    [TopologicalSpace.SeparableSpace B] :
    ∃ Φ : B →ₚ[ℂ] ℂ, Function.Injective Φ.gnsStarAlgHom ∧
      TopologicalSpace.SeparableSpace Φ.GNS := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq B
  have hex : ∀ n, ∃ φ : B →L[ℂ] ℂ, φ 1 = 1 ∧ ‖φ‖ ≤ 1 ∧
      φ (star (u n) * u n) = (‖star (u n) * u n‖ : ℂ) :=
    fun n => exists_state (star (u n) * u n) (star_mul_self_nonneg _)
  choose ψ h1 hn hv using hex
  have hsum := hasSum_apply ψ hn
  set Φ0 : B →L[ℂ] ℂ := ∑' n, (wt n : ℂ) • ψ n with hΦ0
  have hwtC : HasSum (fun n => (wt n : ℂ)) 1 := by
    have := (Complex.hasSum_ofReal (f := wt)).mpr hasSum_wt
    simpa using this
  have hΦ1 : Φ0 1 = 1 := by
    have := hsum 1
    simp only [h1, mul_one] at this
    exact this.unique hwtC
  have hΦn : ‖Φ0‖ ≤ 1 := by
    have hb : ∀ n, ‖(wt n : ℂ) • ψ n‖ ≤ wt n := fun n => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt_pos n)]
      calc wt n * ‖ψ n‖ ≤ wt n * 1 := mul_le_mul_of_nonneg_left (hn n) (wt_pos n).le
        _ = wt n := mul_one _
    exact tsum_of_norm_bounded hasSum_wt hb
  have hterm : ∀ n y, 0 ≤ y → 0 ≤ (wt n : ℂ) * ψ n y := fun n y hy =>
    mul_nonneg (Complex.zero_le_real.mpr (wt_pos n).le) (state_nonneg _ (h1 n) (hn n) y hy)
  have hnn : ∀ y, 0 ≤ y → 0 ≤ Φ0 y := fun y hy => (hsum y).nonneg (fun n => hterm n y hy)
  have hzero : ∀ y, 0 ≤ y → Φ0 y = 0 → ∀ n, ψ n y = 0 := by
    intro y hy h0 n
    have hle : (wt n : ℂ) * ψ n y ≤ Φ0 y :=
      le_hasSum (hsum y) n (fun j _ => hterm j y hy)
    rw [h0] at hle
    have : (wt n : ℂ) * ψ n y = 0 := le_antisymm hle (hterm n y hy)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (Complex.ofReal_eq_zero.mp h) (wt_pos n).ne'
    · exact h
  let Φ : B →ₚ[ℂ] ℂ :=
    { toLinearMap := Φ0.toLinearMap
      monotone' := fun a b hab => by
        have := hnn (b - a) (sub_nonneg.mpr hab)
        show Φ0 a ≤ Φ0 b
        rw [map_sub] at this
        exact sub_nonneg.mp this }
  have hΦ : ∀ y, Φ y = Φ0 y := fun y => rfl
  let ζ : Φ.GNS := ((Φ.toPreGNS (1 : B) : Φ.PreGNS) : Φ.GNS)
  have hζ : ∀ b, ⟪ζ, Φ.gnsStarAlgHom b ζ⟫_ℂ = Φ b := by
    intro b
    have e : Φ.gnsStarAlgHom b ζ = ((Φ.toPreGNS b : Φ.PreGNS) : Φ.GNS) := by
      show Φ.gnsNonUnitalStarAlgHom b ζ = _
      rw [Φ.gnsNonUnitalStarAlgHom_apply_coe]
      simp
    rw [e]
    show ⟪((Φ.toPreGNS (1 : B) : Φ.PreGNS) : Φ.GNS), ((Φ.toPreGNS b : Φ.PreGNS) : Φ.GNS)⟫_ℂ = _
    rw [UniformSpace.Completion.inner_coe, preGNS_inner_def]
    simp
  refine ⟨Φ, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 : Φ0 (star a * a) = 0 := by
      have := hζ (star a * a)
      rw [map_mul, map_star, ha, star_zero, zero_mul, _root_.zero_apply,
        inner_zero_right] at this
      exact this.symm
    have hψ0 := hzero _ (star_mul_self_nonneg a) h0
    have hG : ∀ b : B, ‖b‖ ^ 2 ≤ ‖star b * b - star a * a‖ := by
      have hcl : IsClosed {b : B | ‖b‖ ^ 2 ≤ ‖star b * b - star a * a‖} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have hsub : Set.range u ⊆ {b : B | ‖b‖ ^ 2 ≤ ‖star b * b - star a * a‖} := by
        rintro _ ⟨n, rfl⟩
        have e : ‖u n‖ ^ 2 = ‖ψ n (star (u n) * u n - star a * a)‖ := by
          rw [map_sub, hψ0 n, sub_zero, hv n, Complex.norm_real, norm_norm,
            CStarRing.norm_star_mul_self, sq]
        show ‖u n‖ ^ 2 ≤ _
        rw [e]
        calc ‖ψ n (star (u n) * u n - star a * a)‖
            ≤ ‖ψ n‖ * ‖star (u n) * u n - star a * a‖ := (ψ n).le_opNorm _
          _ ≤ 1 * ‖star (u n) * u n - star a * a‖ := by gcongr; exact hn n
          _ = _ := one_mul _
      have := hcl.closure_subset_iff.mpr hsub
      rw [hu.closure_range] at this
      exact fun b => this (Set.mem_univ b)
    have := hG a
    rw [sub_self, norm_zero] at this
    have h2 : ‖a‖ ^ 2 = 0 := le_antisymm this (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h2)
  · have hc : Continuous (Φ.toPreGNS : B → Φ.PreGNS) := by
      refine AddMonoidHomClass.continuous_of_bound Φ.toPreGNS 1 (fun y => ?_)
      have h1' := preGNS_norm_sq Φ (Φ.toPreGNS y)
      simp only [ofPreGNS_toPreGNS] at h1'
      have h2 : ‖Φ.toPreGNS y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        have := congrArg (fun z : ℂ => ‖z‖) h1'
        simp only [norm_pow, Complex.norm_real, norm_norm] at this
        rw [this, hΦ]
        calc ‖Φ0 (star y * y)‖ ≤ ‖Φ0‖ * ‖star y * y‖ := Φ0.le_opNorm _
          _ ≤ 1 * ‖star y * y‖ := by gcongr
          _ = ‖y‖ ^ 2 := by rw [one_mul, CStarRing.norm_star_mul_self, sq]
      rw [one_mul]
      exact le_of_sq_le_sq h2 (norm_nonneg _)
    have hd : DenseRange (Φ.toPreGNS : B → Φ.PreGNS) :=
      (Φ.toPreGNS.surjective).denseRange
    have : TopologicalSpace.SeparableSpace Φ.PreGNS := hd.separableSpace hc
    infer_instance

end MO102903

theorem OMA.solution : type_of% @OMA.S_mo_102903.main := by
  intro A _ _
  let : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  have : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  have hsepU : TopologicalSpace.SeparableSpace (Unitization ℂ A) :=
    (Unitization.uniformEquivProd (𝕜 := ℂ) (A := A)).symm.surjective.denseRange.separableSpace
      (Unitization.uniformEquivProd (𝕜 := ℂ) (A := A)).symm.continuous
  obtain ⟨Φ, hinj, hsep⟩ := MO102903.exists_rep (B := Unitization ℂ A)
  let π : A →⋆ₙₐ[ℂ] (Φ.GNS →L[ℂ] Φ.GNS) :=
    (Φ.gnsStarAlgHom : Unitization ℂ A →⋆ₙₐ[ℂ] (Φ.GNS →L[ℂ] Φ.GNS)).comp
      (Unitization.inrNonUnitalStarAlgHom ℂ A)
  refine ⟨Φ.GNS, inferInstance, inferInstance, inferInstance, hsep, π, ?_⟩
  exact NonUnitalStarAlgHom.isometry π (hinj.comp Unitization.inr_injective)
