import OMAStatements.S_mo_456927

open OMA.S_mo_456927

namespace OMA.P456927

abbrev E := EuclideanSpace ℝ (Fin 3)

lemma pd_eq (i : Fin 3) (f : E → ℝ) (x : E) :
    pd i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

lemma pd_cont (i : Fin 3) {f : E → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (pd i f) := by
  have := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := EuclideanSpace.single i (1:ℝ)))
  exact this

lemma pd_cd (i : Fin 3) {f : E → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (pd i f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact h1.clm_apply contDiff_const

lemma pd_cs (i : Fin 3) {f : E → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (pd i f) :=
  hf.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)

lemma ibp (i : Fin 3) {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) :
    ∫ x, f x * pd i g x = -∫ x, pd i f x * g x := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := MeasureTheory.volume)
    (v := EuclideanSpace.single i 1)
    ((((pd_cont i hf).mul hg.continuous).integrable_of_hasCompactSupport
      ((pd_cs i hfc).mul_right)))
    ((hf.continuous.mul (pd_cont i hg)).integrable_of_hasCompactSupport (hfc.mul_right))
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (hfc.mul_right))
    (fun x _ => hfd x) (fun x _ => hgd x)

lemma pd_symm (i j : Fin 3) {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have key : ∀ a b : Fin 3, pd a (pd b f) x
      = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single b 1)) x (EuclideanSpace.single a 1) = _
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

lemma swap (i j : Fin 3) {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) :
    ∫ x, pd i f x * pd j g x = ∫ x, pd i g x * pd j f x := by
  have h1 := ibp i (f := f) (g := pd j g) (hf.of_le (by norm_num)) (pd_cd j hg) hfc
  have h2 := ibp j (f := f) (g := pd i g) (hf.of_le (by norm_num)) (pd_cd i hg) hfc
  have h3 : ∫ x, f x * pd i (pd j g) x = ∫ x, f x * pd j (pd i g) x := by
    congr 1; ext x; rw [pd_symm i j hg]
  rw [h3, h2] at h1
  have := neg_inj.mp h1
  rw [← this]
  congr 1; ext x; ring

lemma sq_zero {h : E → ℝ} (hc : Continuous h) (hs : HasCompactSupport h)
    (h0 : ∫ x, h x * h x = 0) : ∀ x, h x = 0 := by
  have hi : MeasureTheory.Integrable (fun x => h x * h x) :=
    (hc.mul hc).integrable_of_hasCompactSupport hs.mul_right
  have h1 := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (h x)) hi).mp h0
  have h2 : (fun x => h x * h x) = fun _ => (0:ℝ) :=
    (Continuous.ae_eq_iff_eq MeasureTheory.volume (hc.mul hc) continuous_const).mp h1
  intro x
  have := congrFun h2 x
  simpa using this

lemma const_zero {f : E → ℝ} (hd : Differentiable ℝ f) (hf : ∀ x, fderiv ℝ f x = 0)
    (hs : HasCompactSupport f) : ∀ x, f x = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hx⟩ := hne
  have hconst : ∀ y, f y = f x := fun y => is_const_of_fderiv_eq_zero hd hf y x
  have hsub : (Set.univ : Set E) ⊆ tsupport f := fun y _ =>
    subset_tsupport f (by simp [Function.mem_support, hconst y, hx])
  have hcomp : IsCompact (Set.univ : Set E) := hs.isCompact.of_isClosed_subset isClosed_univ hsub
  exact NoncompactSpace.noncompact_univ hcomp

lemma quad (A B C : E → ℝ)
    (iAA : MeasureTheory.Integrable (fun x => A x * A x))
    (iBB : MeasureTheory.Integrable (fun x => B x * B x))
    (iCC : MeasureTheory.Integrable (fun x => C x * C x))
    (iAB : MeasureTheory.Integrable (fun x => A x * B x))
    (iBC : MeasureTheory.Integrable (fun x => B x * C x))
    (iCA : MeasureTheory.Integrable (fun x => C x * A x))
    (h : ∫ x, (A x + B x + C x) * (A x + B x + C x) = 0) :
    (∫ x, A x * A x) + (∫ x, B x * B x) + (∫ x, C x * C x)
      + 2 * (∫ x, A x * B x) + 2 * (∫ x, B x * C x) + 2 * (∫ x, C x * A x) = 0 := by
  have e : (fun x => (A x + B x + C x) * (A x + B x + C x)) = fun x =>
      A x * A x + B x * B x + C x * C x + 2 * (A x * B x) + 2 * (B x * C x) + 2 * (C x * A x) := by
    ext x; ring
  rw [e] at h
  have i1 : MeasureTheory.Integrable (fun x => A x * A x + B x * B x) := iAA.add iBB
  have i2 : MeasureTheory.Integrable (fun x => A x * A x + B x * B x + C x * C x) := i1.add iCC
  have i3 : MeasureTheory.Integrable (fun x => A x * A x + B x * B x + C x * C x
      + 2 * (A x * B x)) := i2.add (iAB.const_mul 2)
  have i4 : MeasureTheory.Integrable (fun x => A x * A x + B x * B x + C x * C x
      + 2 * (A x * B x) + 2 * (B x * C x)) := i3.add (iBC.const_mul 2)
  rw [MeasureTheory.integral_add i4 (iCA.const_mul 2), MeasureTheory.integral_add i3 (iBC.const_mul 2),
    MeasureTheory.integral_add i2 (iAB.const_mul 2), MeasureTheory.integral_add i1 iCC,
    MeasureTheory.integral_add iAA iBB, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h
  exact h

lemma core (v : Fin 3 → E → ℝ) (hv : ∀ j, ContDiff ℝ 2 (v j)) (hc : ∀ j, HasCompactSupport (v j))
    (hdiv : ∀ x, ∑ a : Fin 3, pd a (v a) x = 0)
    (hcurl : ∀ (k : Fin 3) x, pd (k + 1) (v (k + 2)) x = pd (k + 2) (v (k + 1)) x) :
    ∀ j x, v j x = 0 := by
  have hint : ∀ i j k l : Fin 3, MeasureTheory.Integrable (fun x => pd i (v j) x * pd k (v l) x) :=
    fun i j k l => ((pd_cont i ((hv j).of_le (by norm_num))).mul
      (pd_cont k ((hv l).of_le (by norm_num)))).integrable_of_hasCompactSupport
      (pd_cs i (hc j)).mul_right
  have E : ∀ k : Fin 3, ∫ x, pd (k + 1) (v (k + 2)) x * pd (k + 1) (v (k + 2)) x
      = ∫ x, pd (k + 1) (v (k + 1)) x * pd (k + 2) (v (k + 2)) x := by
    intro k
    have h1 : ∫ x, pd (k + 1) (v (k + 2)) x * pd (k + 1) (v (k + 2)) x
        = ∫ x, pd (k + 1) (v (k + 2)) x * pd (k + 2) (v (k + 1)) x := by
      congr 1; ext x; rw [hcurl k x]
    rw [h1]
    exact swap (k + 1) (k + 2) (hv (k + 2)) (hv (k + 1)) (hc (k + 2))
  have E0 : ∫ x, pd 1 (v 2) x * pd 1 (v 2) x = ∫ x, pd 1 (v 1) x * pd 2 (v 2) x := E 0
  have E1 : ∫ x, pd 2 (v 0) x * pd 2 (v 0) x = ∫ x, pd 2 (v 2) x * pd 0 (v 0) x := E 1
  have E2 : ∫ x, pd 0 (v 1) x * pd 0 (v 1) x = ∫ x, pd 0 (v 0) x * pd 1 (v 1) x := E 2
  have hsum : ∫ x, (pd 0 (v 0) x + pd 1 (v 1) x + pd 2 (v 2) x) * (pd 0 (v 0) x + pd 1 (v 1) x + pd 2 (v 2) x) = 0 := by
    have : ∀ x, (pd 0 (v 0) x + pd 1 (v 1) x + pd 2 (v 2) x) = 0 := by
      intro x; have := hdiv x; simpa [Fin.sum_univ_three] using this
    simp [this]
  have q := quad (pd 0 (v 0)) (pd 1 (v 1)) (pd 2 (v 2)) (hint 0 0 0 0) (hint 1 1 1 1) (hint 2 2 2 2)
    (hint 0 0 1 1) (hint 1 1 2 2) (hint 2 2 0 0) hsum
  have n1 : ∀ i j : Fin 3, 0 ≤ ∫ x, pd i (v j) x * pd i (v j) x :=
    fun i j => MeasureTheory.integral_nonneg (fun x => mul_self_nonneg _)
  have c1 : ∀ i j : Fin 3, Continuous (pd i (v j)) := fun i j => pd_cont i ((hv j).of_le (by norm_num))
  have s1 : ∀ i j : Fin 3, HasCompactSupport (pd i (v j)) := fun i j => pd_cs i (hc j)
  have z00 := sq_zero (c1 0 0) (s1 0 0) (by linarith [n1 0 0, n1 1 1, n1 2 2, n1 1 2, n1 2 0, n1 0 1])
  have z11 := sq_zero (c1 1 1) (s1 1 1) (by linarith [n1 0 0, n1 1 1, n1 2 2, n1 1 2, n1 2 0, n1 0 1])
  have z22 := sq_zero (c1 2 2) (s1 2 2) (by linarith [n1 0 0, n1 1 1, n1 2 2, n1 1 2, n1 2 0, n1 0 1])
  have z12 := sq_zero (c1 1 2) (s1 1 2) (by linarith [n1 0 0, n1 1 1, n1 2 2, n1 1 2, n1 2 0, n1 0 1])
  have z20 := sq_zero (c1 2 0) (s1 2 0) (by linarith [n1 0 0, n1 1 1, n1 2 2, n1 1 2, n1 2 0, n1 0 1])
  have z01 := sq_zero (c1 0 1) (s1 0 1) (by linarith [n1 0 0, n1 1 1, n1 2 2, n1 1 2, n1 2 0, n1 0 1])
  have k0 : ∀ x, pd 1 (v 2) x = pd 2 (v 1) x := hcurl 0
  have k1 : ∀ x, pd 2 (v 0) x = pd 0 (v 2) x := hcurl 1
  have k2 : ∀ x, pd 0 (v 1) x = pd 1 (v 0) x := hcurl 2
  have z21 : ∀ x, pd 2 (v 1) x = 0 := fun x => by rw [← k0 x]; exact z12 x
  have z02 : ∀ x, pd 0 (v 2) x = 0 := fun x => by rw [← k1 x]; exact z20 x
  have z10 : ∀ x, pd 1 (v 0) x = 0 := fun x => by rw [← k2 x]; exact z01 x
  have all : ∀ i j : Fin 3, ∀ x, pd i (v j) x = 0 := by
    intro i j x
    fin_cases i <;> fin_cases j <;> simp [z00, z11, z22, z12, z20, z01, z21, z02, z10]
  intro j
  apply const_zero ((hv j).differentiable (by norm_num)) _ (hc j)
  intro x
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro i
  simpa [pd_eq] using all i j x

end OMA.P456927

theorem OMA.solution : type_of% @OMA.S_mo_456927.main := by
  intro p u hu hc hdiv hcurl I x
  have h := OMA.P456927.core (fun j => u (Fin.cons j (Fin.tail I))) (fun j => hu _) (fun j => hc _)
    (fun y => hdiv (Fin.tail I) y)
    (fun k y => by
      have := hcurl (Fin.cons k (Fin.tail I)) y
      exact sub_eq_zero.mp (by simpa [Fin.update_cons_zero] using this)) (I 0) x
  simpa using h
