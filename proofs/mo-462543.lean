import OMAStatements.S_mo_462543

open OMA.S_mo_462543
open scoped Quaternion

namespace Aux462543

section Abstract

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

lemma homotopic_mul {f₀ f₁ g₀ g₁ : C(X, G)} (hf : f₀.Homotopic f₁) (hg : g₀.Homotopic g₁) :
    (f₀ * g₀).Homotopic (f₁ * g₁) := by
  obtain ⟨F⟩ := hf
  obtain ⟨H⟩ := hg
  refine ⟨{ toFun := fun p => F p * H p
            continuous_toFun := F.continuous.mul H.continuous
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    simp
  · intro x
    simp

lemma homotopic_mul_const [PathConnectedSpace G] (f : C(X, G)) (c : G) :
    f.Homotopic (f * ContinuousMap.const X c) := by
  let γ : Path (1 : G) c := PathConnectedSpace.somePath 1 c
  refine ⟨{ toFun := fun p => f p.2 * γ p.1
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · exact (f.continuous.comp continuous_snd).mul (γ.continuous.comp continuous_fst)
  · intro x
    simp
  · intro x
    simp

lemma comm_of_pinch [PathConnectedSpace G] (a b : C(X, X)) (p q : X)
    (ha : a.Homotopic (ContinuousMap.id X)) (hb : b.Homotopic (ContinuousMap.id X))
    (hab : ∀ x, a x = p ∨ b x = q) (f g : C(X, G)) : (f * g).Homotopic (g * f) := by
  obtain ⟨f', hf'⟩ : ∃ f' : C(X, G), f' = f * ContinuousMap.const X (f p)⁻¹ := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : C(X, G), g' = g * ContinuousMap.const X (g q)⁻¹ := ⟨_, rfl⟩
  have hf1 : f.Homotopic f' := by
    rw [hf']
    exact homotopic_mul_const f _
  have hg1 : g.Homotopic g' := by
    rw [hg']
    exact homotopic_mul_const g _
  have hfp : f' p = 1 := by
    rw [hf']
    simp
  have hgq : g' q = 1 := by
    rw [hg']
    simp
  have h1 : (f'.comp a).Homotopic f' := by
    have := (ContinuousMap.Homotopic.refl f').comp ha
    simpa using this
  have h2 : (g'.comp b).Homotopic g' := by
    have := (ContinuousMap.Homotopic.refl g').comp hb
    simpa using this
  have hcomm : (f'.comp a) * (g'.comp b) = (g'.comp b) * (f'.comp a) := by
    ext x
    rcases hab x with h | h
    · simp [h, hfp]
    · simp [h, hgq]
  have h3 : (f * g).Homotopic (f' * g') := homotopic_mul hf1 hg1
  have h4 : (f' * g').Homotopic ((f'.comp a) * (g'.comp b)) :=
    homotopic_mul h1.symm h2.symm
  have h5 : ((g'.comp b) * (f'.comp a)).Homotopic (g' * f') := homotopic_mul h2 h1
  have h6 : (g' * f').Homotopic (g * f) := (homotopic_mul hg1 hf1).symm
  rw [hcomm] at h4
  exact h3.trans (h4.trans (h5.trans h6))

end Abstract

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def VV (e : E) (t : ℝ) (x : E) : E :=
  ((1 - t) * inner ℝ x e + t * (2 * max (inner ℝ x e) 0 - 1)) • e
    + ((1 - t) + t * max (inner ℝ x e) 0) • (x - inner ℝ x e • e)

lemma VV_ne {e x : E} (he : ‖e‖ = 1) (hx : ‖x‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    VV e t x ≠ 0 := by
  intro h
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = inner ℝ x e := ⟨_, rfl⟩
  have hs1 : |s| ≤ 1 := by
    have := abs_real_inner_le_norm x e
    rw [hx, he, ← hs] at this
    simpa using this
  have hVV : VV e t x = ((1 - t) * s + t * (2 * max s 0 - 1)) • e
      + ((1 - t) + t * max s 0) • (x - s • e) := by
    unfold VV
    rw [← hs]
  rw [hVV] at h
  have hw : inner ℝ (x - s • e) e = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, ← hs]
    simp
  have hw' : inner ℝ e (x - s • e) = 0 := by
    rw [real_inner_comm]
    exact hw
  have hww : ‖x - s • e‖ ^ 2 = 1 - s ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, he, hx, ← hs,
      Real.norm_eq_abs, sq_abs]
    ring
  have h1 : (1 - t) * s + t * (2 * max s 0 - 1) = 0 := by
    have := congrArg (fun v => inner ℝ v e) h
    simp only [inner_add_left, real_inner_smul_left, hw, real_inner_self_eq_norm_sq, he,
      inner_zero_left] at this
    linarith
  have h2 : ((1 - t) + t * max s 0) * (1 - s ^ 2) = 0 := by
    have := congrArg (fun v => inner ℝ v (x - s • e)) h
    simp only [inner_add_left, real_inner_smul_left, hw', real_inner_self_eq_norm_sq, hww,
      inner_zero_left] at this
    linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases le_total s 0 with hs0 | hs0
    · rw [max_eq_right hs0] at h3 h1
      have : t = 1 := by linarith
      subst this
      linarith
    · rw [max_eq_left hs0] at h3
      nlinarith
  · have hs2 : s = 1 ∨ s = -1 := by
      have : (s - 1) * (s + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h4 | h4
      · left
        linarith
      · right
        linarith
    rcases hs2 with h4 | h4
    · rw [h4] at h1
      norm_num at h1
    · rw [h4] at h1
      norm_num at h1
      linarith

lemma exists_pinch {e : E} (he : ‖e‖ = 1) :
    ∃ a : C(Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1),
      a.Homotopic (ContinuousMap.id _) ∧ ∀ x : Metric.sphere (0 : E) 1,
        inner ℝ (x : E) e ≤ 0 → (a x : E) = -e := by
  have hne : ∀ (p : unitInterval × Metric.sphere (0 : E) 1), VV e p.1 (p.2 : E) ≠ 0 := by
    intro p
    refine VV_ne he ?_ p.1.2.1 p.1.2.2
    simp
  have hcont : Continuous (fun p : unitInterval × Metric.sphere (0 : E) 1 =>
      VV e (p.1 : ℝ) (p.2 : E)) := by
    unfold VV
    fun_prop
  have hcont2 : Continuous (fun p : unitInterval × Metric.sphere (0 : E) 1 =>
      (‖VV e (p.1 : ℝ) (p.2 : E)‖)⁻¹ • VV e (p.1 : ℝ) (p.2 : E)) :=
    (hcont.norm.inv₀ (fun p => norm_ne_zero_iff.2 (hne p))).smul hcont
  have hmem : ∀ (p : unitInterval × Metric.sphere (0 : E) 1),
      (‖VV e (p.1 : ℝ) (p.2 : E)‖)⁻¹ • VV e (p.1 : ℝ) (p.2 : E) ∈ Metric.sphere (0 : E) 1 := by
    intro p
    have := norm_ne_zero_iff.2 (hne p)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    field_simp
  let F : C(unitInterval × Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1) :=
    ⟨fun p => ⟨_, hmem p⟩, Continuous.subtype_mk hcont2 hmem⟩
  have hV0 : ∀ x : Metric.sphere (0 : E) 1, VV e 0 (x : E) = (x : E) := by
    intro x
    unfold VV
    simp
  have hV1 : ∀ x : Metric.sphere (0 : E) 1, inner ℝ (x : E) e ≤ 0 → VV e 1 (x : E) = -e := by
    intro x hx
    unfold VV
    rw [max_eq_right hx]
    simp
  have hF0 : ∀ x : Metric.sphere (0 : E) 1, F (0, x) = x := by
    intro x
    apply Subtype.ext
    show (‖VV e ((0 : unitInterval) : ℝ) (x : E)‖)⁻¹ • VV e ((0 : unitInterval) : ℝ) (x : E) = x
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h0, hV0]
    have : ‖(x : E)‖ = 1 := by simp
    rw [this]
    simp
  let a : C(Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1) :=
    ⟨fun x => F (1, x), F.continuous.comp (Continuous.prodMk_right 1)⟩
  refine ⟨a, ?_, ?_⟩
  · refine ⟨(ContinuousMap.Homotopy.mk F ?_ ?_).symm⟩
    · intro x
      exact hF0 x
    · intro x
      rfl
  · intro x hx
    show (‖VV e ((1 : unitInterval) : ℝ) (x : E)‖)⁻¹ • VV e ((1 : unitInterval) : ℝ) (x : E) = -e
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1, hV1 x hx]
    simp [he]

end Sphere


lemma sphere_pc : PathConnectedSpace (Metric.sphere (0 : ℍ[ℝ]) 1) := by
  have h : 1 < Module.rank ℝ ℍ[ℝ] := by
    rw [Quaternion.rank_eq_four]
    norm_num
  exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere h 0 zero_le_one)

end Aux462543

open Aux462543 in
theorem OMA.solution : type_of% @OMA.S_mo_462543.main := by
  intro n f g
  have := sphere_pc
  set e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1 with he_def
  have he : ‖e‖ = 1 := by simp [he_def]
  have hne : ‖-e‖ = 1 := by simpa using he
  obtain ⟨a, ha, ha1⟩ := exists_pinch he
  obtain ⟨b, hb, hb1⟩ := exists_pinch hne
  refine comm_of_pinch a b ⟨-e, by simpa using he⟩ ⟨e, by simpa using he⟩ ha hb ?_ f g
  intro x
  rcases le_total (inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) e) 0 with h | h
  · left
    exact Subtype.ext (ha1 x h)
  · right
    apply Subtype.ext
    have h' : inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (-e) ≤ 0 := by
      rw [inner_neg_right]
      linarith
    have := hb1 x h'
    simpa using this
