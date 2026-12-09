import OMAStatements.S_mo_406661

open OMA.S_mo_406661
universe u v
open scoped lp

namespace OMA.S_mo_406661

lemma inner_lp_eq_tsum_star_mul {ι : Type u} (x y : ℓ²(ι, ℂ)) :
    inner ℂ x y = ∑' i, star (x i) * y i := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun i => RCLike.inner_apply' (x i) (y i)

lemma lp_norm_eq_one_of_tsum {ι : Type u} {x : ℓ²(ι, ℂ)}
    (h : ∑' i, ‖x i‖ ^ 2 = 1) : ‖x‖ = 1 := by
  have hx := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) x
  norm_num at hx
  rw [h] at hx
  nlinarith [norm_nonneg x]

lemma lp_tsum_norm_sq_eq_one {ι : Type u} {x : ℓ²(ι, ℂ)} (hx : ‖x‖ = 1) :
    ∑' i, ‖x i‖ ^ 2 = 1 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) x
  norm_num at h
  rw [hx] at h
  norm_num at h
  exact h.symm

end OMA.S_mo_406661

theorem OMA.solution : type_of% @OMA.S_mo_406661.main := by
  intro X f
  constructor
  · rintro ⟨hident, I, basis, c, hc_norm, hc_l2, hc_inner, hc_ray⟩
    classical
    let H := ℓ²(I, ℂ)
    let v : X → H := fun x => ⟨c x, (hc_l2 x).1⟩
    have hv_norm : ∀ x, ‖v x‖ = 1 := by
      intro x
      exact lp_norm_eq_one_of_tsum (hc_l2 x).2
    have hv_ne : ∀ x, v x ≠ 0 := by
      intro x h
      have := hv_norm x
      rw [h, norm_zero] at this
      norm_num at this
    have hv_f : ∀ x y, f x y = ‖inner ℂ (v x) (v y)‖ := by
      intro x y
      rw [hc_inner x y, inner_lp_eq_tsum_star_mul]
    have hv_parallel_eq : ∀ x y, (∃ a : ℂ, a ≠ 0 ∧ v x = a • v y) → x = y := by
      intro x y h
      rcases h with ⟨a, ha, hxy⟩
      have ha_norm : ‖a‖ = 1 := by
        have h' := congrArg norm hxy
        rw [norm_smul, hv_norm x, hv_norm y, mul_one] at h'
        exact h'.symm
      have hf : f x y = 1 := by
        rw [hv_f x y, hxy, inner_smul_left, inner_self_eq_norm_sq_to_K, hv_norm y]
        simp [ha_norm]
      exact (hident x y).mp hf
    have hray : ∀ z : UnitVec H, ∃ x, ∃ a : ℂ, a ≠ 0 ∧ (z : H) = a • v x := by
      intro z
      have hzmem : Memℓp (z : H) 2 := (z : H).2
      have hzsum : ∑' i, ‖(z : H) i‖ ^ 2 = 1 := lp_tsum_norm_sq_eq_one z.2
      rcases hc_ray (z : H) hzmem hzsum with ⟨x, hx⟩
      have hinner : ‖inner ℂ (v x) (z : H)‖ = 1 := by
        rw [inner_lp_eq_tsum_star_mul]
        exact hx
      have hz_ne : (z : H) ≠ 0 := by
        intro h
        have := z.2
        rw [h, norm_zero] at this
        norm_num at this
      have hprod : ‖inner ℂ (v x) (z : H)‖ = ‖v x‖ * ‖(z : H)‖ := by
        rw [hinner, hv_norm x, z.2, one_mul]
      exact ⟨x, (norm_inner_eq_norm_iff (hv_ne x) hz_ne).mp hprod⟩
    let p : UnitVec H → X := fun z => Classical.choose (hray z)
    have hp_spec : ∀ z : UnitVec H, ∃ a : ℂ, a ≠ 0 ∧ (z : H) = a • v (p z) :=
      fun z => Classical.choose_spec (hray z)
    have hp_v : ∀ x, p ⟨v x, hv_norm x⟩ = x := by
      intro x
      let z : UnitVec H := ⟨v x, hv_norm x⟩
      rcases hp_spec z with ⟨a, ha, hz⟩
      have hpar : v x = a • v (p z) := by
        simpa [z] using hz
      have hpx : x = p z := hv_parallel_eq x (p z) ⟨a, ha, hpar⟩
      simpa [z] using hpx.symm
    have hp_surj : Function.Surjective p := by
      intro x
      exact ⟨⟨v x, hv_norm x⟩, hp_v x⟩
    have hp_eq_iff : ∀ z w : UnitVec H,
        p z = p w ↔ ∃ a : ℂ, a ≠ 0 ∧ (w : H) = a • (z : H) := by
      intro z w
      constructor
      · intro hpz
        rcases hp_spec z with ⟨a, ha, hz⟩
        rcases hp_spec w with ⟨b, hb, hw⟩
        have hv_eq : v (p z) = v (p w) := by rw [hpz]
        have hzv : v (p z) = a⁻¹ • (z : H) := by
          rw [hz, inv_smul_smul₀ ha]
        refine ⟨b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), ?_⟩
        calc
          (w : H) = b • v (p w) := hw
          _ = b • v (p z) := by rw [hv_eq]
          _ = b • (a⁻¹ • (z : H)) := by rw [hzv]
          _ = (b * a⁻¹) • (z : H) := by rw [smul_smul]
      · rintro ⟨a, ha, hwz⟩
        rcases hp_spec z with ⟨az, haz, hz⟩
        rcases hp_spec w with ⟨bw, hbw, hw⟩
        have hpar : v (p w) = (bw⁻¹ * (a * az)) • v (p z) := by
          calc
            v (p w) = bw⁻¹ • (w : H) := by rw [hw, inv_smul_smul₀ hbw]
            _ = bw⁻¹ • (a • (z : H)) := by rw [hwz]
            _ = bw⁻¹ • (a • (az • v (p z))) := by rw [hz]
            _ = (bw⁻¹ * (a * az)) • v (p z) := by
              simp only [smul_smul]
        have hcoeff : bw⁻¹ * (a * az) ≠ 0 := by
          exact mul_ne_zero (inv_ne_zero hbw) (mul_ne_zero ha haz)
        have hpy : p w = p z := hv_parallel_eq (p w) (p z) ⟨_, hcoeff, hpar⟩
        exact hpy.symm
    have hp_inner : ∀ z w : UnitVec H, f (p z) (p w) = ‖inner ℂ (z : H) (w : H)‖ := by
      intro z w
      rcases hp_spec z with ⟨az, haz, hz⟩
      rcases hp_spec w with ⟨bw, hbw, hw⟩
      have haz_norm : ‖az‖ = 1 := by
        have h' := congrArg norm hz
        rw [norm_smul, hv_norm (p z), mul_one, z.2] at h'
        exact h'.symm
      have hbw_norm : ‖bw‖ = 1 := by
        have h' := congrArg norm hw
        rw [norm_smul, hv_norm (p w), mul_one, w.2] at h'
        exact h'.symm
      have hinner_zw : inner ℂ (z : H) (w : H) =
          star az * (bw * inner ℂ (v (p z)) (v (p w))) := by
        rw [hz, hw, inner_smul_left, inner_smul_right]
        simp [RCLike.star_def]
      calc
        f (p z) (p w) = ‖inner ℂ (v (p z)) (v (p w))‖ := hv_f _ _
        _ = ‖inner ℂ (z : H) (w : H)‖ := by
          rw [hinner_zw, norm_mul, norm_mul, norm_star, haz_norm, hbw_norm]
          simp
    refine ⟨H, inferInstance, inferInstance, inferInstance, p, ?_, ?_⟩
    · refine ⟨hp_surj, hp_inner, ?_⟩
      intro z w
      exact hp_eq_iff z w
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro x y
        constructor
        · rw [hv_f x y]
          exact norm_nonneg _
        · rw [hv_f x y]
          calc
            ‖inner ℂ (v x) (v y)‖ ≤ ‖v x‖ * ‖v y‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [hv_norm x, hv_norm y, mul_one]
      · intro x y
        rw [hv_f x y, hv_f y x, norm_inner_symm]
      · intro x y
        exact hident x y
      · intro x y hxy a b ha hb hab
        have horth : inner ℂ (v x) (v y) = 0 := by
          have h := hv_f x y
          rw [hxy] at h
          exact norm_eq_zero.mp h.symm
        have horth' : inner ℂ (v y) (v x) = 0 := by
          have h := inner_conj_symm (𝕜 := ℂ) (x := v y) (y := v x)
          rw [horth] at h
          simpa using h.symm
        let d : H := (a : ℂ) • v x + (b : ℂ) • v y
        have hd_orth : inner ℂ ((a : ℂ) • v x) ((b : ℂ) • v y) = 0 := by
          simp [horth]
        have hd_sq : ‖d‖ ^ 2 = 1 := by
          have hmul : ‖d‖ * ‖d‖ = a * a + b * b := by
            rw [show d = (a : ℂ) • v x + (b : ℂ) • v y from rfl,
              norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hd_orth]
            rw [norm_smul, norm_smul, hv_norm x, hv_norm y]
            simp [abs_of_nonneg ha.1, abs_of_nonneg hb.1]
          rw [pow_two]
          nlinarith [hmul, hab]
        have hd_norm : ‖d‖ = 1 := by
          nlinarith [norm_nonneg d, hd_sq]
        have hd_mem : Memℓp d 2 := d.2
        have hd_sum : ∑' i, ‖d i‖ ^ 2 = 1 := lp_tsum_norm_sq_eq_one hd_norm
        rcases hc_ray d hd_mem hd_sum with ⟨z, hz⟩
        have hzinner : ‖inner ℂ (v z) d‖ = 1 := by
          rw [inner_lp_eq_tsum_star_mul]
          exact hz
        have hzinner' : ‖inner ℂ d (v z)‖ = 1 := by
          rw [norm_inner_symm]
          exact hzinner
        have hd_ne : d ≠ 0 := by
          intro h
          rw [h, norm_zero] at hd_norm
          norm_num at hd_norm
        have hprod : ‖inner ℂ d (v z)‖ = ‖d‖ * ‖v z‖ := by
          rw [hzinner', hd_norm, hv_norm z, one_mul]
        rcases (norm_inner_eq_norm_iff hd_ne (hv_ne z)).mp hprod with ⟨r, hr, hr_eq⟩
        have hr_norm : ‖r‖ = 1 := by
          have h' := congrArg norm hr_eq
          rw [norm_smul, hd_norm, hv_norm z, mul_one] at h'
          exact h'.symm
        have hx_d : inner ℂ (v x) d = (a : ℂ) := by
          rw [show d = (a : ℂ) • v x + (b : ℂ) • v y from rfl,
            inner_add_right, inner_smul_right, inner_smul_right,
            inner_self_eq_norm_sq_to_K, hv_norm x, horth]
          simp
        have hy_d : inner ℂ (v y) d = (b : ℂ) := by
          rw [show d = (a : ℂ) • v x + (b : ℂ) • v y from rfl,
            inner_add_right, inner_smul_right, inner_smul_right,
            horth', inner_self_eq_norm_sq_to_K, hv_norm y]
          simp
        refine ⟨z, ?_, ?_⟩
        · calc
            f x z = ‖inner ℂ (v x) (v z)‖ := hv_f x z
            _ = ‖inner ℂ (v x) (r • d)‖ := by rw [hr_eq]
            _ = ‖r * inner ℂ (v x) d‖ := by rw [inner_smul_right]
            _ = a := by
              rw [hx_d, norm_mul, hr_norm]
              simp [abs_of_nonneg ha.1]
        · calc
            f y z = ‖inner ℂ (v y) (v z)‖ := hv_f y z
            _ = ‖inner ℂ (v y) (r • d)‖ := by rw [hr_eq]
            _ = ‖r * inner ℂ (v y) d‖ := by rw [inner_smul_right]
            _ = b := by
              rw [hy_d, norm_mul, hr_norm]
              simp [abs_of_nonneg hb.1]
  · rintro ⟨H, hH, hI, hC, p, hrep, hray⟩
    letI : NormedAddCommGroup H := hH
    letI : InnerProductSpace ℂ H := hI
    letI : CompleteSpace H := hC
    classical
    rcases exists_hilbertBasis ℂ H with ⟨w, b, hb_coe⟩
    let basis : w → X := fun i => p ⟨b i, b.orthonormal.norm_eq_one i⟩
    let u : X → UnitVec H := fun x => Classical.choose (hrep.1 x)
    have hu_spec : ∀ x, p (u x) = x := fun x => Classical.choose_spec (hrep.1 x)
    let c : X → w → ℂ := fun x i => inner ℂ (b i) (u x : H)
    have hc_eq : ∀ x, c x = (b.repr (u x : H) : w → ℂ) := by
      intro x
      funext i
      exact (HilbertBasis.repr_apply_apply b (u x : H) i).symm
    have hc_norm : ∀ x i, ‖c x i‖ = f (basis i) x := by
      intro x i
      have h := hrep.2.1 (⟨b i, b.orthonormal.norm_eq_one i⟩) (u x)
      rw [hu_spec x] at h
      simpa [basis, c] using h.symm
    have hc_mem : ∀ x, Memℓp (c x) 2 := by
      intro x
      rw [hc_eq x]
      exact (b.repr (u x : H)).2
    have hc_sum : ∀ x, ∑' i, ‖c x i‖ ^ 2 = 1 := by
      intro x
      rw [hc_eq x]
      apply lp_tsum_norm_sq_eq_one
      rw [b.repr.norm_map, (u x).2]
    have hc_inner : ∀ x y, f x y = ‖∑' i, star (c x i) * c y i‖ := by
      intro x y
      have hsum : ∑' i, star (c x i) * c y i = inner ℂ (u x : H) (u y : H) := by
        calc
          ∑' i, star (c x i) * c y i
              = ∑' i, inner ℂ (u x : H) (b i) * inner ℂ (b i) (u y : H) := by
                apply tsum_congr
                intro i
                simp [c]
          _ = inner ℂ (u x : H) (u y : H) := b.tsum_inner_mul_inner _ _
      calc
        f x y = f (p (u x)) (p (u y)) := by rw [hu_spec x, hu_spec y]
        _ = ‖inner ℂ (u x : H) (u y : H)‖ := hrep.2.1 _ _
        _ = ‖∑' i, star (c x i) * c y i‖ := by rw [hsum]
    have hc_ray : ∀ d : w → ℂ, Memℓp d 2 → (∑' i, ‖d i‖ ^ 2) = 1 →
        ∃ x, ‖∑' i, star (c x i) * d i‖ = 1 := by
      intro d hdmem hdsum
      let dlp : ℓ²(w, ℂ) := ⟨d, hdmem⟩
      have hd_norm : ‖dlp‖ = 1 := lp_norm_eq_one_of_tsum hdsum
      let e : H := b.repr.symm dlp
      have he_norm : ‖e‖ = 1 := by
        rw [← b.repr.norm_map e, show b.repr e = dlp by simp [e], hd_norm]
      let ue : UnitVec H := ⟨e, he_norm⟩
      let x : X := p ue
      have hrepr_ue : b.repr (ue : H) = dlp := by
        simp [ue, e]
      have hd_eq : d = (b.repr (ue : H) : w → ℂ) := by
        funext i
        have h := congrArg (fun g : ℓ²(w, ℂ) => (g : w → ℂ) i) hrepr_ue
        simpa [dlp] using h.symm
      have hsum : ∑' i, star (c x i) * d i = inner ℂ (u x : H) (ue : H) := by
        calc
          ∑' i, star (c x i) * d i
              = ∑' i, star ((b.repr (u x : H) : w → ℂ) i) *
                  ((b.repr (ue : H) : w → ℂ) i) := by rw [hc_eq x, hd_eq]
          _ = inner ℂ (b.repr (u x : H)) (b.repr (ue : H)) := by
                rw [inner_lp_eq_tsum_star_mul]
          _ = inner ℂ (u x : H) (ue : H) := b.repr.inner_map_map _ _
      have hp_eq : p (u x) = p ue := by
        rw [hu_spec x]
      rcases (hrep.2.2 (u x) ue).mp hp_eq with ⟨r, hr, hux⟩
      have hr_norm : ‖r‖ = 1 := by
        have h' := congrArg norm hux
        rw [norm_smul, (u x).2, ue.2, mul_one] at h'
        exact h'.symm
      have hinner_norm : ‖inner ℂ (u x : H) (ue : H)‖ = 1 := by
        rw [hux, inner_smul_right, inner_self_eq_norm_sq_to_K, (u x).2]
        simp [hr_norm]
      refine ⟨x, ?_⟩
      rw [hsum, hinner_norm]
    exact ⟨hray.2.2.1, ⟨w, basis, c, hc_norm, fun x => ⟨hc_mem x, hc_sum x⟩, hc_inner, hc_ray⟩⟩
