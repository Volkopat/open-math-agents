import OMAStatements.S_mo_488999

open OMA.S_mo_488999

noncomputable section

def Uf (L x : ℝ) : ℝ := min (1/2 - 1/L + 2*x) (1/2 - (L-2)/(L-1) * (x - 1/(2*L)))

def Hf (L x : ℝ) : ℝ := if x ≤ 1/2 then Uf L x else 1/2 - Uf L (x - 1/2)

lemma Uf_cont (L : ℝ) : Continuous (Uf L) := by
  unfold Uf; fun_prop

lemma Uf_zero (L : ℝ) (hL : 4 ≤ L) : Uf L 0 = 1/2 - 1/L := by
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  unfold Uf
  have : 0 ≤ (L-2)/(L-1) * (1/(2*L)) := by
    have : 0 ≤ (L-2)/(L-1) := by apply div_nonneg <;> linarith
    positivity
  have hpos : 0 < 1/L := by positivity
  have e : (L-2)/(L-1) * (0 - 1/(2*L)) = -((L-2)/(L-1) * (1/(2*L))) := by ring
  have h : (1/2 - 1/L + 2*0) ≤ 1/2 - (L-2)/(L-1) * (0 - 1/(2*L)) := by rw [e]; linarith
  rw [min_eq_left h]; ring

lemma Uf_half (L : ℝ) (hL : 4 ≤ L) : Uf L (1/2) = 1/L := by
  have hL0 : 0 < L := by linarith
  have hL1 : L - 1 ≠ 0 := by intro h; linarith
  unfold Uf
  have h2 : 1/2 - (L-2)/(L-1) * (1/2 - 1/(2*L)) = 1/L := by
    field_simp; ring
  rw [h2]
  apply min_eq_right
  have : 1 / L ≤ 1/4 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  linarith

lemma Uf_delta (L : ℝ) (hL : 4 ≤ L) : Uf L (1/(2*L)) = 1/2 := by
  have hL0 : 0 < L := by linarith
  unfold Uf
  have : 2 * (1/(2*L)) = 1/L := by field_simp
  rw [this]
  simp

lemma Hf_cont (L : ℝ) (hL : 4 ≤ L) : Continuous (Hf L) := by
  unfold Hf
  apply Continuous.if_le (Uf_cont L) (by have := Uf_cont L; fun_prop) continuous_id continuous_const
  intro x hx
  simp only [id] at hx
  have h0 := Uf_zero L hL
  have h1 := Uf_half L hL
  have : x - 1/2 = 0 := by rw [hx]; norm_num
  rw [this, h0, hx, h1]
  ring

lemma Hf_zero_one (L : ℝ) (hL : 4 ≤ L) : Hf L 0 = Hf L 1 := by
  unfold Hf
  rw [if_pos (by norm_num), if_neg (by norm_num)]
  have h0 := Uf_zero L hL
  have h1 := Uf_half L hL
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, h0, h1]

lemma Hf_second (L : ℝ) (hL : 4 ≤ L) (x : ℝ) (hx : 1/2 ≤ x) : Hf L x = 1/2 - Uf L (x - 1/2) := by
  unfold Hf
  by_cases h : x ≤ 1/2
  · have hx2 : x = 1/2 := le_antisymm h hx
    rw [if_pos h, hx2, show (1/2:ℝ) - 1/2 = 0 by norm_num, Uf_zero L hL, Uf_half L hL]
    ring
  · rw [if_neg h]

lemma Hf_first (L : ℝ) (x : ℝ) (hx : x ≤ 1/2) : Hf L x = Uf L x := by
  unfold Hf; rw [if_pos hx]

lemma Uf_le_half (L : ℝ) (hL : 4 ≤ L) (x : ℝ) : Uf L x ≤ 1/2 := by
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  have hρ : 0 ≤ (L-2)/(L-1) := by apply div_nonneg <;> linarith
  have hL' : 0 < 1/L := by positivity
  unfold Uf
  by_cases h : x ≤ 1/(2*L)
  · apply min_le_of_left_le
    have : 2 * (1/(2*L)) = 1/L := by field_simp
    linarith
  · apply min_le_of_right_le
    push Not at h
    have := mul_nonneg hρ (sub_nonneg.2 h.le)
    linarith

lemma Uf_ge (L : ℝ) (hL : 4 ≤ L) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1/2) : 1/L ≤ Uf L x := by
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  have hL' : 1/L ≤ 1/4 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hρ : 0 ≤ (L-2)/(L-1) := by apply div_nonneg <;> linarith
  unfold Uf
  apply le_min
  · linarith
  · have hδ : 1/2 - (L-2)/(L-1) * (1/2 - 1/(2*L)) = 1/L := by
      field_simp; ring
    have hδ0 : 0 ≤ 1/(2*L) := by positivity
    -- Q is decreasing on [0, 1/2]
    have : (L-2)/(L-1) * (1/2 - 1/(2*L)) ≥ (L-2)/(L-1) * (x - 1/(2*L)) := by
      apply mul_le_mul_of_nonneg_left _ hρ; linarith
    linarith


lemma Uf_eq_P (L : ℝ) (hL : 4 ≤ L) (x : ℝ) (hx : x ≤ 1/(2*L)) : Uf L x = 1/2 - 1/L + 2*x := by
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  have hρ : 0 ≤ (L-2)/(L-1) := by apply div_nonneg <;> linarith
  have h2 : 2 * (1/(2*L)) = 1/L := by field_simp
  have := mul_nonneg hρ (sub_nonneg.2 hx)
  unfold Uf
  apply min_eq_left
  nlinarith

lemma Uf_eq_Q (L : ℝ) (hL : 4 ≤ L) (x : ℝ) (hx : 1/(2*L) ≤ x) :
    Uf L x = 1/2 - (L-2)/(L-1) * (x - 1/(2*L)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  have hρ : 0 ≤ (L-2)/(L-1) := by apply div_nonneg <;> linarith
  have h2 : 2 * (1/(2*L)) = 1/L := by field_simp
  have := mul_nonneg hρ (sub_nonneg.2 hx)
  have hp : 0 < 1/L := by positivity
  unfold Uf
  apply min_eq_right
  nlinarith

lemma Uf_pair_le (L : ℝ) (hL : 4 ≤ L) (x y : ℝ) (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    |Uf L x - Uf L y| ≤ max (1/L) ((L-2)/(L-1) * (y - x)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  have hρ : 0 ≤ (L-2)/(L-1) := by apply div_nonneg <;> linarith
  have h2 : 2 * (1/(2*L)) = 1/L := by field_simp
  have hp : 0 < 1/L := by positivity
  have hM1 : 1/L ≤ max (1/L) ((L-2)/(L-1) * (y - x)) := le_max_left _ _
  have hM2 : (L-2)/(L-1) * (y - x) ≤ max (1/L) ((L-2)/(L-1) * (y - x)) := le_max_right _ _
  by_cases hyd : y ≤ 1/(2*L)
  · rw [Uf_eq_P L hL x (by linarith), Uf_eq_P L hL y hyd, abs_le]
    constructor <;> nlinarith
  · push Not at hyd
    by_cases hxd : 1/(2*L) ≤ x
    · rw [Uf_eq_Q L hL x hxd, Uf_eq_Q L hL y hyd.le, abs_le]
      constructor <;> nlinarith
    · push Not at hxd
      rw [Uf_eq_P L hL x hxd.le, Uf_eq_Q L hL y hyd.le, abs_le]
      have h3 : (L-2)/(L-1) * (y - 1/(2*L)) ≤ (L-2)/(L-1) * (y - x) :=
        mul_le_mul_of_nonneg_left (by linarith) hρ
      have h4 : 0 ≤ (L-2)/(L-1) * (y - 1/(2*L)) := mul_nonneg hρ (by linarith)
      constructor <;> nlinarith

lemma Uf_pair (L : ℝ) (hL : 4 ≤ L) (x y : ℝ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    |Uf L x - Uf L y| ≤ max (1/L) ((L-2)/(L-1) * |x - y|) := by
  rcases le_total x y with h | h
  · have e : |x - y| = y - x := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [e]; exact Uf_pair_le L hL x y hx0 h
  · have e : |x - y| = x - y := abs_of_nonneg (by linarith)
    rw [e, abs_sub_comm]; exact Uf_pair_le L hL y x hy0 h

lemma Hf_pair (L : ℝ) (hL : 4 ≤ L) (x y : ℝ) (hxy : (x ∈ Set.Icc (0:ℝ) (1/2) ∧ y ∈ Set.Icc (0:ℝ) (1/2)) ∨
    (x ∈ Set.Icc (1/2:ℝ) 1 ∧ y ∈ Set.Icc (1/2:ℝ) 1)) :
    |Hf L x - Hf L y| ≤ max (1/L) ((L-2)/(L-1) * |x - y|) := by
  rcases hxy with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  · rw [Hf_first L x hx1, Hf_first L y hy1]
    exact Uf_pair L hL x y hx0 hy0
  · rw [Hf_second L hL x hx0, Hf_second L hL y hy0]
    have := Uf_pair L hL (x - 1/2) (y - 1/2) (by linarith) (by linarith)
    have e : |(1/2 - Uf L (x - 1/2)) - (1/2 - Uf L (y - 1/2))| = |Uf L (x - 1/2) - Uf L (y - 1/2)| := by
      rw [← abs_neg]; congr 1; ring
    rw [e]
    have e2 : x - 1/2 - (y - 1/2) = x - y := by ring
    rwa [e2] at this

lemma Hf_range (L : ℝ) (hL : 4 ≤ L) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ Hf L x ∧ Hf L x ≤ 1/2 := by
  have hL0 : 0 < L := by linarith
  have hp : 0 < 1/L := by positivity
  have hp4 : 1/L ≤ 1/4 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  by_cases h : x ≤ 1/2
  · rw [Hf_first L x h]
    have := Uf_ge L hL x hx0 h
    have := Uf_le_half L hL x
    constructor <;> linarith
  · push Not at h
    rw [Hf_second L hL x h.le]
    have := Uf_ge L hL (x - 1/2) (by linarith) (by linarith)
    have := Uf_le_half L hL (x - 1/2)
    constructor <;> linarith

lemma Hf_surj (L : ℝ) (hL : 4 ≤ L) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1/2) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, Hf L x = t := by
  have hL0 : 0 < L := by linarith
  have hp : 0 < 1/L := by positivity
  have hp4 : 1/L ≤ 1/4 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hδ : 1/(2*L) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ0 : 0 < 1/(2*L) := by positivity
  have key : ∀ v : ℝ, 1/L ≤ v → v ≤ 1/2 → ∃ s ∈ Set.Icc (1/(2*L)) (1/2), Uf L s = v := by
    intro v hv1 hv2
    have := intermediate_value_Icc' hδ (Uf_cont L).continuousOn
    rw [Uf_delta L hL, Uf_half L hL] at this
    exact this ⟨hv1, hv2⟩
  by_cases h : 1/L ≤ t
  · obtain ⟨s, hs, hsv⟩ := key t h ht1
    refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    rw [Hf_first L s hs.2, hsv]
  · push Not at h
    obtain ⟨s, hs, hsv⟩ := key (1/2 - t) (by linarith) (by linarith)
    refine ⟨s + 1/2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    rw [Hf_second L hL _ (by linarith [hs.1]), show s + 1/2 - 1/2 = s by ring, hsv]
    ring


abbrev Tc := AddCircle (1:ℝ)

def ff (L : ℝ) : Tc → Tc := AddCircle.liftIco 1 0 (fun x : ℝ => ((Hf L x : ℝ) : Tc))

def gg (L : ℝ) : Tc → Tc := fun z => ff L z + ((1/2 : ℝ) : Tc)

lemma ff_cont (L : ℝ) (hL : 4 ≤ L) : Continuous (ff L) := by
  unfold ff
  apply AddCircle.liftIco_continuous
  · rw [zero_add, Hf_zero_one L hL]
  · exact ((AddCircle.continuous_mk' 1).comp (Hf_cont L hL)).continuousOn

lemma gg_cont (L : ℝ) (hL : 4 ≤ L) : Continuous (gg L) := by
  unfold gg
  exact (ff_cont L hL).add continuous_const

lemma ff_coe (L : ℝ) (hL : 4 ≤ L) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ff L (x : Tc) = ((Hf L x : ℝ) : Tc) := by
  unfold ff
  rcases hx.2.eq_or_lt with h | h
  · have h1 : ((x : ℝ) : Tc) = ((0:ℝ) : Tc) := by
      rw [h]; simp
    rw [h1, AddCircle.liftIco_coe_apply (by simp), h, ← Hf_zero_one L hL]
  · rw [AddCircle.liftIco_coe_apply (by simp [hx.1, h])]

lemma coe_fract (r : ℝ) : ((Int.fract r : ℝ) : Tc) = (r : Tc) := by
  rw [Int.fract, AddCircle.coe_sub]
  have : ((⌊r⌋ : ℝ) : Tc) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨⌊r⌋, by simp⟩
  rw [this, sub_zero]

def Good (S : Set Tc) (D : ℝ) : Prop :=
  ∃ X : Set ℝ, (X ⊆ Set.Icc 0 (1/2) ∨ X ⊆ Set.Icc (1/2) 1) ∧ (∀ x ∈ X, ∀ y ∈ X, |x - y| ≤ D) ∧
    S ⊆ (fun x : ℝ => (x : Tc)) '' X

def Core (S : Set Tc) (D : ℝ) : Prop :=
  ∃ X : Set ℝ, X ⊆ Set.Icc 0 (1/2) ∧ (∀ x ∈ X, ∀ y ∈ X, |x - y| ≤ D) ∧
    S ⊆ (fun x : ℝ => (x : Tc)) '' X

lemma Core.good {S : Set Tc} {D : ℝ} (h : Core S D) : Good S D := by
  obtain ⟨X, h1, h2, h3⟩ := h
  exact ⟨X, Or.inl h1, h2, h3⟩

lemma Core.shift {S : Set Tc} {D : ℝ} (h : Core S D) :
    Good ((fun z : Tc => z + ((1/2 : ℝ) : Tc)) '' S) D := by
  obtain ⟨X, h1, h2, h3⟩ := h
  refine ⟨(fun t : ℝ => t + 1/2) '' X, Or.inr ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have := h1 hx
    constructor <;> simp only [] <;> linarith [this.1, this.2]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have := h2 x hx y hy
    rwa [add_sub_add_right_eq_sub]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h3 hz
    exact ⟨x + 1/2, ⟨x, hx, rfl⟩, by simp⟩

lemma Good.mono {S : Set Tc} {D D' : ℝ} (h : Good S D) (hD : D ≤ D') : Good S D' := by
  obtain ⟨X, h1, h2, h3⟩ := h
  exact ⟨X, h1, fun x hx y hy => (h2 x hx y hy).trans hD, h3⟩

lemma Good.core_f (L : ℝ) (hL : 4 ≤ L) {S : Set Tc} {D : ℝ} (h : Good S D) :
    Core (ff L '' S) (max (1/L) ((L-2)/(L-1) * D)) := by
  have hL1 : 0 < L - 1 := by linarith
  have hρ : 0 ≤ (L-2)/(L-1) := by apply div_nonneg <;> linarith
  obtain ⟨X, hX, hpair, hS⟩ := h
  have hX01 : X ⊆ Set.Icc 0 1 := by
    rcases hX with h | h
    · exact h.trans (Set.Icc_subset_Icc le_rfl (by norm_num))
    · exact h.trans (Set.Icc_subset_Icc (by norm_num) le_rfl)
  refine ⟨Hf L '' X, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Hf_range L hL x (hX01 hx).1 (hX01 hx).2
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hp : (x ∈ Set.Icc (0:ℝ) (1/2) ∧ y ∈ Set.Icc (0:ℝ) (1/2)) ∨
        (x ∈ Set.Icc (1/2:ℝ) 1 ∧ y ∈ Set.Icc (1/2:ℝ) 1) := by
      rcases hX with h | h
      · exact Or.inl ⟨h hx, h hy⟩
      · exact Or.inr ⟨h hx, h hy⟩
    refine (Hf_pair L hL x y hp).trans ?_
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (hpair x hx y hy) hρ)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hS hz
    exact ⟨Hf L x, ⟨x, hx, rfl⟩, (ff_coe L hL x (hX01 hx)).symm⟩

lemma core_base (L : ℝ) (hL : 4 ≤ L) : Core (Set.range (ff L)) (1/2) := by
  refine ⟨Hf L '' Set.Icc 0 1, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Hf_range L hL x hx.1 hx.2
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h1 := Hf_range L hL x hx.1 hx.2
    have h2 := Hf_range L hL y hy.1 hy.2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rintro _ ⟨z, rfl⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hf : Int.fract r ∈ Set.Icc (0:ℝ) 1 := ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
    refine ⟨Hf L (Int.fract r), ⟨_, hf, rfl⟩, ?_⟩
    have : ((r : ℝ) : Tc) = ((Int.fract r : ℝ) : Tc) := (coe_fract r).symm
    show ((Hf L (Int.fract r) : ℝ) : Tc) = ff L (QuotientAddGroup.mk r)
    rw [show (QuotientAddGroup.mk r : Tc) = ((r:ℝ) : Tc) from rfl, this, ff_coe L hL _ hf]

lemma Good.diam_le {S : Set Tc} {D : ℝ} (h : Good S D) (hD : 0 ≤ D) : Metric.diam S ≤ D := by
  obtain ⟨X, _, hpair, hS⟩ := h
  apply Metric.diam_le_of_forall_dist_le hD
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := hS ha
  obtain ⟨y, hy, rfl⟩ := hS hb
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
  rw [Real.norm_eq_abs]
  exact hpair x hx y hy


lemma Good.step_f (L : ℝ) (hL : 4 ≤ L) {S : Set Tc} {D : ℝ} (h : Good S D) :
    Good (ff L '' S) (max (1/L) ((L-2)/(L-1) * D)) :=
  (h.core_f L hL).good

lemma Good.step_g (L : ℝ) (hL : 4 ≤ L) {S : Set Tc} {D : ℝ} (h : Good S D) :
    Good (gg L '' S) (max (1/L) ((L-2)/(L-1) * D)) := by
  have : gg L '' S = (fun z : Tc => z + ((1/2 : ℝ) : Tc)) '' (ff L '' S) := by
    rw [Set.image_image]; rfl
  rw [this]
  exact (h.core_f L hL).shift

lemma base_f (L : ℝ) (hL : 4 ≤ L) : Good (Set.range (ff L)) (1/2) := (core_base L hL).good

lemma base_g (L : ℝ) (hL : 4 ≤ L) : Good (Set.range (gg L)) (1/2) := by
  have : Set.range (gg L) = (fun z : Tc => z + ((1/2 : ℝ) : Tc)) '' (Set.range (ff L)) := by
    rw [← Set.range_comp]; rfl
  rw [this]
  exact (core_base L hL).shift

lemma alg_max (A ρ B : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hA : 0 ≤ A) :
    max A (ρ * max A B) ≤ max A (ρ * B) := by
  refine max_le (le_max_left _ _) ?_
  rw [mul_max_of_nonneg _ _ h0]
  refine max_le ?_ (le_max_right _ _)
  exact le_trans (by nlinarith) (le_max_left _ _)

lemma word_good (L : ℝ) (hL : 4 ≤ L) (s : List Bool) (hs : s ≠ []) :
    Good (Set.range (compWord (ff L) (gg L) s))
      (max (1/L) (((L-2)/(L-1)) ^ (s.length - 1) / 2)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  have hρ : 0 ≤ (L-2)/(L-1) := by apply div_nonneg <;> linarith
  have hρ1 : (L-2)/(L-1) ≤ 1 := by rw [div_le_one hL1]; linarith
  have hA : 0 ≤ 1/L := by positivity
  induction s with
  | nil => exact absurd rfl hs
  | cons b t ih =>
    by_cases ht : t = []
    · subst ht
      have : (max (1/L) (((L-2)/(L-1)) ^ (([b] : List Bool).length - 1) / 2)) ≥ 1/2 := by
        simp
      refine Good.mono ?_ this
      cases b
      · simpa [compWord] using base_g L hL
      · simpa [compWord] using base_f L hL
    · have h1 := ih ht
      obtain ⟨k, hk⟩ : ∃ k, t.length = k + 1 := by
        refine ⟨t.length - 1, ?_⟩
        have : 0 < t.length := List.length_pos_iff.2 ht
        omega
      rw [hk] at h1
      have h2 : Set.range (compWord (ff L) (gg L) (b :: t)) =
          (if b then ff L else gg L) '' Set.range (compWord (ff L) (gg L) t) := by
        rw [← Set.range_comp]; rfl
      rw [h2]
      have hlen : (b :: t).length - 1 = k + 1 := by simp [hk]
      rw [hlen]
      have h3 : Good ((if b then ff L else gg L) '' Set.range (compWord (ff L) (gg L) t))
          (max (1/L) ((L-2)/(L-1) * max (1/L) (((L-2)/(L-1)) ^ (k + 1 - 1) / 2))) := by
        cases b
        · simpa using Good.step_g L hL h1
        · simpa using Good.step_f L hL h1
      refine h3.mono ((alg_max _ _ _ hρ hρ1 hA).trans (le_of_eq ?_))
      congr 1
      simp only [Nat.add_sub_cancel]
      ring

lemma ff_gg_cover (L : ℝ) (hL : 4 ≤ L) : Set.range (ff L) ∪ Set.range (gg L) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hz : (QuotientAddGroup.mk r : Tc) = ((Int.fract r : ℝ) : Tc) := (coe_fract r).symm
  have f0 := Int.fract_nonneg r
  have f1 := Int.fract_lt_one r
  rw [hz]
  by_cases h : Int.fract r ≤ 1/2
  · obtain ⟨x, hx, hxv⟩ := Hf_surj L hL _ f0 h
    left
    exact ⟨(x : Tc), by rw [ff_coe L hL x hx, hxv]⟩
  · push Not at h
    obtain ⟨x, hx, hxv⟩ := Hf_surj L hL (Int.fract r - 1/2) (by linarith) (by linarith)
    right
    refine ⟨(x : Tc), ?_⟩
    show ff L (x : Tc) + ((1/2 : ℝ) : Tc) = _
    rw [ff_coe L hL x hx, hxv, ← AddCircle.coe_add]
    congr 1; ring

lemma main_proof : ∀ ε : ℝ, 0 < ε → ∃ f g : AddCircle (1:ℝ) → AddCircle (1:ℝ),
    Continuous f ∧ Continuous g ∧ Set.range f ∪ Set.range g = Set.univ ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ w : List Bool, w.length = N →
      Metric.diam (Set.range (compWord f g w)) < ε := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max 4 (1/ε))
  set L : ℝ := (n : ℝ) with hLdef
  have hL4 : 4 ≤ L := by
    have := le_max_left (4:ℝ) (1/ε); linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  have hLε : 1/L < ε := by
    have h1 : 1/ε < L := lt_of_le_of_lt (le_max_right _ _) hn
    rw [div_lt_iff₀ hL0]
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hρ0 : 0 < (L-2)/(L-1) := by apply div_pos <;> linarith
  have hρ1 : (L-2)/(L-1) < 1 := by rw [div_lt_one hL1]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < 2 * ε) hρ1
  refine ⟨ff L, gg L, ff_cont L hL4, gg_cont L hL4, ff_gg_cover L hL4, k + 1, by omega, ?_⟩
  intro w hw
  have hne : w ≠ [] := by
    intro h; rw [h] at hw; simp at hw
  have hg := word_good L hL4 w hne
  rw [hw, Nat.add_sub_cancel] at hg
  have hD : max (1/L) (((L-2)/(L-1)) ^ k / 2) < ε := by
    apply max_lt hLε
    linarith
  have hD0 : 0 ≤ max (1/L) (((L-2)/(L-1)) ^ k / 2) := le_trans (by positivity) (le_max_left _ _)
  exact lt_of_le_of_lt (hg.diam_le hD0) hD

theorem OMA.solution : type_of% @OMA.S_mo_488999.main := main_proof

end
