import OMAStatements.S_mo_417259

open OMA.S_mo_417259

private theorem projection_aux {X : Type} [TopologicalSpace X] [CompactSpace X]
    (P Q : X → ℝ × ℝ) (p q : X → X → Prop) (c s : ℝ) :
    c^2 + s^2 = 1 → 0 < s → Continuous P → Continuous Q →
      (∀ a b, p a b → P a = P b) → (∀ a b, q a b → Q a = Q b) →
      (∀ a b, a ≠ b → P a = P b → p a b ∨ p b a) →
      (∀ a b, a ≠ b → Q a = Q b → q a b ∨ q b a) →
      ((∃ (h : X ≃ₜ X) (F : X → ℝ × (ℝ × ℝ)),
          Topology.IsEmbedding F ∧
          (∀ a, ((F a).1, (F a).2.1) = P a) ∧
          (∀ a, ((F a).1, c*(F a).2.1+s*(F a).2.2) = Q (h a)) ∧
          (∀ a b, p a b → (F b).2.2 < (F a).2.2) ∧
          (∀ a b, q (h a) (h b) → s*(F b).2.1-c*(F b).2.2 < s*(F a).2.1-c*(F a).2.2)) ↔
       (∃ h : X ≃ₜ X,
          (∀ a, (P a).1 = (Q (h a)).1) ∧
          (∀ a b, p a b → (Q (h b)).2 < (Q (h a)).2) ∧
          (∀ a b, q (h a) (h b) → (P b).2 < (P a).2))) := by
  intro hcs hs hP hQ hpP hqQ hp hq
  constructor
  · rintro ⟨h, F, _, hFP, hFQ, hpF, hqF⟩
    refine ⟨h, ?_, ?_, ?_⟩
    · intro a
      calc
        (P a).1 = (F a).1 := congrArg Prod.fst (hFP a).symm
        _ = (Q (h a)).1 := congrArg Prod.fst (hFQ a)
    · intro a b hab
      have hPab : P a = P b := hpP a b hab
      have hy : (F a).2.1 = (F b).2.1 := by
        have heq : ((F a).1, (F a).2.1) = ((F b).1, (F b).2.1) :=
          (hFP a).trans (hPab.trans (hFP b).symm)
        exact congrArg Prod.snd heq
      have hsz : s * (F b).2.2 < s * (F a).2.2 :=
        mul_lt_mul_of_pos_left (hpF a b hab) hs
      have hb : (Q (h b)).2 = c * (F b).2.1 + s * (F b).2.2 :=
        congrArg Prod.snd (hFQ b).symm
      have ha : (Q (h a)).2 = c * (F a).2.1 + s * (F a).2.2 :=
        congrArg Prod.snd (hFQ a).symm
      rw [hb, ha, hy]
      linarith
    · intro a b hab
      have hQab : Q (h a) = Q (h b) := hqQ (h a) (h b) hab
      have hid (u : X) : (F u).2.1 =
          c * (Q (h u)).2 +
            s * (s * (F u).2.1 - c * (F u).2.2) := by
        have hu : (Q (h u)).2 = c * (F u).2.1 + s * (F u).2.2 :=
          congrArg Prod.snd (hFQ u).symm
        rw [hu]
        calc
          (F u).2.1 = (c ^ 2 + s ^ 2) * (F u).2.1 := by
            rw [hcs]
            ring
          _ = c * (c * (F u).2.1 + s * (F u).2.2) +
              s * (s * (F u).2.1 - c * (F u).2.2) := by ring
      have ha : (P a).2 = (F a).2.1 := congrArg Prod.snd (hFP a).symm
      have hb : (P b).2 = (F b).2.1 := congrArg Prod.snd (hFP b).symm
      have hlt := mul_lt_mul_of_pos_left (hqF a b hab) hs
      rw [ha, hb, hid a, hid b, hQab]
      linarith
  · rintro ⟨h, hfirst, hpQ, hqP⟩
    let z : X → ℝ := fun a => ((Q (h a)).2 - c * (P a).2) / s
    let F : X → ℝ × (ℝ × ℝ) := fun a => ((P a).1, ((P a).2, z a))
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hQh : Continuous (fun a => Q (h a)) := hQ.comp h.continuous
    have hz : Continuous z := by
      dsimp [z]
      exact (hQh.snd.sub (continuous_const.mul hP.snd)).div_const s
    have hFcont : Continuous F := by
      dsimp [F]
      exact hP.fst.prodMk (hP.snd.prodMk hz)
    have hz_formula (a : X) :
        c * (P a).2 + s * z a = (Q (h a)).2 := by
      dsimp [z]
      field_simp [hs0] <;> ring
    have hFinj : Function.Injective F := by
      intro a b hab
      by_contra hne
      have hPab : P a = P b := by
        apply Prod.ext
        · exact congrArg (fun u : ℝ × (ℝ × ℝ) => u.1) hab
        · exact congrArg (fun u : ℝ × (ℝ × ℝ) => u.2.1) hab
      have hzab : z a = z b :=
        congrArg (fun u : ℝ × (ℝ × ℝ) => u.2.2) hab
      have hQab : Q (h a) = Q (h b) := by
        apply Prod.ext
        · calc
            (Q (h a)).1 = (P a).1 := (hfirst a).symm
            _ = (P b).1 := congrArg Prod.fst hPab
            _ = (Q (h b)).1 := hfirst b
        · calc
            (Q (h a)).2 = c * (P a).2 + s * z a := (hz_formula a).symm
            _ = c * (P b).2 + s * z b := by rw [hPab, hzab]
            _ = (Q (h b)).2 := hz_formula b
      rcases hp a b hne hPab with hpab | hpba
      · exact (ne_of_lt (hpQ a b hpab)) (congrArg Prod.snd hQab.symm)
      · exact (ne_of_lt (hpQ b a hpba)) (congrArg Prod.snd hQab)
    have hFemb : Topology.IsEmbedding F := (hFcont.isClosedEmbedding hFinj).isEmbedding
    refine ⟨h, F, hFemb, ?_, ?_, ?_, ?_⟩
    · intro a
      exact Prod.ext rfl rfl
    · intro a
      apply Prod.ext
      · exact hfirst a
      · exact hz_formula a
    · intro a b hab
      have hPab : P a = P b := hpP a b hab
      have hy : (P a).2 = (P b).2 := congrArg Prod.snd hPab
      change z b < z a
      dsimp [z]
      apply (div_lt_iff₀ hs).2
      rw [div_mul_cancel₀ _ hs0]
      rw [← hy]
      exact sub_lt_sub_right (hpQ a b hab) (c * (P a).2)
    · intro a b hab
      have hQab : Q (h a) = Q (h b) := hqQ (h a) (h b) hab
      have hQ2 : (Q (h a)).2 = (Q (h b)).2 := congrArg Prod.snd hQab
      have hid (u : X) :
          s * (s * (P u).2 - c * z u) =
            (P u).2 - c * (Q (h u)).2 := by
        calc
          s * (s * (P u).2 - c * z u) =
              (c ^ 2 + s ^ 2) * (P u).2 -
                c * (c * (P u).2 + s * z u) := by ring
          _ = (P u).2 - c * (c * (P u).2 + s * z u) := by
            rw [hcs]
            ring
          _ = (P u).2 - c * (Q (h u)).2 := by rw [hz_formula]
      change s * (P b).2 - c * z b < s * (P a).2 - c * z a
      have hkey : s * (s * (P b).2 - c * z b) <
          s * (s * (P a).2 - c * z a) := by
        rw [hid b, hid a, hQ2]
        linarith [hqP a b hab]
      by_contra hnot
      have hle : s * (P a).2 - c * z a ≤ s * (P b).2 - c * z b :=
        not_lt.mp hnot
      have hle2 : s * (s * (P a).2 - c * z a) ≤
          s * (s * (P b).2 - c * z b) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt hs)
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_417259.main := by
  intro X tX cX P Q p q c s
  exact @projection_aux X tX cX P Q p q c s
