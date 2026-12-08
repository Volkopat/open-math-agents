import OMAStatements.S_mo_88967

open OMA.S_mo_88967

namespace OMA.Aux88967

/-- Every type II number is of the form `exp ((log g + 2 pi i k) / b)` with `b, g` algebraic. -/
lemma typeII_subset :
    {a : ℂ | TypeII a} ⊆
      ⋃ b ∈ {x : ℂ | IsAlgebraic ℤ x}, ⋃ g ∈ {x : ℂ | IsAlgebraic ℤ x}, ⋃ k : ℤ,
        {Complex.exp ((Complex.log g + k * (2 * Real.pi * Complex.I)) / b)} := by
  intro a ha
  obtain ⟨hta, b, hb0, hb, hg⟩ := ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hta (isAlgebraic_zero)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨b, hb, _, hg, ?_⟩
  have h1 : a ^ b = Complex.exp (Complex.log a * b) := Complex.cpow_def_of_ne_zero ha0 b
  have hne : a ^ b ≠ 0 := by rw [h1]; exact Complex.exp_ne_zero _
  have h2 : Complex.exp (Complex.log a * b) = Complex.exp (Complex.log (a ^ b)) := by
    rw [Complex.exp_log hne, ← h1]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  refine ⟨n, ?_⟩
  have hlog : Complex.log a = (Complex.log (a ^ b) + n * (2 * Real.pi * Complex.I)) / b := by
    rw [eq_div_iff hb0]
    rw [hn]
  rw [← hlog, Complex.exp_log ha0]

lemma typeII_countable : {a : ℂ | TypeII a}.Countable := by
  have hA : {x : ℂ | IsAlgebraic ℤ x}.Countable := Algebraic.countable ℤ ℂ
  refine Set.Countable.mono typeII_subset ?_
  exact hA.biUnion fun b _ => hA.biUnion fun g _ =>
    Set.countable_iUnion fun k => Set.countable_singleton _

lemma compl_subset :
    {a : ℂ | ¬ TypeI a} ⊆ {x : ℂ | IsAlgebraic ℤ x} ∪ {a : ℂ | TypeII a} := by
  intro a ha
  by_cases hal : IsAlgebraic ℤ a
  · exact Or.inl hal
  · right
    refine ⟨hal, ?_⟩
    by_contra hcon
    apply ha
    refine ⟨hal, fun b hb0 hb => ?_⟩
    intro hab
    exact hcon ⟨b, hb0, hb, hab⟩

theorem null : MeasureTheory.volume {a : ℂ | ¬ TypeI a} = 0 := by
  have hA : {x : ℂ | IsAlgebraic ℤ x}.Countable := Algebraic.countable ℤ ℂ
  exact MeasureTheory.measure_mono_null compl_subset
    ((hA.union typeII_countable).measure_zero _)

theorem not_countable : ¬ {a : ℂ | TypeI a}.Countable := by
  intro h
  have hA : {x : ℂ | IsAlgebraic ℤ x}.Countable := Algebraic.countable ℤ ℂ
  have hall : (Set.univ : Set ℂ) ⊆ {a : ℂ | TypeI a} ∪ {a : ℂ | ¬ TypeI a} := by
    intro a _
    by_cases ha : TypeI a
    · exact Or.inl ha
    · exact Or.inr ha
  have h0 : MeasureTheory.volume (Set.univ : Set ℂ) = 0 :=
    MeasureTheory.measure_mono_null hall
      (MeasureTheory.measure_union_null (h.measure_zero _) null)
  simp at h0

end OMA.Aux88967

theorem OMA.solution : type_of% @OMA.S_mo_88967.main :=
  ⟨OMA.Aux88967.typeII_countable, OMA.Aux88967.not_countable, OMA.Aux88967.null⟩
