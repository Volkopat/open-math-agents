import OMAStatements.S_mo_285569

open OMA.S_mo_285569 Topology

/-- shift by `k` on the natural numbers with the upper-set topology -/
def shiftW (k : ℕ) (n : WithUpperSet ℕ) : WithUpperSet ℕ :=
  WithUpperSet.toUpperSet (WithUpperSet.ofUpperSet n + k)

lemma shift_openEmb (k : ℕ) : IsOpenEmbedding (shiftW k) := by
  have hm : Monotone (shiftW k) := fun a b h => by
    show WithUpperSet.ofUpperSet a + k ≤ WithUpperSet.ofUpperSet b + k
    exact Nat.add_le_add_right h k
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  refine ⟨IsUpperSet.monotone_iff_continuous.mp hm, ?_, ?_⟩
  · intro a b h
    exact Nat.add_right_cancel h
  · intro S hS
    rw [IsUpperSet.isOpen_iff_isUpperSet] at hS ⊢
    intro a b hab ha
    obtain ⟨n, hn, rfl⟩ := ha
    have h1 : WithUpperSet.ofUpperSet n + k ≤ WithUpperSet.ofUpperSet b := hab
    have hle : n ≤ WithUpperSet.toUpperSet (WithUpperSet.ofUpperSet b - k) := by
      show WithUpperSet.ofUpperSet n ≤ WithUpperSet.ofUpperSet b - k
      omega
    refine ⟨WithUpperSet.toUpperSet (WithUpperSet.ofUpperSet b - k), hS hle hn, ?_⟩
    · show WithUpperSet.ofUpperSet b - k + k = WithUpperSet.ofUpperSet b
      omega

lemma rigid_aux (h : WithUpperSet ℕ ≃ₜ WithUpperSet ℕ) : h = Homeomorph.refl _ := by
  have hspec : ∀ a b : ℕ, WithUpperSet.ofUpperSet (h (WithUpperSet.toUpperSet a)) ≤
      WithUpperSet.ofUpperSet (h (WithUpperSet.toUpperSet b)) ↔ a ≤ b := by
    intro a b
    have := h.isInducing.specializes_iff (x := WithUpperSet.toUpperSet b)
      (y := WithUpperSet.toUpperSet a)
    rw [IsUpperSet.specializes_iff_le, IsUpperSet.specializes_iff_le] at this
    exact this
  let e : ℕ ≃o ℕ :=
    ⟨⟨fun n => WithUpperSet.ofUpperSet (h (WithUpperSet.toUpperSet n)),
      fun n => WithUpperSet.ofUpperSet (h.symm (WithUpperSet.toUpperSet n)),
      fun n => by simp, fun n => by simp⟩, fun {a b} => hspec a b⟩
  have he : e = OrderIso.refl _ := Subsingleton.elim _ _
  ext a
  have := congrArg (fun f : ℕ ≃o ℕ => f (WithUpperSet.ofUpperSet a)) he
  simpa [e] using this

lemma t0_aux : T0Space (WithUpperSet ℕ) := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  have h1 := IsUpperSet.specializes_iff_le.mp hxy.specializes
  have h2 := IsUpperSet.specializes_iff_le.mp hxy.specializes'
  exact Nat.le_antisymm h2 h1

theorem OMA.solution : type_of% @OMA.S_mo_285569.main := by
  refine ⟨WithUpperSet ℕ, inferInstance, t0_aux, ?_, rigid_aux, ?_⟩
  · exact inferInstanceAs (Infinite ℕ)
  · intro x y
    have hx := shift_openEmb (WithUpperSet.ofUpperSet x)
    have hy := shift_openEmb (WithUpperSet.ofUpperSet y)
    have hxU : x ∈ Set.range (shiftW (WithUpperSet.ofUpperSet x)) :=
      ⟨WithUpperSet.toUpperSet 0, by simp [shiftW]⟩
    have hyV : y ∈ Set.range (shiftW (WithUpperSet.ofUpperSet y)) :=
      ⟨WithUpperSet.toUpperSet 0, by simp [shiftW]⟩
    refine ⟨_, _, hx.isOpen_range, hy.isOpen_range, hxU, hyV,
      hx.isEmbedding.toHomeomorph.symm.trans hy.isEmbedding.toHomeomorph, ?_⟩
    have h0 : hx.isEmbedding.toHomeomorph.symm ⟨x, hxU⟩ = WithUpperSet.toUpperSet 0 := by
      rw [Homeomorph.symm_apply_eq]
      apply Subtype.ext
      show x = shiftW _ (WithUpperSet.toUpperSet 0)
      simp [shiftW]
    show ((hy.isEmbedding.toHomeomorph
      (hx.isEmbedding.toHomeomorph.symm ⟨x, hxU⟩) : Set.range _) : WithUpperSet ℕ) = y
    rw [h0]
    show shiftW _ (WithUpperSet.toUpperSet 0) = y
    simp [shiftW]
