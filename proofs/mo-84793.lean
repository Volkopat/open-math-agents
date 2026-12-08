import OMAStatements.S_mo_84793

open OMA.S_mo_84793

open Classical in
lemma key_eval (n : ℕ) (hn : 1 ≤ n) (X : Type)
    (F : (X → Fin (n + 1)) → Fin (n + 1))
    (h1 : ∀ (h : Fin (n + 1) → Fin (n + 1)) (f : X → Fin (n + 1)), F (h ∘ f) = h (F f))
    (h2 : ∀ (S : Set (X → Fin (n + 1))) (F' : X → Fin (n + 1)),
      (∀ x, IsLUB ((fun f => f x) '' S) (F' x)) → IsLUB ((fun f => F f) '' S) (F F')) :
    ∃ x0, ∀ f, F f = f x0 := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hne' : Fin.last n ≠ (0 : Fin (n + 1)) := fun h => hne h.symm
  set t : Fin (n + 1) := Fin.last n with ht
  let ind : Set X → X → Fin (n + 1) := fun S x => if x ∈ S then t else 0
  let sw : Fin (n + 1) → Fin (n + 1) := fun j => if j = 0 then t else 0
  let e : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) := fun k j => if j = k then t else 0
  have hconst : F (fun _ => t) = t := h1 (fun _ => t) (fun _ => t)
  have hmono : ∀ f f' : X → Fin (n + 1), f ≤ f' → F f ≤ F f' := by
    intro f f' hff
    have := h2 {f, f'} f' (by
      intro x
      constructor
      · rintro _ ⟨g, hg, rfl⟩
        rcases hg with rfl | rfl
        · exact hff x
        · exact le_rfl
      · intro b hb
        exact hb ⟨f', Or.inr rfl, rfl⟩)
    exact this.1 ⟨f, Or.inl rfl, rfl⟩
  have hind_mem : ∀ S, F (ind S) = 0 ∨ F (ind S) = t := by
    intro S
    have hS : e t ∘ ind S = ind S := by
      funext x
      by_cases hx : x ∈ S
      · simp [e, ind, hx]
      · simp [e, ind, hx, hne]
    have := h1 (e t) (ind S)
    rw [hS] at this
    by_cases hc : F (ind S) = t
    · exact Or.inr hc
    · left
      rw [this]
      simp [e, hc]
  have hsw : ∀ S, F (ind Sᶜ) = sw (F (ind S)) := by
    intro S
    have hS : sw ∘ ind S = ind Sᶜ := by
      funext x
      by_cases hx : x ∈ S
      · simp [sw, ind, hx, hne']
      · simp [sw, ind, hx]
    rw [← hS]
    exact h1 sw (ind S)
  have hex : ∃ x0, F (ind {x0}) = t := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ x, F (ind {x}) = 0 := by
      intro x
      rcases hind_mem {x} with h | h
      · exact h
      · exact absurd h (hcon x)
    have := h2 (Set.range fun x => ind {x}) (fun _ => t) (by
      intro x'
      constructor
      · rintro _ ⟨g, ⟨x, rfl⟩, rfl⟩
        exact Fin.le_last _
      · intro b hb
        exact hb ⟨ind {x'}, ⟨x', rfl⟩, by simp [ind]⟩)
    rw [hconst] at this
    have hle : t ≤ 0 := by
      apply this.2
      rintro _ ⟨g, ⟨x, rfl⟩, rfl⟩
      simp only [hall]
      exact le_rfl
    exact hne' (le_antisymm hle (Fin.zero_le _))
  obtain ⟨x0, hx0⟩ := hex
  have hA : ∀ S : Set X, x0 ∉ S → F (ind S) = 0 := by
    intro S hS
    have hc : F (ind ({x0} : Set X)ᶜ) = 0 := by
      rw [hsw, hx0]
      simp [sw, hne']
    have hle : F (ind S) ≤ F (ind ({x0} : Set X)ᶜ) := by
      apply hmono
      intro x
      by_cases hx : x ∈ S
      · have : x ∈ ({x0} : Set X)ᶜ := by
          intro hxx
          apply hS
          rw [Set.mem_singleton_iff] at hxx
          rw [← hxx]
          exact hx
        simp [ind, hx, this]
      · simp [ind, hx]
    rw [hc] at hle
    exact le_antisymm hle (Fin.zero_le _)
  refine ⟨x0, fun f => ?_⟩
  set k := F f with hk
  have h3 : F (ind {x | f x = k}) = t := by
    have hh : e k ∘ f = ind {x | f x = k} := by
      funext x
      simp [e, ind]
    rw [← hh, h1, ← hk]
    simp [e]
  by_contra hfx
  have : x0 ∉ {x | f x = k} := fun h => hfx h.symm
  rw [hA _ this] at h3
  exact hne h3

theorem OMA.solution : type_of% @OMA.S_mo_84793.main := by
  intro n hn X Y Φ
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨?_, ?_⟩
    · intro h f
      rw [hg, hg]
      rfl
    · intro S F hF y
      have := hF (g y)
      simp only [hg]
      exact this
  · rintro ⟨h1, h2⟩
    have hy : ∀ y, ∃ x0, ∀ f, Φ f y = f x0 := by
      intro y
      apply key_eval n hn X (fun f => Φ f y)
      · intro h f
        have := congrFun (h1 h f) y
        exact this
      · intro S F hF
        exact h2 S F hF y
    choose g hg using hy
    exact ⟨g, fun f => funext fun y => hg y f⟩
