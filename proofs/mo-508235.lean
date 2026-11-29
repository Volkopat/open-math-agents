import OMAStatements.S_mo_508235
import Mathlib




open OMA.S_mo_508235

theorem OMA.solution : type_of% @OMA.S_mo_508235.main := by
  have hB : ∀ f h : ℤ ≃ ℤ,
      (∀ m k : ℤ, k ≠ m → r f m k = r h m k) → f = h := by
    intro f h hfh
    have hsymm : f.symm = h.symm := by
      apply Equiv.ext
      intro k
      have hmk : k ≠ k + 1 := by omega
      have hk := hfh (k + 1) k hmk
      simp [r] at hk
      omega
    calc
      f = (f.symm).symm := by simp
      _ = (h.symm).symm := by rw [hsymm]
      _ = h := by simp
  refine ⟨?_, hB, ?_, ?_⟩
  · intro f m k hkm
    have hsymm_ne : f.symm k ≠ f.symm m := by
      intro h
      apply hkm
      have := congrArg f h
      simpa using this
    have hne : m ≠ f.symm m - r f m k := by
      intro h
      have : f.symm m = f.symm k := by
        simp [r] at h
        omega
      exact hsymm_ne this.symm
    have hset : agrees f (g m k) (r f m k) = {m, f.symm m - r f m k} := by
      ext x
      change f (x + (f.symm k - m)) = (if x = m then k else m) ↔
        x = m ∨ x = f.symm m - (f.symm k - m)
      constructor
      · intro hx
        by_cases hxm : x = m
        · left
          exact hxm
        · right
          have hx' : f (x + (f.symm k - m)) = m := by
            simpa [hxm] using hx
          have hpre : x + (f.symm k - m) = f.symm m := by
            apply f.injective
            simpa using hx'
          omega
      · intro hx
        rcases hx with hxm | hx2
        · subst x
          have harg : m + (f.symm k - m) = f.symm k := by ring
          simp [harg]
        · subst x
          have hne' : f.symm m - (f.symm k - m) ≠ m := by
            intro h
            have : f.symm m = f.symm k := by omega
            exact hsymm_ne this.symm
          have harg : (f.symm m - (f.symm k - m)) + (f.symm k - m) = f.symm m := by ring
          simp [hne', harg]
    have hcard : c f (g m k) (r f m k) = 2 := by
      simp [c, hset, hne]
    refine ⟨hcard, ?_, ?_⟩
    · intro n hn
      have hsub : (agrees f (g m k) n).Subsingleton := by
        intro a ha b hb
        have ha_ne : a ≠ m := by
          intro ham
          have ha' : f (m + n) = k := by
            simpa [agrees, g, ham] using ha
          have hpre : m + n = f.symm k := by
            apply f.injective
            simpa using ha'
          have hn_eq : n = r f m k := by
            simp [r]
            omega
          exact hn hn_eq
        have hb_ne : b ≠ m := by
          intro hbm
          have hb' : f (m + n) = k := by
            simpa [agrees, g, hbm] using hb
          have hpre : m + n = f.symm k := by
            apply f.injective
            simpa using hb'
          have hn_eq : n = r f m k := by
            simp [r]
            omega
          exact hn hn_eq
        have ha' : f (a + n) = m := by
          simpa [agrees, g, ha_ne] using ha
        have hb' : f (b + n) = m := by
          simpa [agrees, g, hb_ne] using hb
        have ha_pre : a + n = f.symm m := by
          apply f.injective
          simpa using ha'
        have hb_pre : b + n = f.symm m := by
          apply f.injective
          simpa using hb'
        omega
      have hfin : (agrees f (g m k) n).Finite := Set.Subsingleton.finite hsub
      have hle : (agrees f (g m k) n).ncard ≤ 1 := (Set.ncard_le_one hfin).mpr hsub
      simpa [c] using hle
    · constructor
      · intro hr
        have : f.symm k = m := by
          simp [r] at hr
          omega
        have := congrArg f this
        simpa using this
      · intro hk
        have : f.symm k = m := by
          rw [hk]
          simp
        simp [r, this]
  · have hS : Set.Countable {p : ℤ × ℤ | p.2 ≠ p.1} :=
      Set.countable_univ.mono (by intro p hp; trivial)
    obtain ⟨e, he⟩ := hS.exists_eq_range ⟨(0, 1), by norm_num⟩
    have hrange : Set.range e = {p : ℤ × ℤ | p.2 ≠ p.1} := by
      rw [he]
    refine ⟨e, ?_, ?_⟩
    · intro p hp
      have hp' : p ∈ Set.range e := by
        rw [hrange]
        exact hp
      rcases hp' with ⟨n, hn⟩
      exact ⟨n, hn⟩
    · intro f h hfh
      apply hB f h
      intro m k hmk
      have hp : (m, k) ∈ Set.range e := by
        rw [hrange]
        exact hmk
      rcases hp with ⟨n, hn⟩
      have hnk : (e n).2 ≠ (e n).1 := by
        simpa [hn] using hmk
      have := hfh n hnk
      simpa [hn] using this
  · intro f
    refine ⟨0, ?_⟩
    have hset : agrees f f 0 = Set.univ := by
      ext x
      simp [agrees]
    rw [hset]
    exact Set.infinite_univ
