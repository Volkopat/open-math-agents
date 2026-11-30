import OMAStatements.S_mo_187535
import Mathlib


open OMA.S_mo_187535

theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  classical
  intro X R S
  ext p
  constructor
  · intro hp
    rw [Set.mem_compl_iff, RelStar, Set.mem_ofPred_eq] at hp
    push Not at hp
    rcases hp with ⟨c, hcR, hcS⟩
    rw [RelComp, Set.mem_ofPred_eq]
    refine ⟨c, ?_⟩
    constructor
    · simpa only [Set.mem_compl_iff] using hcR
    · simpa only [Set.mem_compl_iff] using hcS
  · intro hp
    rw [RelComp, Set.mem_ofPred_eq] at hp
    rcases hp with ⟨c, hcR, hcS⟩
    rw [Set.mem_compl_iff, RelStar, Set.mem_ofPred_eq]
    intro h
    rcases h c with hR | hS
    · exact hcR hR
    · exact hcS hS
