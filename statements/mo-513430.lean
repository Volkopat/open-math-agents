import Mathlib

/-!
# Preord, PartOrd and Top are not regular categories
Source: https://mathoverflow.net/questions/513430
The asker notes that the categories of preordered sets (Preord), posets (PartOrd, i.e. Pos),
and topological spaces (Top) all fail to be regular by essentially one counterexample: a regular
epimorphism whose pullback along a monomorphism is not a regular epimorphism.
The claim below is that none of these three categories carries Mathlib's `CategoryTheory.Regular`
structure (finite limits, coequalizers of kernel pairs, regular epimorphisms stable under base
change). The counterexample is the classical one from the nLab article on regular categories
(credit to that article); for Top it is realised on finite spaces with the upper-set topology.
-/

namespace OMA.S_mo_513430

theorem main :
    ¬ CategoryTheory.Regular Preord.{0} ∧ ¬ CategoryTheory.Regular PartOrd.{0} ∧
      ¬ CategoryTheory.Regular TopCat.{0} := by
  sorry

end OMA.S_mo_513430
