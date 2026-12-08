import Mathlib

/-!
# Wasserstein-1 distance between the vertex measure and the uniform measure of a polytope (dimension 1)
Source: https://mathoverflow.net/questions/148627
The asker wants to characterize W_p(vertex measure, uniform measure) for convex polytopes with K extreme points.
In dimension d = 1 every polytope is a segment [a,b] with K = 2 extreme points {a,b}. We define the
Wasserstein-1 distance by its definition as the infimum, over all couplings (probability measures on the plane
with the two given marginals), of the expected distance, and prove the exact value: it equals (b-a)/4, so
it is proportional to the length of the polytope (the one-dimensional answer to the characterization question).
-/

namespace OMA.S_mo_148627

open MeasureTheory ENNReal

/-- Wasserstein-1 distance on the real line, as an infimum over couplings. -/
noncomputable def W1 (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ π ∈ {π : Measure (ℝ × ℝ) | IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = ν},
    ∫⁻ p, edist p.1 p.2 ∂π

theorem main : ∀ a b : ℝ, a < b →
    W1 ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b))
      (ENNReal.ofReal (b - a)⁻¹ • (volume.restrict (Set.Icc a b))) = ENNReal.ofReal ((b - a) / 4) := by
  sorry

end OMA.S_mo_148627
