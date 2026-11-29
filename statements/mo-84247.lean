import Mathlib

open scoped Topology

namespace OMA.S_mo_84247

theorem main :
    Filter.Tendsto
      (fun s : ℝ => riemannZeta (s : ℂ) * (2 - Complex.cpow (2 : ℂ) (s : ℂ)))
      (𝓝[≠] (1 : ℝ))
      (𝓝 ((-2 : ℂ) * (Real.log 2 : ℂ))) := by
  sorry

end OMA.S_mo_84247
