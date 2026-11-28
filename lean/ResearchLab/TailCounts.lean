import ResearchLab.GalvinDefinitions

/-!
# Exact tail coefficients for Galvin's tree family

The parameter `r` measures the number of selected vertices beyond `m * t`.
The graph interpretation applies when `1 ≤ r ≤ m`; the finite sum is
defined for every natural parameter to keep the interface total.
-/

namespace ResearchLab

/-- The exact root-excluding coefficient at degree `m * t + r`.
The summation index `q` records the omitted components after `q + r`
first-level vertices have been selected. -/
def tailCount (m t r : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (m + 1 - r),
    Nat.choose m (q + r) *
      weightedDeficit ((m - (q + r)) * t) ((q + r) * t) q

end ResearchLab
