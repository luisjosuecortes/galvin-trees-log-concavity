import Mathlib.Data.Nat.Choose.Sum

/-!
# Natural-valued coefficient definitions for Galvin's tree family

These finite sums count deficits after a fixed set of first-level vertices
has been selected. All subtractions are natural-number subtractions.
Terms with an impossible binomial choice vanish.
-/

namespace ResearchLab

/-- The number of choices with q omitted components, where A components
are edges with two endpoint choices and B components are isolated vertices. -/
def weightedDeficit (A B q : ℕ) : ℕ :=
  ∑ l ∈ Finset.range (q + 1),
    Nat.choose A l * Nat.choose B (q - l) * 2 ^ (A - l)

/-- The coefficient at distance two beyond m*t in the root-excluding
polynomial of Galvin's tree. The index q corresponds to q+2 selected
first-level vertices. -/
def f2 (m t : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (m - 1),
    Nat.choose m (q + 2) *
      weightedDeficit ((m - (q + 2)) * t) ((q + 2) * t) q

end ResearchLab

