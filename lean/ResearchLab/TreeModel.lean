import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# Independent sets of the subdivided-branch tree

The vertices and three edge families are explicit. The generating polynomial
is obtained by a size-preserving equivalence with independent vertex subsets.
-/

noncomputable section

open scoped BigOperators
open Polynomial

namespace ResearchLab.TreeModel

abbrev Vertex (m t : ℕ) := Option (Fin m × Option (Fin t × Bool))
abbrev EdgeChoice := Option Bool
abbrev BranchConfig (t : ℕ) := (Fin t → EdgeChoice) ⊕ (Fin t → Bool)
abbrev Config (m t : ℕ) := (Fin m → BranchConfig t) ⊕ (Fin m → Fin t → EdgeChoice)

theorem vertex_card (m t : ℕ) : Fintype.card (Vertex m t) = 1 + m + 2 * m * t := by
  simp [Vertex]
  ring

def root {m t : ℕ} : Vertex m t := none
def branch {m t : ℕ} (i : Fin m) : Vertex m t := some (i, none)
def inner {m t : ℕ} (i : Fin m) (j : Fin t) : Vertex m t := some (i, some (j, false))
def leaf {m t : ℕ} (i : Fin m) (j : Fin t) : Vertex m t := some (i, some (j, true))

/-- An oriented edge from a vertex towards one of its children. -/
def Edge {m t : ℕ} (u v : Vertex m t) : Prop :=
  (∃ i, u = root ∧ v = branch i) ∨
  (∃ i j, u = branch i ∧ v = inner i j) ∨
  (∃ i j, u = inner i j ∧ v = leaf i j)

/-- Undirected adjacency consists exactly of the three prescribed edge families. -/
def Adj {m t : ℕ} (u v : Vertex m t) : Prop := Edge u v ∨ Edge v u

theorem adj_symm {m t : ℕ} {u v : Vertex m t} (h : Adj u v) : Adj v u :=
  h.symm

theorem edge_irrefl {m t : ℕ} (v : Vertex m t) : ¬ Edge v v := by
  rintro (⟨i, h₁, h₂⟩ | ⟨i, j, h₁, h₂⟩ | ⟨i, j, h₁, h₂⟩)
  all_goals simp [h₁, root, branch, inner, leaf] at h₂

theorem adj_irrefl {m t : ℕ} (v : Vertex m t) : ¬ Adj v v := by
  rintro (h | h) <;> exact edge_irrefl v h

/-- Independence for the literal edges root--branch, branch--inner, inner--leaf. -/
def Independent {m t : ℕ} (s : Finset (Vertex m t)) : Prop :=
  (∀ i, ¬ (root ∈ s ∧ branch i ∈ s)) ∧
  (∀ i j, ¬ (branch i ∈ s ∧ inner i j ∈ s)) ∧
  (∀ i j, ¬ (inner i j ∈ s ∧ leaf i j ∈ s))

/-- The edge-family predicate is exactly ordinary graph independence. -/
theorem independent_iff_no_adj {m t : ℕ} (s : Finset (Vertex m t)) :
    Independent s ↔ ∀ u ∈ s, ∀ v ∈ s, ¬ Adj u v := by
  constructor
  · intro hs
    have hEdge : ∀ u ∈ s, ∀ v ∈ s, ¬ Edge u v := by
      intro u hu v hv h
      rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
      · exact hs.1 i ⟨hu, hv⟩
      · exact hs.2.1 i j ⟨hu, hv⟩
      · exact hs.2.2 i j ⟨hu, hv⟩
    intro u hu v hv h
    rcases h with h | h
    · exact hEdge u hu v hv h
    · exact hEdge v hv u hu h
  · intro hs
    refine ⟨?_, ?_, ?_⟩
    · rintro i ⟨hr, hb⟩
      exact hs root hr (branch i) hb (Or.inl (Or.inl ⟨i, rfl, rfl⟩))
    · rintro i j ⟨hb, hi⟩
      exact hs (branch i) hb (inner i j) hi (Or.inl (Or.inr (Or.inl ⟨i, j, rfl, rfl⟩)))
    · rintro i j ⟨hi, hl⟩
      exact hs (inner i j) hi (leaf i j) hl (Or.inl (Or.inr (Or.inr ⟨i, j, rfl, rfl⟩)))

def innerBit : EdgeChoice → Bool
  | none => false
  | some b => !b

def leafBit : EdgeChoice → Bool
  | none => false
  | some b => b

def packEdge (a b : Bool) : EdgeChoice :=
  if a then some false else if b then some true else none

@[simp] theorem packEdge_bits (e : EdgeChoice) : packEdge (innerBit e) (leafBit e) = e := by
  cases e with
  | none => rfl
  | some b => cases b <;> rfl

theorem innerBit_packEdge (a b : Bool) (h : ¬ (a = true ∧ b = true)) :
    innerBit (packEdge a b) = a := by
  cases a <;> cases b <;> simp_all [packEdge, innerBit]

theorem leafBit_packEdge (a b : Bool) (h : ¬ (a = true ∧ b = true)) :
    leafBit (packEdge a b) = b := by
  cases a <;> cases b <;> simp_all [packEdge, leafBit]

theorem edge_bits_legal (e : EdgeChoice) : ¬ (innerBit e = true ∧ leafBit e = true) := by
  cases e with
  | none => simp [innerBit]
  | some b => cases b <;> simp [innerBit, leafBit]

def branchBit {t : ℕ} : BranchConfig t → Bool
  | .inl _ => false
  | .inr _ => true

def branchInner {t : ℕ} : BranchConfig t → Fin t → Bool
  | .inl f, j => innerBit (f j)
  | .inr _, _ => false

def branchLeaf {t : ℕ} : BranchConfig t → Fin t → Bool
  | .inl f, j => leafBit (f j)
  | .inr f, j => f j

def selected {m t : ℕ} : Config m t → Vertex m t → Bool
  | .inl _, none => false
  | .inr _, none => true
  | .inl f, some (i, none) => branchBit (f i)
  | .inr _, some (_, none) => false
  | .inl f, some (i, some (j, false)) => branchInner (f i) j
  | .inl f, some (i, some (j, true)) => branchLeaf (f i) j
  | .inr f, some (i, some (j, false)) => innerBit (f i j)
  | .inr f, some (i, some (j, true)) => leafBit (f i j)

def toFinset {m t : ℕ} (c : Config m t) : Finset (Vertex m t) :=
  Finset.univ.filter (fun v => selected c v = true)

@[simp] theorem mem_toFinset {m t : ℕ} (c : Config m t) (v : Vertex m t) :
    v ∈ toFinset c ↔ selected c v = true := by
  simp [toFinset]

theorem toFinset_independent {m t : ℕ} (c : Config m t) : Independent (toFinset c) := by
  cases c with
  | inl f =>
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp [root, selected]
    · intro i j
      cases h : f i <;> simp [branch, inner, selected, h, branchBit, branchInner]
    · intro i j
      cases h : f i with
      | inl g => simpa [inner, leaf, selected, h, branchInner, branchLeaf] using edge_bits_legal (g j)
      | inr g => simp [inner, selected, h, branchInner]
  | inr f =>
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp [root, branch, selected]
    · intro i j
      simp [branch, selected]
    · intro i j
      simpa [inner, leaf, selected] using edge_bits_legal (f i j)

def ofFinset {m t : ℕ} (s : Finset (Vertex m t)) : Config m t :=
  if root ∈ s then
    .inr (fun i j => packEdge (decide (inner i j ∈ s)) (decide (leaf i j ∈ s)))
  else
    .inl (fun i => if branch i ∈ s then
      .inr (fun j => decide (leaf i j ∈ s))
    else
      .inl (fun j => packEdge (decide (inner i j ∈ s)) (decide (leaf i j ∈ s))))

theorem ofFinset_toFinset {m t : ℕ} (c : Config m t) : ofFinset (toFinset c) = c := by
  cases c with
  | inl f =>
    simp only [ofFinset, mem_toFinset, root, selected, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext i
    cases h : f i with
    | inl g => simp [branch, inner, leaf, selected, h, branchBit, branchInner, branchLeaf]
    | inr g => simp [branch, inner, leaf, selected, h, branchBit, branchInner, branchLeaf]
  | inr f =>
    simp [ofFinset, root, inner, leaf, selected]

theorem toFinset_ofFinset {m t : ℕ} (s : Finset (Vertex m t)) (hs : Independent s) :
    toFinset (ofFinset s) = s := by
  ext v
  rw [mem_toFinset]
  have hedge (i : Fin m) (j : Fin t) :
      ¬ (decide (inner i j ∈ s) = true ∧ decide (leaf i j ∈ s) = true) := by
    simpa using hs.2.2 i j
  simp only [Independent, root, branch, inner, leaf] at hs
  simp only [inner, leaf] at hedge
  cases v with
  | none =>
    by_cases hr : (none : Vertex m t) ∈ s <;> simp [ofFinset, root, selected, hr]
  | some v =>
    rcases v with ⟨i, v⟩
    cases v with
    | none =>
      by_cases hr : (none : Vertex m t) ∈ s
      · have hb : some (i, none) ∉ s := fun hb => hs.1 i ⟨hr, hb⟩
        simp [ofFinset, root, hr, hb, selected, branch, branchBit]
      · by_cases hb : some (i, none) ∈ s <;>
          simp [ofFinset, root, hr, hb, selected, branch, branchBit]
    | some v =>
      rcases v with ⟨j, b⟩
      have hiBits := innerBit_packEdge _ _ (hedge i j)
      have hlBits := leafBit_packEdge _ _ (hedge i j)
      by_cases hr : (none : Vertex m t) ∈ s
      · cases b <;>
          simp [ofFinset, root, hr, selected, inner, leaf, hiBits, hlBits]
      · by_cases hb : some (i, none) ∈ s
        · have hi : some (i, some (j, false)) ∉ s := fun hi => hs.2.1 i j ⟨hb, hi⟩
          cases b <;> simp [ofFinset, root, branch, hr, hb, hi, selected, branchInner, branchLeaf, inner, leaf]
        · cases b <;>
            simp [ofFinset, root, branch, hr, hb, selected, branchInner, branchLeaf, inner, leaf,
              hiBits, hlBits]

/-- Every independent vertex subset corresponds to exactly one configuration. -/
def independentEquiv (m t : ℕ) : Config m t ≃ {s : Finset (Vertex m t) // Independent s} where
  toFun c := ⟨toFinset c, toFinset_independent c⟩
  invFun s := ofFinset s.val
  left_inv := ofFinset_toFinset
  right_inv s := Subtype.ext (toFinset_ofFinset s.val s.property)

instance independentFintype (m t : ℕ) :
    Fintype {s : Finset (Vertex m t) // Independent s} :=
  Fintype.ofEquiv (Config m t) (independentEquiv m t)

def bitSize (b : Bool) : ℕ := if b then 1 else 0

def edgeSize : EdgeChoice → ℕ
  | none => 0
  | some _ => 1

def branchSize {t : ℕ} : BranchConfig t → ℕ
  | .inl f => ∑ j, edgeSize (f j)
  | .inr f => 1 + ∑ j, bitSize (f j)

def configSize {m t : ℕ} : Config m t → ℕ
  | .inl f => ∑ i, branchSize (f i)
  | .inr f => 1 + ∑ i, ∑ j, edgeSize (f i j)

theorem edgeSize_eq (e : EdgeChoice) :
    bitSize (leafBit e) + bitSize (innerBit e) = edgeSize e := by
  cases e with
  | none => rfl
  | some b => cases b <;> rfl

theorem branchSize_eq {t : ℕ} (b : BranchConfig t) :
    bitSize (branchBit b) +
      (∑ j, (bitSize (branchLeaf b j) + bitSize (branchInner b j))) = branchSize b := by
  cases b with
  | inl f => simp [branchSize, branchBit, branchLeaf, branchInner, bitSize, ← edgeSize_eq]
  | inr f => simp [branchSize, branchBit, branchLeaf, branchInner, bitSize]

/-- The configuration size is the actual number of selected graph vertices. -/
theorem card_toFinset {m t : ℕ} (c : Config m t) : (toFinset c).card = configSize c := by
  rw [toFinset, Finset.card_filter]
  change (∑ v : Vertex m t, bitSize (selected c v)) = configSize c
  cases c with
  | inl f =>
    simp only [Vertex, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
      selected, bitSize, Bool.false_eq_true, ↓reduceIte, zero_add, configSize]
    exact Finset.sum_congr rfl (fun i _ => branchSize_eq (f i))
  | inr f =>
    simp only [Vertex, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
      selected, bitSize, Bool.false_eq_true, ↓reduceIte,
      zero_add, configSize]
    congr 1
    exact Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => edgeSize_eq (f i j)))

theorem sum_configured_powers (A : Type*) [Fintype A] (w : A → ℕ) (d : ℕ) :
    (∑ f : Fin d → A, (X : ℕ[X]) ^ (∑ j, w (f j))) =
      (∑ a : A, (X : ℕ[X]) ^ w a) ^ d := by
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro f hf
  exact (Finset.prod_pow_eq_pow_sum Finset.univ (fun j => w (f j)) (X : ℕ[X])).symm

theorem edge_polynomial : (∑ e : EdgeChoice, (X : ℕ[X]) ^ edgeSize e) = 1 + 2 * X := by
  simp [EdgeChoice, Fintype.sum_option, Fintype.sum_bool, edgeSize]

theorem leaf_polynomial : (∑ b : Bool, (X : ℕ[X]) ^ bitSize b) = 1 + X := by
  simp [Fintype.sum_bool, bitSize, add_comm]

theorem branch_polynomial (t : ℕ) :
    (∑ b : BranchConfig t, (X : ℕ[X]) ^ branchSize b) =
      (1 + 2 * X) ^ t + X * (1 + X) ^ t := by
  rw [Fintype.sum_sum_type]
  change (∑ f : Fin t → EdgeChoice, (X : ℕ[X]) ^ (∑ j, edgeSize (f j))) +
    (∑ f : Fin t → Bool, (X : ℕ[X]) ^ (1 + ∑ j, bitSize (f j))) = _
  simp_rw [pow_add, pow_one]
  rw [← Finset.mul_sum, sum_configured_powers, sum_configured_powers,
    edge_polynomial, leaf_polynomial]

theorem config_polynomial (m t : ℕ) :
    (∑ c : Config m t, (X : ℕ[X]) ^ configSize c) =
      ((1 + 2 * X) ^ t + X * (1 + X) ^ t) ^ m + X * (1 + 2 * X) ^ (m * t) := by
  rw [Fintype.sum_sum_type]
  change (∑ f : Fin m → BranchConfig t, (X : ℕ[X]) ^ (∑ i, branchSize (f i))) +
    (∑ f : Fin m → Fin t → EdgeChoice,
      (X : ℕ[X]) ^ (1 + ∑ i, ∑ j, edgeSize (f i j))) = _
  simp_rw [pow_add, pow_one]
  rw [← Finset.mul_sum, sum_configured_powers]
  rw [sum_configured_powers (Fin t → EdgeChoice) (fun f => ∑ j, edgeSize (f j)) m]
  rw [branch_polynomial, sum_configured_powers, edge_polynomial]
  simp [← pow_mul, Nat.mul_comm]

/-- The ordinary generating polynomial of literal independent vertex subsets. -/
def countPolynomial (m t : ℕ) : ℕ[X] :=
  ∑ s : {s : Finset (Vertex m t) // Independent s}, X ^ s.val.card

/-- The number of actual independent vertex subsets of cardinality `k`. -/
def independentCount (m t k : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : {s : Finset (Vertex m t) // Independent s} =>
    s.val.card = k)).card

theorem countPolynomial_coeff (m t k : ℕ) :
    (countPolynomial m t).coeff k = independentCount m t k := by
  unfold countPolynomial independentCount
  rw [Finset.card_filter]
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow, eq_comm]

/-- The polynomial formula is derived from graph independent sets, not postulated. -/
theorem countPolynomial_eq (m t : ℕ) :
    countPolynomial m t =
      ((1 + 2 * X) ^ t + X * (1 + X) ^ t) ^ m + X * (1 + 2 * X) ^ (m * t) := by
  unfold countPolynomial
  rw [← (independentEquiv m t).sum_comp]
  change (∑ c : Config m t, (X : ℕ[X]) ^ (toFinset c).card) = _
  simp_rw [card_toFinset]
  exact config_polynomial m t

#print axioms independentEquiv
#print axioms independent_iff_no_adj
#print axioms card_toFinset
#print axioms countPolynomial_coeff
#print axioms countPolynomial_eq

end ResearchLab.TreeModel
