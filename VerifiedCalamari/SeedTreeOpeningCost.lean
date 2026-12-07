import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace VerifiedCalamari.SeedTreeOpeningCost

/-- Parties in a complete binary seed tree of depth `d` (`N = 2^d`). -/
def parties (d : ℕ) : ℕ := 2 ^ d

/-- Sibling seeds sent to open every leaf but one: one seed per level. -/
def siblingOpeningSeeds (d : ℕ) : ℕ := d

/-- Individual seeds sent if each opened leaf carries its own seed. -/
def naiveOpeningSeeds (d : ℕ) : ℕ := parties d - 1

/-- From depth two on, the sibling opening is strictly shorter than listing opened leaves. -/
theorem seed_tree_strictly_smaller_from_depth_two (d : ℕ) (hd : 2 ≤ d) :
    d < 2 ^ d - 1 := by
  have step : ∀ n : ℕ, 2 ≤ n → n + 1 < 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => omega
      | succ m =>
        by_cases hm : 2 ≤ m + 1
        · have hlt : m + 2 < 2 ^ (m + 1) := ih hm
          have hle : m + 3 ≤ 2 ^ (m + 1) := by omega
          have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
          have hdouble : 2 ^ (m + 1) < 2 ^ (m + 1) + 2 ^ (m + 1) :=
            Nat.lt_add_of_pos_right hpos
          have hpow : 2 ^ (m + 1) + 2 ^ (m + 1) = 2 ^ (m + 2) := by
            rw [← Nat.mul_two, ← Nat.pow_succ]
          omega
        · have hm0 : m = 0 := by omega
          subst hm0
          decide
  have hlt : d + 1 < 2 ^ d := step d hd
  omega

/-- The hidden leaf plus the opened leaves partition the tree. -/
theorem covered_leaves_partition (d : ℕ) : 1 + (2 ^ d - 1) = 2 ^ d := by
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

/-- Subtree sizes along the sibling path: `1 + 2 + … + 2^{d-1} = 2^d - 1`. -/
theorem sibling_subtree_sums_to_all_but_one (d : ℕ) :
    (Finset.range d).sum (fun i => 2 ^ i) + 1 = 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    calc
      (Finset.range d).sum (fun i => 2 ^ i) + 2 ^ d + 1
          = ((Finset.range d).sum (fun i => 2 ^ i) + 1) + 2 ^ d := by omega
      _ = 2 ^ d + 2 ^ d := by rw [ih]
      _ = 2 ^ (d + 1) := by rw [← Nat.mul_two, ← Nat.pow_succ]

/-- Across `τ` repetitions the sibling opening never costs more seeds than the naive opening. -/
theorem tau_repetitions_seed_cost (τ d : ℕ) (hd : 1 ≤ d) :
    τ * d ≤ τ * (2 ^ d - 1) := by
  have hle : d ≤ 2 ^ d - 1 := by
    cases d with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ m =>
        exact Nat.le_of_lt
          (seed_tree_strictly_smaller_from_depth_two (m + 2) (by omega))
  exact Nat.mul_le_mul_left τ hle

/-- Calamari with `N = 64` parties (`d = 6`) saves `57` seeds per repetition. -/
theorem concrete_calamari_n64_saving :
    parties 6 = 64 ∧ 6 < 63 ∧ 63 - 6 = 57 := by
  decide

end VerifiedCalamari.SeedTreeOpeningCost
