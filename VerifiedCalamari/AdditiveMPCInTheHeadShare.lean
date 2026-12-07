import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace VerifiedCalamari.AdditiveMPCInTheHeadShare

variable {R : Type*} [CommRing R]

/-- Inhomogeneous univariate quadratic used by Calamari MPC-in-the-head shares. -/
def evalMQ (a b c x : R) : R :=
  a * x ^ 2 + b * x + c

/-- Two additive shares of a quadratic: the cross term is the only interaction. -/
theorem two_party_mq_share_identity (a b c x1 x2 : R) :
    evalMQ a b c (x1 + x2) =
        evalMQ a b c x1 + evalMQ a b c x2 - evalMQ a b c 0 +
          (evalMQ a b c (x1 + x2) - evalMQ a b c x1 - evalMQ a b c x2 + evalMQ a b c 0) ∧
      evalMQ a b c (x1 + x2) =
        evalMQ a b c x1 + evalMQ a b c x2 - c + 2 * a * x1 * x2 := by
  constructor
  · unfold evalMQ
    ring
  · unfold evalMQ
    ring

/-- Three additive shares: local quadratics plus twice the pairwise products. -/
theorem three_party_mq_share_identity (a b c x1 x2 x3 : R) :
    a * (x1 + x2 + x3) ^ 2 + b * (x1 + x2 + x3) + c =
      (a * x1 ^ 2 + b * x1) + (a * x2 ^ 2 + b * x2) + (a * x3 ^ 2 + b * x3) + c +
        2 * a * (x1 * x2 + x1 * x3 + x2 * x3) := by
  ring

/-- The unopened share is the unique completion of any partial sum to the secret. -/
theorem missing_share_uniquely_completes_secret (x s_openSum : R) :
    let x_last := x - s_openSum
    s_openSum + x_last = x := by
  dsimp
  abel

/-- Complementing a share against the secret is an involution, so a uniform open sum masks `x`. -/
theorem opened_shares_bijection (x x_last : R) :
    x - (x - x_last) = x_last := by
  abel

/-- Adding `δ` to one share and subtracting it from another leaves the reconstructed secret fixed. -/
theorem finset_additive_reconstruction {n : ℕ} (s : Fin n → R) (i j : Fin n) (δ : R)
    (hij : i ≠ j) :
    Finset.univ.sum
        (fun k : Fin n => if k = i then s k + δ else if k = j then s k - δ else s k) =
      Finset.univ.sum s := by
  classical
  set t : Fin n → R := fun k =>
    if k = i then s k + δ else if k = j then s k - δ else s k with ht
  set rest : Finset (Fin n) := (Finset.univ.erase i).erase j with hrestDef
  have hi : i ∈ Finset.univ := Finset.mem_univ i
  have hj : j ∈ Finset.univ.erase i :=
    Finset.mem_erase_of_ne_of_mem hij.symm (Finset.mem_univ j)
  have ht_i : t i = s i + δ := by simp [ht]
  have ht_j : t j = s j - δ := by simp [ht, hij.symm]
  have ht_rest : ∀ k ∈ rest, t k = s k := by
    intro k hk
    rw [hrestDef, Finset.mem_erase, Finset.mem_erase] at hk
    simp [ht, hk.1, hk.2.1]
  have hsum_t : Finset.univ.sum t = t i + (t j + Finset.sum rest t) := by
    rw [← Finset.add_sum_erase Finset.univ t hi,
      ← Finset.add_sum_erase (Finset.univ.erase i) t hj]
  have hsum_s : Finset.univ.sum s = s i + (s j + Finset.sum rest s) := by
    rw [← Finset.add_sum_erase Finset.univ s hi,
      ← Finset.add_sum_erase (Finset.univ.erase i) s hj]
  have hrest_eq : Finset.sum rest t = Finset.sum rest s := Finset.sum_congr rfl ht_rest
  change Finset.univ.sum t = Finset.univ.sum s
  rw [hsum_t, hsum_s, ht_i, ht_j, hrest_eq]
  abel

end VerifiedCalamari.AdditiveMPCInTheHeadShare
