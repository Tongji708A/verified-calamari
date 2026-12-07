import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

namespace VerifiedCalamari.CalamariSoundnessExtractor

/-- Inhomogeneous square `F(x) = x^2 + 5`, so `F(0) = 5`. -/
def inhomogeneousSquare (x : ℤ) : ℤ :=
  x ^ 2 + 5

/-- Polar form that drops the constant correction `+ F(0)`. -/
def badPolar (x y : ℤ) : ℤ :=
  inhomogeneousSquare (x + y) - inhomogeneousSquare x - inhomogeneousSquare y

/-- Dropping `+ F(0)` destroys left-additivity:
`badPolar (1 + 1) 1 = -1` while `badPolar 1 1 + badPolar 1 1 = -6`. -/
theorem naive_polar_without_f0_breaks_bilinearity :
    inhomogeneousSquare 0 = 5 ∧
      inhomogeneousSquare 0 ≠ 0 ∧
        badPolar (1 + 1) 1 = -1 ∧
          badPolar 1 1 + badPolar 1 1 = -6 ∧
            badPolar (1 + 1) 1 ≠ badPolar 1 1 + badPolar 1 1 := by
  decide

/-- Additive shares of the secret `10`: party 1 holds `3`, party 2 holds `7`. -/
def sharesOf10 : Fin 2 → ℤ :=
  fun i => if i = 0 then 3 else 7

/-- Additive shares of the distinct secret `99`: party 1 holds `3`, party 2 holds `96`. -/
def sharesOf99 : Fin 2 → ℤ :=
  fun i => if i = 0 then 3 else 96

/-- Sum of a function on `Fin 2`. -/
theorem sum_fin_two (f : Fin 2 → ℤ) : Finset.univ.sum f = f 0 + f 1 := by
  classical
  have hmem : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ 0
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin 2)) f hmem]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by
    ext k
    constructor
    · intro hk
      have hkne : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hklt : k.val < 2 := k.isLt
      have hval : k.val = 0 ∨ k.val = 1 := by omega
      rcases hval with h0 | h1
      · exact absurd (Fin.ext h0) hkne
      · rw [Finset.mem_singleton]
        exact Fin.ext h1
    · intro hk
      rw [Finset.mem_singleton] at hk
      rw [hk]
      exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 1⟩
  rw [herase, Finset.sum_singleton]

/-- Hiding the same party in both transcripts does not determine the secret.
Both openings leave party `2` (`Fin` index `1`) unopened and show the opened
share `3`, yet the committed secrets are `10 = 3 + 7` and `99 = 3 + 96`. -/
theorem same_hidden_party_fails_extraction_counterexample :
    (1 : Fin 2) = 1 ∧
      Finset.univ.sum sharesOf10 = 10 ∧
        Finset.univ.sum sharesOf99 = 99 ∧
          sharesOf10 ≠ sharesOf99 ∧
            sharesOf10 0 = 3 ∧
              sharesOf99 0 = 3 ∧
                ∀ j : Fin 2, j ≠ 1 → sharesOf10 j = sharesOf99 j := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_fin_two]
    decide
  · rw [sum_fin_two]
    decide
  · intro h
    have h1 : sharesOf10 1 = sharesOf99 1 := congr_fun h 1
    simp [sharesOf10, sharesOf99] at h1
  · decide
  · decide
  · intro j hj
    have hklt : j.val < 2 := j.isLt
    have hval : j.val = 0 ∨ j.val = 1 := by omega
    rcases hval with h0 | h1
    · have hj0 : j = 0 := Fin.ext h0
      subst hj0
      decide
    · exact absurd (Fin.ext h1) hj

/-- Share recovered from two transcripts that hide different parties.
`o1` opens every party except `i1`; `o2` opens every party except `i2`. -/
def extractShare {n : ℕ} {R : Type*} (i1 : Fin n) (o1 o2 : Fin n → R) (j : Fin n) : R :=
  if j = i1 then o2 i1 else o1 j

/-- Distinct hidden parties and binding openings recover every committed share. -/
theorem distinct_hidden_parties_extract_secret {n : ℕ} {R : Type*}
    (s o1 o2 : Fin n → R) (i1 i2 : Fin n) (hneq : i1 ≠ i2)
    (h1 : ∀ j : Fin n, j ≠ i1 → o1 j = s j)
    (h2 : ∀ j : Fin n, j ≠ i2 → o2 j = s j) :
    ∀ j : Fin n, extractShare i1 o1 o2 j = s j := by
  intro j
  by_cases hj : j = i1
  · rw [hj]
    simp [extractShare]
    exact h2 i1 hneq
  · simp [extractShare, hj, h1 j hj]

/-- The extracted share vector sums to the committed witness. -/
theorem extracted_sum_matches_committed_witness {n : ℕ} {R : Type*} [AddCommMonoid R]
    (s o1 o2 : Fin n → R) (i1 i2 : Fin n) (hneq : i1 ≠ i2)
    (h1 : ∀ j : Fin n, j ≠ i1 → o1 j = s j)
    (h2 : ∀ j : Fin n, j ≠ i2 → o2 j = s j) :
    Finset.univ.sum (extractShare i1 o1 o2) = Finset.univ.sum s := by
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact distinct_hidden_parties_extract_secret s o1 o2 i1 i2 hneq h1 h2 j

end VerifiedCalamari.CalamariSoundnessExtractor
