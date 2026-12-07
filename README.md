# Verified Calamari MPC-in-the-Head MQ/SIS Sigma Protocol in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-calamari/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-calamari/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Sigma Protocols for MQ, PKP and SIS, and Fishy Signature Schemes* by Ward Beullens (EUROCRYPT 2020, Part III, LNCS 12107, pp. 183–211 / [IACR ePrint 2020/052](https://eprint.iacr.org/2020/052)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Calamari** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Polar Form Bilinearity (`PolarBilinearMQForm.lean`)**: Proves that for any inhomogeneous quadratic map `F(x) = Q(x) + L(x) + c_0`, `G(x, y) = F(x + y) - F(x) - F(y) + F(0)` cancels both linear `L` and constant `c_0`, yielding a strictly symmetric bilinear form!
- **Additive `N`-Party Decomposition (`AdditiveMPCInTheHeadShare.lean`)**: Proves exact identity reconstructing `F(∑_{i=1}^N x_i)` from individual shares and pairwise polar evaluations without revealing `x` when `N - 1` shares are opened.
- **Logarithmic Seed-Tree Cost (`SeedTreeOpeningCost.lean`)**: Proves `k` sibling seeds reveal `2^k - 1` leaves while hiding the single unopened leaf `i^*`, strictly beating `2^k - 1` linear seed cost for `k ≥ 2`.
- **2-Challenge Special Soundness (`CalamariSoundnessExtractor.lean`)**: Exhibits bilinearity breakdown when `+ F(0)` is dropped on inhomogeneous MQ systems, and proves witness extraction `x` from two transcripts with distinct unopened party indices `i_1 ≠ i_2` under binding commitments!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Polar differential `G(x, y) = F(x + y) - F(x) - F(y) + F(0)` symmetry and exact bilinearity for quadratic maps `F` | `polarMQ2_closed_form`, `polarMQ2_symm`, `polarMQ2_add_left`, `polarMQ2_add_right`, `polarMQ2_smul_left` | [`PolarBilinearMQForm.lean`](VerifiedCalamari/PolarBilinearMQForm.lean) |
| `N`-party additive sharing `x = ∑ x^{(i)}` decomposing quadratic `F(∑ x^{(i)})` into local shares + bilinear cross-terms | `two_party_mq_share_identity`, `three_party_mq_share_identity`, `missing_share_uniquely_completes_secret`, `opened_shares_bijection`, `finset_additive_reconstruction` | [`AdditiveMPCInTheHeadShare.lean`](VerifiedCalamari/AdditiveMPCInTheHeadShare.lean) |
| `O(log_2 N)` sibling-path seed-tree opening vs. `(N - 1)` naive seed openings | `seed_tree_strictly_smaller_from_depth_two`, `covered_leaves_partition`, `sibling_subtree_sums_to_all_but_one`, `tau_repetitions_seed_cost`, `concrete_calamari_n64_saving` | [`SeedTreeOpeningCost.lean`](VerifiedCalamari/SeedTreeOpeningCost.lean) |
| Non-homogeneous `F(0) ≠ 0` polar bilinearity failure counterexample and 2-challenge special soundness extractor | `naive_polar_without_f0_breaks_bilinearity`, `sum_fin_two`, `same_hidden_party_fails_extraction_counterexample`, `distinct_hidden_parties_extract_secret`, `extracted_sum_matches_committed_witness` | [`CalamariSoundnessExtractor.lean`](VerifiedCalamari/CalamariSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Inhomogeneous Constant-Term Polar Defect When `+ F(0)` Is Omitted ([`CalamariSoundnessExtractor.lean`](VerifiedCalamari/CalamariSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Writing the polar form casually as `F(x + y) - F(x) - F(y)` (valid only for homogeneous `F(0) = 0`) leaves residual `-c_0`, breaking bilinearity `G(x_1 + x_2, y) ≠ G(x_1, y) + G(x_2, y)` whenever `F(0) = c_0 ≠ 0`!
   - **Our Solution**: We construct an explicit `c_0 ≠ 0` bilinearity counterexample and prove `G(x, y) = F(x + y) - F(x) - F(y) + F(0)` restores exact bilinearity over every `[CommRing R]` (including characteristic `2`!).
2. **Same-Unopened-Party Challenge Rewind Failure (`i_1 = i_2`, [`CalamariSoundnessExtractor.lean`](VerifiedCalamari/CalamariSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Rewinding only the first-phase linear combination challenge while keeping the same hidden party `i^*` never exposes `x^{(i^*)}`.
   - **Our Solution**: We prove `i_1 ≠ i_2` together with commitment binding uniquely determines every share `x^{(1)}, …, x^{(N)}`.

## Scope

This repository mechanizes inhomogeneous MQ polar bilinearity, `N`-party additive MPC-in-the-head decomposition, seed-tree communication bounds, and special-soundness extraction of Calamari.

## Axiom Audit

[`VerifiedCalamari/Audit/Axioms.lean`](VerifiedCalamari/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedCalamari/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_calamari,
  author       = {Xu, Hao},
  title        = {{Verified Calamari}: A {Lean~4} Formalization of Polar Bilinear {MQ} Forms, Additive {MPC}-in-the-Head Shares, Seed-Tree Openings, and Missing-Offset Soundness Repair},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-calamari}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Sigma Protocols for MQ, PKP and SIS, and Fishy Signature Schemes* by Ward Beullens (EUROCRYPT 2020, Part III, LNCS 12107, pp. 183–211 / [IACR ePrint 2020/052](https://eprint.iacr.org/2020/052)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
