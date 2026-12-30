# A Class of Permutation Polynomials Involving Linear Maps in Even Characteristic (Lean 4)

Self-contained pure-Mathlib Lean 4 (`v4.35.0`) formalization of Ruikai Chen,
*A class of permutation polynomials involving linear maps in even characteristic*
([arXiv:2612.46533](https://arxiv.org/abs/2612.46533)).

## Formalized Results (13/13 Main Theorems & Propositions)

All statements live in `namespace EvenCharPermPoly` in both [`Challenge.lean`](Challenge.lean)
(pure-Mathlib interface, 308 lines, zero custom definitions) and [`Solution.lean`](Solution.lean)
(complete proofs, zero `sorry`/`admit`/`native_decide`, standard axioms only:
`propext`, `Classical.choice`, `Quot.sound`).

| Paper Result | Lean Declaration (`EvenCharPermPoly.*`) | Module |
|---|---|---|
| Theorem 1 | `perm_criterion_kernel_trace` | `GeneralCriteria` |
| Corollary 2 | `not_perm_of_even_quot_and_singular` | `GeneralCriteria` |
| Proposition 3 | `finrank_relations_of_perm` | `GeneralCriteria` |
| Theorem 4 | `perm_criterion_trace_form` | `GeneralCriteria` |
| Theorem 5 | `perm_criterion_coprime` | `GeneralCriteria` |
| Theorem 6 | `perm_rank_one_iff` | `ExplicitCases` |
| Theorem 7 | `perm_rank_two_trace_ker_iff` | `ExplicitCases` |
| Theorem 8 | `perm_singular_rank_two_iff` | `ExplicitCases` |
| Theorem 9 | `perm_subfield_kernel_iff` | `ExplicitCases` |
| Theorem 10 | `perm_trace_construction_iff` | `ExplicitCases` |
| Theorem 11 | `pi_image_subspace_iff` | `CompleteClassification` |
| Theorem 12 | `perm_k1_classification` | `CompleteClassification` |
| Theorem 13 | `perm_k1_artin_schreier_iff` | `CompleteClassification` |

## Repository Layout

- `Challenge.lean` (308 lines): pure-Mathlib theorem statements only.
- `Solution.lean` (309 lines): verbatim theorem statements proved via `EvenCharPermPoly`.
- `EvenCharPermPoly.lean` (6 lines): library root module.
- `EvenCharPermPoly/FiniteFieldBasics.lean` (1,251 lines): Frobenius power arithmetic, subfields `F_{q^m}`, relative trace sums, trace-form orthogonality, and `q`-linear polynomial representation.
- `EvenCharPermPoly/GeneralCriteria.lean` (1,019 lines): Theorems 1–5 (plus Corollary 2 and Proposition 3).
- `EvenCharPermPoly/ExplicitCases.lean` (3,063 lines): Theorems 6–10, including rank-1, rank-2 on `ker Tr_3`, subfield-kernel, and trace constructions.
- `EvenCharPermPoly/CompleteClassification.lean` (3,571 lines): Theorem 11 (solving Chase–Lisońek Problem 3.7 for `k = 1`), Chevalley–Warning & base-`q` digit vanishing lemmas (Lemma 12), Theorem 12, and Theorem 13.
- `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`.

## Toolchain & Verification

- **Lean**: `leanprover/lean4:v4.35.0`
- **Mathlib**: commit `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Build**: `lake build`
- **Strict verification**: all library modules and `Solution.lean` compile with `-DwarningAsError=true`; `Challenge.lean` vs. `Solution.lean` is verified with `lake comparator` across Lean's default kernel, `nanoda_bin`, and `con-ron --verified`.

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
