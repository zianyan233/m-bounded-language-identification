STATUS: SOLVED

## Result

Theorem 1 of the [preprint](paper/main.pdf) answers the identification question before Theorem 37 in [COLT 2026, Appendix D.1](https://proceedings.mlr.press/v336/mehrotra26a.html). The finite witness need only separate proper sublanguages satisfying every rank inequality. Corollary 5 handles repetitions on both clocks. Theorem 6 gives the effective characterization under uniformly decidable membership and computable cutoffs. Proposition 7 realizes sharp open and closed thresholds with cofinite languages.

## Evidence and limits

* [Target](TARGET.md) records the exact question and a search through 15 December 2026. The search establishes no priority guarantee. Separate records for some other sprint lanes were unavailable.
* [Lean 4 and Mathlib](lean/Displacement.lean) prove both directions for arbitrary monotone budgets dominating the identity and the elapsed-time reduction. [Locked build](lean/build.log), [audit](lean/audit.log) and [fresh kernel replay](lean/fresh.log) passed. There are no proof placeholders. All eight axiom reports contain only the three standard axioms.
* [Exact Python checks](verification/verify.log) passed. These checks stress the finite combinatorics and illustrate the infinite theorem.
* [Referee audit](REVIEW.md) supplies a separate adversarial construction and a different learner. No unresolved mathematical gap was found. This was a same-session reconstruction with machine checks. No external referee reviewed the manuscript.
* The first-occurrence reduction, effective version and applications are proved on paper. The result concerns identification on complete noiseless presentations. The separate generation-density question is outside scope.

This is a local independent preprint, with no claim of publication at COLT.
