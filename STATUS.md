# Verification and scope

**Problem source:** [COLT 2026 · Mehrotra, Velegkas, Yu and Zhou, Appendix D.1, p. 46, before Theorem 37](https://raw.githubusercontent.com/mlresearch/v336/main/assets/mehrotra26a/mehrotra26a.pdf#page=46).

Lean 4.33.1 checks the infinite-stream characterization for nondecreasing integer rank bounds B(n) ≥ n and both clocks. Effective learners, the first-occurrence reduction and parameter examples are paper arguments. Eight axiom reports use only standard axioms.

The source and its [probe file](lean/Probe.lean) were compiled separately against the pinned Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` with one worker and warnings treated as errors. Each named declaration in the [raw probe output](lean/axioms.log) depends only on a subset of `propext`, `Classical.choice` and `Quot.sound`. This is an axiom audit, not a replay of all Mathlib dependencies from scratch.

The Python checks include 132 monotone budgets, 103,497 legal histories, 87,066 continuations, 94,088 examples of repaired early failures and 4,650 adversarial splices.

## Reproduce

From the repository root, with Lean via elan, Python 3.10+, Bash and a TeX installation:

```sh
sha256sum -c SHA256SUMS
python3 -I -B verification/verify.py | diff -u verification/verify.log -
(cd lean && lake exe cache get $(awk '/^(public )?import Mathlib\./ {print $NF}' Displacement.lean))
bash lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The PDF is included. Rebuilding it can change its binary digest through metadata. The results are from an AI-assisted research preprint and have not been externally peer reviewed.
