# Language identification under bounded displacement

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25225730.svg)](https://doi.org/10.5281/zenodo.25225730)

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean theorem](lean/Displacement.lean#L468) · [Exact checks](verification/verify.py) · [Adversarial review](REVIEW.md)

**Yuanhongde Wang** · [zianyan233](https://github.com/zianyan233) · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481) · Independent AI-assisted preprint

**Which smaller languages can prevent identification?** Suppose every target word eventually appears, and the $n$th distinct example has target rank at most $Mn$ after finitely many exceptions. A smaller language can obstruct identification only if its $j$th word has rank at most $Mj$ in the larger language **at every index**, including the earliest ones.

This answers the question immediately before Theorem 37 of Mehrotra, Velegkas, Yu and Zhou, [*Language Generation with Infinite Contamination*, COLT 2026](https://proceedings.mlr.press/v336/mehrotra26a.html), [Appendix D.1, PDF p. 46](https://raw.githubusercontent.com/mlresearch/v336/main/assets/mehrotra26a/mehrotra26a.pdf#page=46). See [TARGET.md](TARGET.md) for the text and literature check. The goal is eventual identification of the exact language from a complete, noiseless presentation. This is not the separate question on generation under noise.

## Exact answer

Let $L[t]$ denote the first $t$ words of $L$ in the common order. For each fixed real $M\ge 1$, a countable family of infinite languages is identifiable on the distinct-example clock **if and only if** each $L$ has a finite witness $T_L\subseteq L$ such that, for every family member $K$,

$$
T_L\subseteq K\subseteq L
\quad\text{and}\quad
|K\cap L[\lfloor Mj\rfloor]|\ge j\quad\text{for every }j\ge1
\quad\Longrightarrow\quad K=L.
$$

The learner sorts the words seen so far and checks their successive ranks in each candidate. Earlier failures can disappear as new words arrive. In the other direction, a smaller language satisfying every rank inequality can continue any legal history that uses only its words. This forces the finite witness.

The distinction between the two clocks matters. On a clock counting **all** occurrences, repetition can buy time before a word is due. The exact condition is then the ordinary tell-tale condition, which excludes every proper family sublanguage containing the witness. The paper also gives the uniformly computable version and a learner for unknown finite bounds.

## A sharp example

Take the positive integers and, for every $k\ge1$, the language obtained by deleting $k+1,\ldots,k+h_k$. Its largest ratio of ambient rank to index is $1+h_k/(k+1)$. Every language here has density one. The answer at $M=2$ can change when each deleted interval grows by just one word.

| Gap length | Identifiable parameters on the distinct clock |
| --- | --- |
| $1$ | $M=1$ |
| $k+1$ | $1\le M<2$ |
| $k+2$ | $1\le M\le 2$ |
| $(k+1)^2$ | Every finite $M\ge1$ |

## Verification

Lean 4.33.1 checks the infinite-stream characterization for nondecreasing integer rank bounds B(n) ≥ n and both clocks. Effective learners, the first-occurrence reduction and parameter examples are paper arguments. Eight axiom reports use only standard axioms.

[Lean source](lean/Displacement.lean) · [Axiom report](lean/axioms.log) · [Exact checks](verification/verify.py) · [Recorded output](verification/verify.log) · [Scope and reproduction](STATUS.md)

AI tools assisted research, writing, formalization and internal review. This is not external peer review. [Citation](CITATION.cff) · [License](LICENSE)
