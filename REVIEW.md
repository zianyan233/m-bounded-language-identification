# Adversarial referee audit

**Verdict** — I found no unresolved mathematical gap in the characterization. The proof below checks the two implications independently of the paper's locking lemma and its learner. The review also covers the clock convention, effectiveness and the endpoint examples. It was conducted in the same AI session using a separate derivation, exhaustive adversarial tests and kernel checking. No separate human or AI referee is represented as having signed off.

## Scope checked against the source

The [published paper](https://proceedings.mlr.press/v336/mehrotra26a.html) describes identification on PDF p. 2 and asks the locked question directly before Theorem 37. In that example the guesses concern the whole enumerated language. The proof uses complete presentations without noise. Definition 33 bounds the canonical target rank at sufficiently late times. It places no limit on the number of early violations. The source also studies other tasks, including generation under contamination. The claimed solution here is for its identification question.

The main ambiguity is real. Footnote 1 allows duplicates. Appendix F.6 discusses applying assumptions to the distinct sequence. Their clocks lead to different criteria, already for M = 1. Both are included. The review takes the universe to have the stated common order, and each language to be infinite. The index for an extensionally repeated language is its least representative. If a hidden label had to distinguish two identical copies, even a full presentation could not distinguish them.

## Independent reconstruction on the distinct clock

Let $B(n)\ge n$ be nondecreasing. Call a proper family sublanguage $K$ of $L$ a rival if $K$ contains at least $j$ elements among the first $B(j)$ elements of $L$ for every positive integer $j$. A witness is a finite subset of $L$ missed in part by every rival.

### Attack on necessity by a direct diagonal argument

Suppose $L$ has no witness. Try to defeat an arbitrary identifier by maintaining a history whose content equals the whole canonical prefix $L[t]$. Initially $t=0$. The following stage preserves legality for $L$ from the first round.

1. Choose a rival $K$ containing $L[t]$. Its first $t$ words are exactly those already given. Their previous order is immaterial because each past rank in $K$ is at most the rank in $L$.
2. Continue with words $k_{t+1},k_{t+2},\ldots$ in canonical order in $K$. The rival inequalities guarantee legality for $L$. This continuation would be a complete legal presentation of $K$ if followed forever.
3. At some step $s>t$ the learner must predict a language different from $L$ or fail on $K$ outright. In the former case interrupt at that step. Let $R$ be the largest ambient rank used. Append the missing members of $L[R]$ in increasing order. At each append the least missing rank is at most the new round number, so the bound holds. The new length is exactly $R\ge s>t$.

The successive full prefixes exhaust $L$, and the errors occur at strictly increasing times. This also rules out a learner allowed to use the entire order of observations. Importantly the adversary never needs a fresh allowance of exceptions when it changes rival. A merely eventual inequality for each separate rival would invalidate step 2.

### Attack on sufficiency with a different learner

Consider all pairs $(i,c)$ of a candidate and a positive integer in a fixed enumeration. At time $n$, examine the first $n$ pairs. Accept a pair if all data are in $L_i$, the data cover both the witness and $L_i[c]$, and for every $c\le m\le n$ the **actual first** $m$ inputs are contained in $L_i[B(m)]$. Predict the language of the earliest accepted pair with its canonical index, or an arbitrary default if necessary.

For the target, choose $c$ large enough that the bound holds thereafter and $B(c)$ covers every earlier exceptional rank. Such a pair eventually passes forever. For any pair passing infinitely often, all target words must be in its language, and all its required positive evidence must be in the target. For $m\ge c$, one later acceptance certifies the rival inequality at $m$ using distinctness of the actual first $m$ examples. For $m<c$ it follows from inclusion of $L_i[c]$ in the target and $B(m)\ge m$. Hence the witness forces equality. Only finitely many pairs precede the successful one, so earlier wrong languages disappear permanently. This derivation uses onset guesses and ordered histories. It corroborates the paper's conclusion without assuming that its rule can repair old tests.

## Attempts to break the main proof

| Potential failure | Check and disposition |
| --- | --- |
| A large first rank permanently excludes the target. | The test at $j$ uses the current $S_n$. Eventually all finitely many early $j$ are covered by complete enumeration. For every later $j$, monotonicity and absorption of the exceptional ranks work simultaneously. |
| Rejecting every proper sublanguage with the same limiting density would suffice. | The families missing one finite interval all have density one. The maximal rank ratio is attained immediately following the deletion. The examples separate eventual from all-index tests. |
| The sublanguage extension might reuse an input or starve a word. | The ordered continuation always chooses the least unused word. Lean allows arbitrary legal padding but forces each word at a cofinal checkpoint. |
| Repeating the lock with an elapsed clock may have no filler. | Include the first word in the witness. It belongs to the rival and has rank one. At every finite stage waiting for a specific missing word terminates since the budget goes to infinity. |
| The construction assumes control of an uncomputable stabilization time. | No onset or last error is queried. In the effective extraction, a search may run forever after the last printed word. This is uniform enumeration of finite sets, with no test for completion. |
| Different indices might encode the same language. | The semantic learner stabilizes at the least true index. The effective search detects inequivalence by dovetailing over finite word witnesses, so repetitions of a correct language cannot create a false error. |
| Real multiplication and rounding at a cutoff may reverse an endpoint. | For integer rank $a$, $a\le\lfloor Mj\rfloor$ iff $a\le Mj$. For a gap of length $h_k$, the extremal ratio is $1+h_k/(k+1)$. Exact equality makes the proper sublanguage a rival. Adding one to the rounded gap length puts it strictly above the cutoff. |
| Unknown finite bounds allow distinct false rivals to reappear. | Enumerate candidate and integer-bound pairs together. A true pair has only finitely many predecessors. Recurring admission of any of those fixed pairs implies equality even when its bound is smaller than the actual one. |

## Formal and computational cross-checks

* The Lean predicate **Text** quantifies over all streams with exact membership, total coverage, the chosen freshness condition and an existential onset. **Causal** prevents the prediction from inspecting the unused tail. The finite-history extension and diagonal construction prove necessity. The lower-bound argument only needs streams legal from the start. Sufficiency is proved for the larger eventual class.
* **Room** at zero-based offset $m$ forbids a blocker of size at most $m$ from using up all eligible choices on the distinct clock. **room_iff** derives equivalence to existence of $m+1$ distinct eligible words. This is the correct index shift for the rank test. **repeats** separately eliminates the blocking condition on the elapsed clock.
* The compiled module was checked with Lean's kernel replay. The [build log](lean/build.log) contains all eight axiom reports. The reusable [audit](lean/audit.sh) checks the reports, the source and the module. The standard replay uses the imported environment. The additional [fresh replay](lean/fresh.log) succeeded with the imported declarations and the project replayed from an empty environment using the Lean kernel. The proof of uniform computability, examples and parameter corollaries are paper arguments.
* [Python verification](verification/verify.py) compares a separate slot assignment search, all permutations and maximal blocking sets. It checks that even adversarially ordered feasible prefixes admit completion. The additional diagonal tests use 4,650 resets of the kind in the independent necessity proof. The family test includes a competitor that wins wrongly if a required witness is dropped. The [recorded counts](verification/verify.log) are finite tests only.

No literature search certifies priority. The source and date limits of the novelty check are recorded in [TARGET.md](TARGET.md).
