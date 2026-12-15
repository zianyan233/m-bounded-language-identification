# Lane 23 · Locked target · 15 December 2026

Anay Mehrotra, Grigoris Velegkas, Xifan Yu and Felix Zhou,
[*Language Generation with Infinite Contamination*](https://proceedings.mlr.press/v336/mehrotra26a.html),
39th Conference on Learning Theory (COLT 2026), PMLR **336**, 5053–5112,
entry `pmlr-v336-mehrotra26a`. Appendix D.1, “Hardness of Identification,”
[printed PDF p. 46](https://raw.githubusercontent.com/mlresearch/v336/main/assets/mehrotra26a/mehrotra26a.pdf#page=46)
(volume p. 5098), immediately before Theorem 37. The unnumbered open question reads verbatim

> We leave a full characterization of identification for $M$-bounded adversaries as an interesting open question.

The proceedings PDF has SHA-256
`47a10cf99871873050cbf01a596288c601b19708c743ca73850f274cf9a29cb8`.
The [authors' preprint](https://arxiv.org/abs/2511.07417) poses the question in §7.1 before Theorem 7.6. The proceedings version controls.

## Model and goal

The identification game on PDF p. 2 and the example in Theorem 37 concern complete, noiseless positive presentations. For each fixed real $M\ge 1$, characterize exactly the countable collections of infinite languages for which one learner, observing finite prefixes, eventually stabilizes at the correct index on **every** such presentation obeying Definition 33 (pp. 43–44). At every sufficiently late step $n$, the presented word has canonical target rank at most $Mn$, starting ranks and time at one. There is no given bound on the exceptional prefix. The universe and induced order are in Appendix F.2.

Treat both presentations without repetitions (also the first-occurrence convention of Appendix F.6) and those with duplicates counted in elapsed time (p. 2, footnote 1 and Definition 33). Distinguish unrestricted rules from effective learners and state any collection access used, as in Appendix F.5. The separate problem on generation density on PDF p. 51 is outside this target.

## Prior work and overlap check

I compared all 122 entries in `existing_repos.txt`, the extra exclusion `exact-planar-dag-covers`, and the available sprint targets for lanes 07–10 and 13–16. None selects this problem. The earlier list-generation project studies a different problem. I could not inspect separate target records for lanes absent from the shared sprint directory.

Through 15 December 2026 I found no public resolution. I searched the question text, the authors and title, “M-bounded adversaries,” “bounded displacement,” curriculum order, tell-tales and identification, including searches of arXiv and GitHub. Checks included the [language generation bibliography](https://languagegeneration.github.io/), the [GenLimitLib map, entry 17](https://github.com/pengzhang91/generation-in-the-limit-lib), and [Kleinberg and Wei at STOC 2026](https://acm-stoc.org/stoc2026/toc.html). The latter concerns partial enumeration and an intermediate output language. The library records bounded-displacement results in the source paper. Neither lists a solution of the exact identification problem above. This is a literature search as of the stated date, with no claim about unindexed work or later releases.

A follow-up GitHub README search for bounded displacement with identification and language generation led to the [GenLimitLib paper map](https://github.com/pengzhang91/generation-in-the-limit-lib/blob/main/GenLimitLean/PaperMaps/Paper17_InfiniteContamination.md). Its Theorem 7.6 entry proves the one-point deletion obstruction. It gives no criterion for an arbitrary family. A separate search for “M-bounded” with Mehrotra returned no repositories. The newer trace-coloring target in lane 29 asks a different question.
