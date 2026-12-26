# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who chose the paper and asked for its formalization.
- Formalization: Claude Code 2.1.358, in the VS Code extension, with the model Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and its sub-agents, in one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill.
- Review: no person has reviewed the proofs. Sub-agents independent of the writer (Claude Opus 5.6)
  checked the statements against the printed pages, compared the proofs with the paper's arguments and with
  Harary (1953), and checked the report's findings and its account of the literature.

## First formalization (2026-12-26)

How it was made:

- The main session read the printed pages and their figures (there is no TeX source), wrote the inventory of the
  paper's claims, the statements and the Challenge.
- An independent sub-agent checked every statement against the pages. The claims that it found missing were added,
  among them those on s-graphs as s-digraphs and on the lines within and between the two subsets.
- The main session wrote the proofs, those of the results of Harary (1953) and Harary (1955) included, the Solution
  and the audit, and ran the route check and Comparator.
- An independent sub-agent compared the proofs and the changed statements with the paper and with Harary (1953). It
  found claims of pp. 277, 278 and 280 without a theorem, and docstrings that said more than the paper. It
  confirmed that a step of the proof of Theorem 2 in Harary (1953) is false.
- The main session searched the literature and wrote the documents.
- An independent sub-agent checked the report and the README against the paper, Harary (1953) and the later works. Its
  corrections were applied, and the claim of p. 279 on units of four entities was formalized.

Figures, from the start, 2026-12-26 08:22 (UTC−08:00), to the commit that completes the first version of
[`REPORT.md`](REPORT.md), 2026-12-26 09:23 (UTC−08:00), from the session transcript:

| | |
| --- | --- |
| Elapsed | 1.0 h |
| Sub-agents | 4, at most 2 at once |
| Sub-agents' work | 0.4 h; 151 tool calls; tokens: 0.14M output, 0.76M input, 5M cache reads |
| Main session | 266 tool calls; tokens: 0.36M output, 1.34M input, 33M cache reads |
| Cost | not tracked |

The figures count everything that the session did in this time, with one sub-agent whose task was not a part of the
formalization.
