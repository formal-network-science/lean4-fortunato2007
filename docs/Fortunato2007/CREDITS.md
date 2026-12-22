# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who chose the paper and asked for its formalization.
- Formalization: Claude Code 2.1.354, in the VS Code extension, with the model Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and for every sub-agent, in one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1.
- Review: no person has reviewed the proofs. Sub-agents independent of the writer (Claude Opus 5.6)
  checked the statements against the TeX source and the published text, compared the proofs with the
  paper's derivations and the cited sources, and checked the report's findings and its account of the
  literature.

## First formalization (2026-12-21)

How it was made:

- The main session read the paper's TeX source (arXiv physics/0607100v2) and the published version,
  wrote the inventory of the claims, and wrote the statements, their proofs, the Challenge and the
  Solution. It looked for counterexamples to the claims that failed, and proved them in Lean.
- An independent sub-agent checked every statement and the Challenge against the paper, and another
  compared the proofs and their routes with the paper's derivations and with the sources that the
  results are attributed to. The main session applied their findings: claims without a statement,
  proofs closer to the paper's argument, and a lemma on cliques with weaker hypotheses.
- The main session ran the audit of the axioms, the route check and Comparator, and wrote the report,
  the README, the metadata and the CI.
- Two independent sub-agents checked the report: one recomputed its findings from the TeX source, the
  other compared its account of the literature with the sources. The main session applied their
  corrections.

Figures, from the start, 2026-12-21 22:05 (UTC−08:00), to the commit that completes
[`REPORT.md`](REPORT.md), 2026-12-21 23:32 (UTC−08:00), from the session transcript:

- elapsed time: 1.46 h;
- sub-agents: 5, at most 3 running at once, 0.6 h of work in all;
- sub-agents: 201 tool calls; tokens: 0.22M output, 1.18M input, 10M cache reads;
- main session: 293 tool calls; tokens: 0.55M output, 1.71M input, 45M cache reads;
- model calls: `claude-opus-5-6`, 196 by the main session and 67 by the sub-agents.

The figures leave out the work after that commit: these credits, the last checks and the publication.
