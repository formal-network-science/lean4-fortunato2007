# Fortunato, Barthélemy 2007, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-fortunato2007/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-fortunato2007/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Santo Fortunato and Marc Barthélemy (2007), "Resolution limit in community
detection", Proceedings of the National Academy of Sciences 104(1), 36–41,
<https://doi.org/10.1073/pnas.0605965104> (arXiv:physics/0607100). It belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The modularity of Newman and Girvan scores a partition of a network into modules, and many methods find
communities by maximizing it. The paper shows that this misses small communities: two modules with few
links compared with `√L`, where `L` is the number of links of the whole network, can be merged by a
partition of larger modularity, even when they are complete graphs joined by a single link.

Every mathematical claim of the paper is formalized and proved, in corrected form where it is false:
its equations (1) to (21), its claims in running text, and the optimality of the partitions that it
gives for its examples. The results on real networks are not formalized
([`REPORT.md`](docs/Fortunato2007/REPORT.md), Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Modularity and the notion of community, Eqs. (1) to (5) | proved, with `l_s > 0` in Eqs. (4) and (5) |
| The most modular network, Eqs. (6) to (11) | proved for ring-like configurations; the bound for all connected networks in corrected form (E4) |
| The resolution limit, Eqs. (12) to (17) | proved; the threshold of Eq. (17) in corrected form (E6) |
| Consequences, Eqs. (18) to (21): the ring of cliques, the four cliques, the size of a merged module | proved; the thresholds for two arbitrary modules (E8) and in Eq. (21) (E9) in corrected form |
| Consequences: the analysis of real networks | not formalized (empirical) |
| Conclusions: modularity and its optimization are not consistent | proved |

## Main results

The theorems marked ★ are in the Challenge,
[`palomar/Fortunato2007/Challenge.lean`](palomar/Fortunato2007/Challenge.lean). `Q_A` and `Q_B` are the
modularities of a partition where two modules are separate and of the one where they are merged, `l` is
the number of links inside each of them, and "best" means of maximal modularity.

| Paper | Lean | Statement |
| --- | --- | --- |
| Eq. (4) ★ | [`equation4`](Fortunato2007/Modularity.lean#L101) | a subgraph with `l_s > 0` internal and `a l_s` external links has a positive term in the modularity exactly when `l_s < 4L / (a + 2)²` |
| Eq. (6) ★ | [`equation6_cliques`](Fortunato2007/MostModular/Disconnected.lean#L86) | the partition of `m` disjoint cliques of the same size into the cliques is the best one, with modularity `1 - 1/m` |
| Eq. (9) ★ | [`equation9`](Fortunato2007/MostModular/Ring.lean#L157) | a ring-like configuration of `m` modules has a modularity of at most `1 - m/L - 1/m`, with equality when every module has `L/m - 1` links |
| Eq. (11) ★ | [`maxModularity_le`](Fortunato2007/MostModular/OptimalNumber.lean#L62), [`equation11`](Fortunato2007/MostModular/OptimalNumber.lean#L74) | the maximum of `1 - m/L - 1/m` over `m` is `1 - 2/√L`, at `m = √L` |
| Section 3 ★ | [`modularity_le_sq_of_connected`](Fortunato2007/MostModular/Connected.lean#L47), [`modularity_le_of_bridgeless`](Fortunato2007/MostModular/Bridgeless.lean#L86) | the modularity is at most `(1 - 1/√L)²` for connected networks, and at most `1 - 2/√L` for those without bridges and with `L ≥ 4` |
| Section 2 ★ | [`modularity_lt_one`](Fortunato2007/MostModular/Connected.lean#L124), [`exists_modularity_gt`](Fortunato2007/MostModular/Connected.lean#L166) | the least upper bound of the modularity is `1`, and it is not attained |
| Eqs. (14), (15) ★ | [`equation14`](Fortunato2007/ResolutionLimit/Merge.lean#L176), [`equation15`](Fortunato2007/ResolutionLimit/Merge.lean#L196) | `Q_B - Q_A`, and the condition for `Q_A > Q_B` |
| Eq. (16) ★ | [`equation16`](Fortunato2007/ResolutionLimit/Thresholds.lean#L79), [`equation16_iff`](Fortunato2007/ResolutionLimit/Thresholds.lean#L105) | merging can raise the modularity only if `l < L/4`, and does so exactly then when `a_1 = a_2 = 2` and `b_1 = b_2 = 0` |
| Eq. (17) ★ | [`equation17`](Fortunato2007/ResolutionLimit/Thresholds.lean#L243) | for modules with a single link to each other and to the rest, `Q_B ≥ Q_A` exactly when `l ≤ √(L/2) - 1` |
| Section 5 ★ | [`modularity_le_of_le_sqrt`](Fortunato2007/ResolutionLimit/WeakModules.lean#L61) | for two linked modules with `l_i^out ≤ 2 l_i`, `Q_B ≥ Q_A` when both have at most `√(L/8)` internal links |
| Eq. (21) ★ | [`equation21_iff`](Fortunato2007/ResolutionLimit/Thresholds.lean#L266), [`IsOptimal.exists_superset_of_component`](Fortunato2007/ResolutionLimit/Components.lean#L60) | the merged module of Eq. (17) has `l_S ≤ √(2L) - 1` links; a connected component with `l_S < √(2L)` is inside one module of every best partition |
| Eqs. (18) to (20) ★ | [`IsRingOfCliques.equation18`](Fortunato2007/Consequences/RingOfCliques.lean#L69), [`IsRingOfCliques.equation19`](Fortunato2007/Consequences/RingOfCliques.lean#L79), [`IsRingOfCliques.equation20`](Fortunato2007/Consequences/RingOfCliques.lean#L93) | the ring of `n` cliques with `m` nodes: `Q_single`, `Q_pairs`, and `Q_single > Q_pairs` exactly when `m (m - 1) + 2 > n` |
| Fig. 3A ★ | [`IsRingOfCliques.isOptimal_pairs`](Fortunato2007/Consequences/RingOfCliques.lean#L223), [`IsRingOfCliques.eq_pair_of_isOptimal`](Fortunato2007/Consequences/RingOfCliques.lean#L231) | the partition into pairs of cliques is the best one for `n` even between `m (m - 1) + 2` and three times that, for cliques with `m ≥ 3` nodes, as for `m = 5`, `n = 30` |
| Fig. 3B ★ | [`IsFourCliques.isOptimal_merged`](Fortunato2007/Consequences/FourCliques.lean#L174) | with two large and two small cliques, the partition that merges the small ones is the best one when the large ones are large enough and the small ones have at least three nodes |

The other claims are listed with their labels in [`docs/Fortunato2007/paper_routes.tsv`](docs/Fortunato2007/paper_routes.tsv).

## What the audit found

| | Finding |
| --- | --- |
| E4 | `1 - 2/√L` is the largest modularity of ring-like configurations, not of all connected networks: a path with five nodes has a partition above it. The bound for connected networks is `(1 - 1/√L)²`, larger by `1/L` |
| E6 | The threshold of Eq. (17), `l < √(L/2)`, is too large by one: in a ring of `20` cliques with five nodes, `l = 10 < √110`, and merging two of them lowers the modularity |
| E8 | It is not true that any two linked modules with fewer than `√(L/2)` internal links are merged: other external links work against the merger. The threshold `√(L/8)` is right for all modules of the paper's kind |
| E9 | A module found with `l_S < √(2L)` links can hide smaller modules, but not arbitrary ones. For a connected component, Eq. (21) is exact as printed |
| E7 | Eq. (20) is `n < √(2L)`, where the published version has `n < √L` |

The resolution limit stands, with its scale `√L`: the corrections change constants. The full list is in
[`REPORT.md`](docs/Fortunato2007/REPORT.md), Section 3. The proofs follow the paper's derivations; the
few departures, which these errors force for the most part, are listed with their reasons in
[`REPORT.md`](docs/Fortunato2007/REPORT.md), Section 7.

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's derivation
  cites; the differences, with their reasons, are in [`route_differences.tsv`](docs/Fortunato2007/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- The statements, the proofs and the report were checked against the paper by AI agents independent of
  their writer. No person has reviewed the proofs.

## Palomar

The submission is in [`palomar/Fortunato2007/`](palomar/Fortunato2007): [`Challenge.lean`](palomar/Fortunato2007/Challenge.lean),
[`Solution.lean`](palomar/Fortunato2007/Solution.lean), [`comparator.json`](palomar/Fortunato2007/comparator.json) and
[`formalization.yaml`](palomar/Fortunato2007/formalization.yaml). To run Comparator:

```sh
lake env lake comparator --config=palomar/Fortunato2007/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).
Beyond Mathlib, the project requires [lean4-netsci](https://github.com/formal-network-science/lean4-netsci),
whose multigraphs [`Fortunato2007/Bridge.lean`](Fortunato2007/Bridge.lean) ties to the paper's networks, and its hub.

## Layout

| Path | Contents |
| --- | --- |
| [`Fortunato2007/`](Fortunato2007) | the paper's library: `Defs` (the definitions of the Challenge), `Modularity` and `NullModel` (Section 2), `MostModular/` (Section 3), `ResolutionLimit/` (Sections 4 and 5), `Consequences/` (the networks of Fig. 3), `Conclusions`, and the tools that they share, `Counts`, `Partitions`, `Labellings`, `Cliques` |
| [`Fortunato2007/Basic/`](Fortunato2007/Basic) | general mathematics: the quotient of a graph by a map |
| [`Fortunato2007/External/`](Fortunato2007/External) | the definitions and results that the paper cites, one directory per source |
| [`palomar/Fortunato2007/`](palomar/Fortunato2007) | the Palomar submission |
| [`docs/Fortunato2007/`](docs/Fortunato2007) | the report, the credits, the routes of the proofs |
| [`scripts/`](scripts) | the audit of the axioms, the route check, the checks of the documents |

## Related work and credits

- The paper in the literature, and what could come next: [`REPORT.md`](docs/Fortunato2007/REPORT.md),
  Sections 10 and 11. The closest works are those of Brandes et al. (2008), on best partitions of cliques
  and cycles, and of McDiarmid and Skerman (2018, 2020), who prove the bound of E4 and the form of
  Eq. (21) for connected components.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Fortunato2007/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
