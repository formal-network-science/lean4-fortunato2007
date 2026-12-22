# Audit of the paper and the formalization

Paper: S. Fortunato, M. Barthélemy, *Resolution limit in community detection*, Proceedings of the
National Academy of Sciences 104 (2007), 36–41, <https://doi.org/10.1073/pnas.0605965104>,
arXiv:physics/0607100v2 (14 July 2006, the latest arXiv version). The audit was made against the
arXiv LaTeX source of that version, whose lines it cites, and against the published text, which was
revised after it. Where the two differ, the report says which one it quotes. The equations have the
same numbers in both. The paper has no numbered theorems: its claims in running text are named by the
labels of [`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every mathematical claim of the paper is stated and proved, in corrected form where it is false:
  its equations (1) to (21), the claims of its running text, its two examples with cliques and the
  optimality of the partitions that it gives for them. Section 9 lists what is not formalized: the
  results on real networks, estimates and beliefs without a precise statement.
- The paper takes from other works the definition of the modularity, a definition of community, and
  two values that its own computation reproduces. They are stated and proved in
  [`Fortunato2007/External/`](../../Fortunato2007/External) (Section 2).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean)
  checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Fortunato2007/Challenge.lean`](../../palomar/Fortunato2007/Challenge.lean),
  restates the main results in Mathlib's vocabulary; Comparator accepts the Solution.
- Corrected statements: the bound for the modularity of connected networks (E4), the thresholds
  of Eqs. (17) and (21) (E6, E9), the second form of Eq. (20) (E7), and the claim that any two
  interconnected modules below the threshold are merged (E8). The resolution limit itself stands: small
  modules are merged in the partitions of maximal modularity, at a scale of order `√L`.
- The proofs follow the paper's derivations, with the departures of Section 7, which its errors force for
  the most part.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E4: `1 - 2/√L` is the maximum for ring-like configurations, not for connected networks, whose bound is `(1 - 1/√L)²` |
| | E6: Eq. (17), `l < √(L/2)`, should be `l ≤ √(L/2) - 1` |
| | E7: Eq. (20) is equivalent to `n < √(2L)`, not to `n < √L` |
| | E8: two interconnected modules below `l_R^min` need not be merged; `√(L/8)` in place of `√(L/2)` is right for all modules of Eq. (5) |
| | E9: under Eq. (21), the pieces of `S` cannot be arbitrary modules |
| | E3: with components other than cliques, `1 - 1/m` need not be the maximal modularity |
| Slips at the boundary | E1: `l_s < L` "is always true". E5: `ΔQ > 0` when Eq. (15) is not satisfied. E10: `l_S < L` "is always satisfied" |
| Imprecise claims | E2: the expected fraction of links in the null model |
| Typo | E11 |
| Gaps | the optimality of the partitions of Eq. (6) and of Fig. 3 is asserted without an argument (Section 7) |
| Missing hypotheses | `l_s > 0` in Eqs. (4) and (5); cliques with at least three nodes and an even number of them in the claims on Fig. 3A; small cliques with more than one node in Fig. 3B (Section 4) |
| Redundant hypotheses | Section 5 |
| Use of cited results | correct |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The modularity `∑_i (e_ii - a_i²)` | Eq. (1) | Newman and Girvan 2004, Eq. (5) | [`External.NewmanGirvan2004.modularity`](../../Fortunato2007/External/NewmanGirvan2004/Modularity.lean#L39) | a definition; [`equation1`](../../Fortunato2007/Modularity.lean#L50) proves that Eq. (1) is this quantity |
| A community in the weak sense | Section 2, `a < 2`; Section 4 | Radicchi et al. 2004, Eq. (2) | [`External.RadicchiEtAl2004.IsWeakCommunity`](../../Fortunato2007/External/RadicchiEtAl2004/WeakCommunity.lean#L34) | a definition; [`isWeakCommunity_iff_lt_two`](../../Fortunato2007/Modularity.lean#L198) proves the paper's form of it |
| `m` disjoint fully connected components have the modularity `1 - 1/m`, which tends to `1` | Eq. (6) | Danon et al. 2005, Section 2 | [`External.DanonEtAl2005.modularity_disjointComponents`](../../Fortunato2007/External/DanonEtAl2005/DisjointComponents.lean#L32), [`External.DanonEtAl2005.tendsto_modularity`](../../Fortunato2007/External/DanonEtAl2005/DisjointComponents.lean#L42) | the source's computation. The paper computes the value again, with numbers of links, and so does [`equation6`](../../Fortunato2007/MostModular/Disconnected.lean#L52) |
| The modularity `(S - r)/S - 1/r` of a one-dimensional lattice divided into `r` modules, and its maximum `1 - 2/√S` | after Eq. (10), as a result that Eq. (11) coincides with | Guimerà, Sales-Pardo and Amaral 2004, Eqs. (3) and (4) | [`External.GuimeraEtAl2004.equation4`](../../Fortunato2007/External/GuimeraEtAl2004/OneDimensionalLattice.lean#L39) | the source states the maximum without a derivation; the proof completes a square |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The degrees sum to twice the number of links | Eq. (1), Section 2 | [`sum_totalDegree`](../../Fortunato2007/Counts.lean#L171), by counting the pairs of linked nodes; for the null model, Mathlib's `SimpleGraph.dart_card_eq_twice_card_edges` |
| A sum of squares with a given sum is smallest when the terms are equal | Eq. (9), "easy to see" | the sum of squares of the differences, in [`ringExpression_eq`](../../Fortunato2007/MostModular/Ring.lean#L107) |
| A connected network with `n` nodes has at least `n - 1` links | the nodes of a module, Section 3; the `m - 1` links between `m` modules | Mathlib's `SimpleGraph.Connected.card_vert_le_card_edgeSet_add_one`; for the modules, [`SimpleGraph.Connected.card_le_card_filter_edgeFinset_add_one`](../../Fortunato2007/Basic/Combinatorics/SimpleGraph/Quotient.lean#L46) |
| A function whose derivative is positive before a point and negative after it has its maximum there | after Eq. (10) | Mathlib's `strictMonoOn_of_deriv_pos`, `strictAntiOn_of_deriv_neg` |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Newman and Girvan 2004 | Eq. (1) | correct: the same quantity, written with `l_s`, `d_s` and `L` |
| Radicchi et al. 2004 | `a < 2` | correct: the sum of the internal degrees exceeds that of the external ones exactly when `2 l_s > l_s^out` |
| Danon et al. 2005 | Eq. (6) | correct |
| Guimerà et al. 2004 | after Eq. (10) | correct: the two maxima are the same function of the number of links |

The other citations give context and enter no derivation: reviews and applications of community
detection, algorithms, the modularity of random graphs, the earlier observation of merged modules by
Muff, Rao and Caflisch, and the sources of the data.

## 3. Errors and gaps in the paper

### E1. Section 2: `l_s < L` "is always true"

TeX lines 183–184, for a subgraph without external links: it "is a module if `l_s < L` which is always
true". It fails when the subgraph holds every link, as the network itself does, whose term in the
modularity is `0` (TeX lines 219–221). [`isModule_iff_of_externalLinks_eq_zero`](../../Fortunato2007/Modularity.lean#L148) proves that a
disconnected part with at least one link is a module exactly when `l_s < L`, and
[`internalLinks_lt_linkCount_iff`](../../Fortunato2007/Modularity.lean#L127) that this means that some link lies outside it. Nothing depends on
the exception.

### E2. Section 2: the expected fraction of links

TeX lines 147–151: `(d_s / 2L)²` "represents the expected fraction of links in that module if links
were located at random in the network (under the only constraint that the degree sequence coincides
with that in the original graph)". With a fixed degree sequence, when the `2L` ends of the links are
paired at random, the expected fraction is `d_s (d_s - 1) / (2L (2L - 1))`
([`expectedFraction_pairing`](../../Fortunato2007/NullModel.lean#L263)), which is smaller by at most `1 / (4 (2L - 1))` ([`expectedFraction_sub`](../../Fortunato2007/NullModel.lean#L275)).
The value `(d_s / 2L)²` is exact when the two ends of every link are drawn independently, each node
with a probability proportional to its degree, which fixes the degrees on average only
([`expectedFraction_independent`](../../Fortunato2007/NullModel.lean#L251)). The published Conclusions describe the null model in this way, "a
random graph with the same expected degree sequence". Nothing depends on it, since Eq. (1) is a
definition.

### E3. Section 3: Eq. (6) for components other than cliques

TeX lines 252–261: "for this result to hold it is not necessary that the `m` connected components be
cliques", and a network of `m` identical trees "has the same maximal modularity reported in Eq. (6)".
The published version keeps the first sentence ("this result is still valid even if the `m` connected
components are not cliques") and leaves out the trees.

The value holds: the partition into `m` components with `L/m` links each has the modularity `1 - 1/m`
([`equation6`](../../Fortunato2007/MostModular/Disconnected.lean#L52)), the largest one for partitions into at most `m` modules ([`modularity_forest`](../../Fortunato2007/MostModular/Nodes.lean#L84)). But
another partition can have a larger one. Two copies of the tree made of two linked nodes, each linked
to two leaves, have `1 - 1/m = 1/2`, and the partition into the four stars has the modularity `11/20`
([`doubleStars_modularity`](../../Fortunato2007/MostModular/Disconnected.lean#L156)). For cliques, the partition into the components is the best one
([`equation6_cliques`](../../Fortunato2007/MostModular/Disconnected.lean#L86)). The published sentence is right if "this result" is the value of Eq. (6), and
wrong if it includes that the modularity "is maximal for the partition of the network in the cliques".

### E4. Section 3: `Q_M(L)` is not the maximum over connected networks

TeX lines 272–278: the smallest number of links between `m` modules is `m - 1`, and "for the sake of
clarity, and to simplify the mathematical expressions (without affecting the final result), we assume
instead that there are `m` links between the modules". The final result `Q_M(L) = 1 - 2/√L` is said to
be "the maximal possible value" for "a network with `L` links" (TeX lines 225–227), by a proof that is
"completely general and does not require preliminary assumptions on the type of network and modules"
(TeX lines 320–323).

The assumption changes the value, although not the scale:

- with `m - 1` links between modules, the bound for a connected network is `1 - (m - 1)/L - 1/m`
  ([`modularity_le_of_connected`](../../Fortunato2007/MostModular/Connected.lean#L34)), whose maximum over `m` is still at `m = √L`, and equals
  `(1 - 1/√L)² = 1 - 2/√L + 1/L` ([`modularity_le_sq_of_connected`](../../Fortunato2007/MostModular/Connected.lean#L47)). This bound is not attained for
  `L > 1`: equality needs `√L` modules of total degree `2√L` joined by `√L - 1` links, and a module with a
  single link to the others has an odd total degree;
- a path with five nodes has `L = 4`, so that `Q_M(L) = 0`, and a partition with the modularity `7/32`
  ([`path_modularity`](../../Fortunato2007/MostModular/Connected.lean#L187)). For larger networks, a path with `26` nodes has `L = 25`, `Q_M(L) = 0.6`, and a
  partition into five modules with the modularity `0.6392`;
- for a network that is not connected, the bound is `1 - 1/L` ([`modularity_le_one_sub_inv`](../../Fortunato2007/MostModular/Connected.lean#L85)), the value
  of `L` disjoint links.

The value `1 - 2/√L` is the maximum for the ring-like configurations of Fig. 1 ([`equation9`](../../Fortunato2007/MostModular/Ring.lean#L157),
[`equation11`](../../Fortunato2007/MostModular/OptimalNumber.lean#L74)), and more generally an upper bound for connected networks without bridges with `L ≥ 4`
([`modularity_le_of_bridgeless`](../../Fortunato2007/MostModular/Bridgeless.lean#L86)), which the one-dimensional lattice attains for square `L`
([`isOptimal_lattice`](../../Fortunato2007/MostModular/Lattice.lean#L111)). The conclusions that the paper draws hold: the best number of modules is of
order `√L`, and the largest modularity tends to `1`.

TeX lines 346–349 need the same care: a network with "many more than `√L` modules" has a modularity
"lower than the maximum of Eq. (11)". This is right for ring-like configurations with more than `√L`
modules ([`maxModularity_lt_max`](../../Fortunato2007/MostModular/OptimalNumber.lean#L80)), and for any connected network when the number `m` of modules
satisfies `(m - √L)² > m` ([`modularity_lt_of_many`](../../Fortunato2007/MostModular/Connected.lean#L66)).

### E5. Section 4: when Eq. (15) is not satisfied

It is possible to choose `l_1` and `l_2` "so that the inequality of Eq. 15 is not satisfied. In such a
situation, we have `ΔQ > 0`" (published version; TeX lines 427–431 have "we can have"). The negation of
the strict inequality (15) is `ΔQ ≥ 0` ([`modularity_le_iff`](../../Fortunato2007/ResolutionLimit/Merge.lean#L212)), and `ΔQ = 0` occurs, for example in the
extreme case that the paper describes later, a network split in two halves
([`modularity_eq_of_halves`](../../Fortunato2007/ResolutionLimit/WholeNetwork.lean#L26)). [`modularity_lt_iff`](../../Fortunato2007/ResolutionLimit/Merge.lean#L218) gives
the condition for `ΔQ > 0`. Eqs. (16) and (17) inherit the ambiguity, and the formal statements say
which of the two they mean.

The value `L/4` of Eq. (16) comes from `a_1 = a_2 = 2`, `b_1, b_2 ≈ 0`, at the boundary of Eq. (5),
where `a_i + b_i < 2`. It is therefore a bound that modules of this kind approach and do not reach:
[`equation16`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L79) proves `l < L/4` for every pair whose merger raises the modularity, and [`equation16_iff`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L105)
that `L/4` cannot be lowered.

### E6. Eq. (17): the threshold for modules with single links

TeX lines 463–471: for `a_1 = a_2 = b_1 = b_2 = 1/l`, "it is easy to check that Eq. (15) is not
satisfied for values of the number of links inside the modules satisfying `l < l_R^min = √(L/2)`".
With these values Eq. (15) reads `l > 2 L (1/l) / (2/l + 2)² = L l / (2 (l + 1)²)`, that is
`(l + 1)² > L/2`. It is not satisfied exactly when `l ≤ √(L/2) - 1` ([`equation17`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L243)), and
`l < √(L/2)` is necessary but not sufficient ([`lt_sqrt_of_equation17`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L257)).

Counterexample to the printed form ([`IsRingOfCliques.equation17_counterexample`](../../Fortunato2007/Consequences/Merging.lean#L55)): in a ring of `20`
cliques with five nodes, `l = 10 < √(L/2) = √110`, and merging two consecutive cliques lowers the
modularity, by `1/2200`. The two forms differ by `1`, which the paper's order of magnitude `√L` does not
see. Berry et al. have the exact threshold, for weighted networks (Section 10).

### E7. Eq. (20) and Fig. 3A: `n` compared with `√(2L)`

The published version says after Eq. (20), `m (m - 1) + 2 > n`, that it "can also be rewritten as
`n < √L`". Since `L = n (m (m - 1) + 2) / 2`, Eq. (20) is equivalent to
`n < √(2L)`, and the opposite inequality, `Q_pairs > Q_single`, to `n > √(2L)`
([`IsRingOfCliques.equation20_sqrt`](../../Fortunato2007/Consequences/RingOfCliques.lean#L141)). The ring of `20` cliques with five nodes satisfies Eq. (20),
`22 > 20`, and has `L = 220`, `√L ≈ 14.8`. The arXiv version has no such sentence. In both versions the
caption of Fig. 3A says that cliques are combined "if the number of cliques is larger than about `√L`",
which is right up to the factor `√2`.

The caption adds that the cliques "are combined into groups of two or more". For an even number `n` of
cliques this holds as soon as `n > m (m - 1) + 2` ([`IsRingOfCliques.two_le_card_labelsIn`](../../Fortunato2007/Consequences/Merging.lean#L102)). For an odd
number between `m (m - 1) + 2` and twice that, the best partition into groups of consecutive cliques
has one clique left alone: with `n = 2 k + 1`, `k` pairs and one clique are better than `k - 1` pairs
and one triple exactly when `n < 2 (m (m - 1) + 2)`. Above that number the claim holds for every `n`
(the same theorem).

### E8. Section 5: "any two interconnected modules, fuzzy or not"

TeX lines 583–585: "We have seen in the previous Section that any two interconnected modules, fuzzy or
not, are merged if the number of links inside each of them does not exceed `l_R^min`." Section 4 shows
it for modules with single links (up to E6). It does not extend: more external links raise the total
degrees of the modules, and lower the threshold unless they join the two modules to each other.

Counterexample ([`twoTriangles_modularity`](../../Fortunato2007/ResolutionLimit/WeakModules.lean#L141)): two triangles joined by one link, each also joined by one
link to each of four complete graphs with four nodes. Then `L = 39`, `l = 3 < √(L/2) - 1`, and each
triangle has five external links, `a + b = 5/3 < 2`, so that both are modules in the sense of Eq. (5).
Merging them changes the modularity by `-43/3042`.

What holds for all pairs of modules with `l_i^out ≤ 2 l_i`: if they are joined by at least one link and
`l_1 l_2 ≤ L/8`, merging them does not lower the modularity ([`modularity_le_of_weak`](../../Fortunato2007/ResolutionLimit/WeakModules.lean#L35)); in particular if
both have at most `√(L/8)` internal links ([`modularity_le_of_le_sqrt`](../../Fortunato2007/ResolutionLimit/WeakModules.lean#L61)). The constant `1/8` is exact for
modules joined by one link with `l_i^out = 2 l_i` ([`modularity_le_iff_of_weak`](../../Fortunato2007/ResolutionLimit/WeakModules.lean#L73)). The scale is again of
order `√L`.

The published Conclusions say that the resolution limit "does not depend on particular network
structures, but results only from the comparison between the number of links of the interconnected
communities and the total number of links of the network" (TeX lines 770–774 are similar). As the
abstract says, it also depends on "the degree of interconnectedness of the modules": with `l = 3` and
`L = 39`, two modules with single links are better merged ([`equation17`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L243)), and the two triangles are not.

### E9. Eq. (21): what `l_S < √(2L)` says

TeX lines 588–601: "if modularity optimization finds a module `S` with `l_S` internal links, it may be
that the latter is a combination of two or more smaller communities if `l_S < 2 l_R^min = √(2L)`", and
"the internal partition of `S` can be arbitrary, as long as the pieces are modules", which the published
version specifies as "modules in the weak sense" of Radicchi et al. The first sentence
says "it may be", and is not a claim that can fail. The precise statements behind it are:

- for a connected component `S`, Eq. (21) holds as printed, whatever the structure of `S`: if
  `l_S < √(2L)`, every partition of maximal modularity has `S` inside one module
  ([`IsOptimal.exists_superset_of_component`](../../Fortunato2007/ResolutionLimit/Components.lean#L60)), and the bound is exact
  ([`modularity_le_iff_of_component`](../../Fortunato2007/ResolutionLimit/Components.lean#L132));
- for a module `S` made of two modules with single links, the case from which the paper derives it,
  `l_S = 2 l + 1`, and the condition is `l_S ≤ √(2L) - 1` ([`equation21_iff`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L266));
- two modules with more links between them can be merged above `√(2L)`, as the paper says next. For
  example, two cliques with five nodes, joined by two links and with one more external link each, have
  `l_S = 22`, and merging them does not lower the modularity as soon as `L ≥ 133`, where
  `√(2L) ≈ 16.3`.

The second sentence is false: the two triangles of E8 form a set with `l_S = 7 < √(2L) = √78`, and the
modularity is larger when they are separate. For pieces that are arbitrary modules with
`l^out ≤ 2 l`, and `S` connected, the condition `l_S ≤ √(L/2)` is sufficient, for any number of pieces
([`modularity_le_of_split`](../../Fortunato2007/ResolutionLimit/WeakModules.lean#L215)). It cannot be raised by more than `1`: two pieces with `l = √(L/8)`, joined
by one link, with `l^out = 2 l`, are at the exact threshold of [`modularity_le_iff_of_weak`](../../Fortunato2007/ResolutionLimit/WeakModules.lean#L73), and have
`l_S = √(L/2) + 1`.

### E10. Section 5: `l_S < L` "is of course always satisfied"

TeX lines 609–617: the size of the merged module "could be in principle as large as that of the whole
network, i.e. `l_S < L`", from "the extreme case where the network is split in two very fuzzy
communities, with `L/4` internal links each and `L/2` between them", and "this limit `l_S < L` is of
course always satisfied". In that example the merged module is the whole network, with `l_S = L`
([`modularity_eq_of_halves`](../../Fortunato2007/ResolutionLimit/WholeNetwork.lean#L26); [`twoFuzzy_counts`](../../Fortunato2007/ResolutionLimit/WholeNetwork.lean#L70) gives such networks). The bound is `l_S ≤ L`.

### E11. Typo

TeX line 325: "Since `m` is not a real number" should be "Since `m` is an integer". The published version
has "Because `m` is actually integer".

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Eqs. (4), (5) | `l_s > 0` | a set of isolated nodes: `l_s = 0 < 4L/(a + 2)²`, and its term in the modularity is `0` | a hypothesis of [`equation4`](../../Fortunato2007/Modularity.lean#L101) and [`equation5`](../../Fortunato2007/Modularity.lean#L208) |
| Section 5, the best partitions of the ring of cliques | `m ≥ 3` nodes in each clique | `m = 2`, `n = 4`: the ring is a cycle with eight nodes. The partition into the cliques has the modularity `1/4`, and three modules of 3, 3 and 2 consecutive nodes have `9/32`. A clique with two nodes has one internal and two external links, and is not a module in the sense of Eq. (5) | a hypothesis of [`IsRingOfCliques.isOptimal_single`](../../Fortunato2007/Consequences/RingOfCliques.lean#L212), [`IsRingOfCliques.isOptimal_pairs`](../../Fortunato2007/Consequences/RingOfCliques.lean#L223) and the statements that use them |
| Section 5, the four cliques of Fig. 3B | small cliques with more than one node | `p = 1`: merging the two small cliques also with the large one next to them gives a modularity larger by `2/L²` | `p ≥ 3`, a hypothesis of [`IsFourCliques.isOptimal_merged`](../../Fortunato2007/Consequences/FourCliques.lean#L174) |
| Section 5, the groups of Fig. 3A | `n` even, or `n > 2 (m (m - 1) + 2)` | E7: an odd number of cliques, for example `n = 23`, `m = 5` | a hypothesis of [`IsRingOfCliques.two_le_card_labelsIn`](../../Fortunato2007/Consequences/Merging.lean#L102) |

Two conditions that the paper leaves implicit follow from its setting, and are not missing:

- `l_R^min < l_R^max`, that is `√(L/2) < L/4`, holds exactly when `L > 8` ([`sqrt_lt_iff`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L279)). Two modules of
  the kind of Eq. (5) with two external links each have `l ≥ 2`, and `l < L/4` gives `L > 8`.
- The number `n` of cliques in Eq. (19) is even, as the paper says when it introduces the ring.

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Eqs. (12) to (14) | `M_1` and `M_2` are modules; `a_i, b_i ≥ 0`; at least one more module | dropped in [`equation12`](../../Fortunato2007/ResolutionLimit/Merge.lean#L147), [`equation13`](../../Fortunato2007/ResolutionLimit/Merge.lean#L159), [`equation14`](../../Fortunato2007/ResolutionLimit/Merge.lean#L176) |
| Eq. (16) | `M_1` and `M_2` are modules | dropped in [`equation16`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L79) |
| Eq. (17) | the two modules satisfy Eq. (5) | dropped in [`equation17`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L243) |
| Eq. (18) | the number `n` of cliques is even | dropped in [`IsRingOfCliques.equation18`](../../Fortunato2007/Consequences/RingOfCliques.lean#L69) |
| Eqs. (7) to (9) | the network is connected | dropped in [`equation7`](../../Fortunato2007/MostModular/Ring.lean#L136), [`equation8`](../../Fortunato2007/MostModular/Ring.lean#L146), [`equation9`](../../Fortunato2007/MostModular/Ring.lean#L157) |
| Section 5, the four cliques of Fig. 3B | `p < m` | follows, for `p ≥ 3`, from the condition `(p (p - 1) + 2)² ≤ 2L` of [`IsFourCliques.isOptimal_merged`](../../Fortunato2007/Consequences/FourCliques.lean#L174) |

## 6. How the formalization reads the paper

- **Networks.** A network is a finite simple graph (Mathlib's `SimpleGraph` on a finite type), without
  self-links or multiple links. `L` is its number of links ([`linkCount`](../../palomar/Fortunato2007/Challenge.lean#L55)), `l_s` the number of links with
  both ends in `s` ([`internalLinks`](../../palomar/Fortunato2007/Challenge.lean#L59)), `d_s` the total degree ([`totalDegree`](../../palomar/Fortunato2007/Challenge.lean#L64)) and `l_s^out` the number of
  links from `s` to its complement ([`externalLinks`](../../palomar/Fortunato2007/Challenge.lean#L72)). [`Fortunato2007/Bridge.lean`](../../Fortunato2007/Bridge.lean) proves that these are
  the counts of the collection's root library, `NetworkScience`.
- **Partitions.** A partition of the nodes is Mathlib's `Finpartition` of the set of all nodes, whose
  modules are not empty, or the partition `labelPartition c` of a labelling `c`, whose modules are the
  sets `block c i`.
- **The modularity.** `modularity G P` is the real number of Eq. (1). Division by zero is zero, so that
  it is `0` for a network without links.
- **Modules.** [`IsModule`](../../Fortunato2007/Modularity.lean#L59) is Eq. (2). The statements about the "modules" of Sections 4 and 5 have as
  hypotheses the inequalities of Eq. (5) that their proofs need, most often in the weak form `l^out ≤ 2 l`.
- **Mergers.** `IsMerge A B M₁ M₂` says that `B` has the modules of `A`, with `M₁` and `M₂` replaced by
  their union: the "split of the rest of the network is arbitrary but identical in both partitions".
  The ratios `a_1, a_2, b_1, b_2` are real numbers with `l_int = a_1 l_1 = a_2 l_2`, `l_1^out = b_1 l_1`,
  `l_2^out = b_2 l_2` ([`LinkRatios`](../../palomar/Fortunato2007/Challenge.lean#L107)). They exist when `l_1, l_2 > 0` ([`LinkRatios.exists_of_pos`](../../Fortunato2007/ResolutionLimit/Merge.lean#L128)).
- **Modularity optimization.** What it "finds" is read as a statement about the partitions of maximal
  modularity ([`IsOptimal`](../../palomar/Fortunato2007/Challenge.lean#L84)), and what it does to two modules as the comparison of `Q_A` and `Q_B`.
  Heuristic algorithms are not modelled.
- **The ring-like configuration.** The modules are numbered by `ZMod n`, with `n ≥ 3`, one link between
  `i` and `i + 1`, and no other link between modules ([`IsRing`](../../palomar/Fortunato2007/Challenge.lean#L115)). For `n = 2` the two links would join
  the same two modules.
- **The number of modules as a real variable.** `Q_M(m, L) = 1 - m/L - 1/m` is a function of real numbers
  ([`maxModularity`](../../Fortunato2007/MostModular/Ring.lean#L21)). "One of the two integers closest to `m*`" is `⌊√L⌋` or `⌊√L⌋ + 1`
  ([`maxModularity_natCast_le`](../../Fortunato2007/MostModular/OptimalNumber.lean#L87)).
- **The upper limit `1`.** It is a least upper bound that is not attained ([`modularity_lt_one`](../../Fortunato2007/MostModular/Connected.lean#L124),
  [`exists_modularity_gt`](../../Fortunato2007/MostModular/Connected.lean#L166)), already for connected networks.
- **The null model.** The `2L` ends of the links are paired by an involution without fixed points
  chosen uniformly, or the ends of each link are drawn independently and uniformly from the `2L` ends;
  expectations are averages over finite sets ([`Fortunato2007/NullModel.lean`](../../Fortunato2007/NullModel.lean)).
- **Fig. 3A.** "Pairs of consecutive cliques" are the cliques `0` and `1`, `2` and `3`, and so on. The
  values `0.876` and `0.888` are read up to rounding, `|Q - 0.876| < 0.0005`. "Modularity optimization
  would find" the pairs is the statement that the partition into pairs has maximal modularity, and that
  the modules of every such partition are pairs of consecutive cliques, for
  `m (m - 1) + 2 < n < 3 (m (m - 1) + 2)` and `n` even, which includes `m = 5`, `n = 30`
  ([`IsRingOfCliques.isOptimal_pairs`](../../Fortunato2007/Consequences/RingOfCliques.lean#L223), [`IsRingOfCliques.eq_pair_of_isOptimal`](../../Fortunato2007/Consequences/RingOfCliques.lean#L231)).
- **Fig. 3B.** "If `m` is large enough with respect to `p`" is `(p (p - 1) + 2)² ≤ 2L`, the exact
  condition for the merger of the two small cliques not to lower the modularity
  ([`IsFourCliques.merge_iff`](../../Fortunato2007/Consequences/FourCliques.lean#L76)), with `p ≥ 3`. The links between the cliques are read from the figure: one
  between the two large cliques, one from the second large clique to each small one, and one between the
  small ones ([`IsFourCliques`](../../palomar/Fortunato2007/Challenge.lean#L127)).
- **"For `l_1 ≠ l_2` the conclusion is similar"** (Section 4). In place of Eq. (16), `l_1 + l_2 < L/2` for
  modules with `a_i + b_i ≤ 2` ([`equation16_unequal`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L132)); in place of Eq. (17), `(l_1 + 1)(l_2 + 1) ≤ L/2`
  ([`equation17_unequal`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L207)).
- **"The more interconnected the modules, the larger will be the resulting supermodule"** (Section 5). The
  coefficient of `L` in Eq. (15) increases with `a_1 = a_2 ≤ 2` ([`coefficient_lt`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L55)).
- **"The largest structure one can form by merging a pair of modules"** (Section 5). That it "has at least
  `2 l_R^min` internal links" is read as: mergers that do not lower the modularity can give structures of
  this size ([`sqrt_le_of_halves`](../../Fortunato2007/ResolutionLimit/WholeNetwork.lean#L50)).
- **The number of partitions** (Section 1). That it grows exponentially with the number of nodes is the
  bound `k^(N - k)`, for `N` nodes and every `k ≤ N` ([`pow_le_card_finpartition`](../../Fortunato2007/Introduction.lean#L24)).
- **"First generation".** The optimization inside a module found by optimization is that of the
  subnetwork that it induces: for a pair of cliques, the only partition of maximal modularity is the
  one into the two cliques ([`IsRingOfCliques.eq_labelPartition_of_pair`](../../Fortunato2007/Consequences/TwoCliques.lean#L121)).
- **The Conclusions.** "The definition of community implied by modularity is actually not consistent
  with its optimization" is the ring of cliques, whose cliques satisfy Eqs. (2) and (5) and are not the
  best partition ([`IsRingOfCliques.isModule_block`](../../Fortunato2007/Consequences/Merging.lean#L74), [`IsRingOfCliques.not_isOptimal`](../../Fortunato2007/Conclusions.lean#L42)). "The modules would be smaller and so would be each
  term of the sum" is the term of a module of the ring as a function of the number of modules
  ([`term_lt`](../../Fortunato2007/Conclusions.lean#L71)).

Corrected statements:

- Eq. (17): `l ≤ √(L/2) - 1` (E6).
- Eq. (21): `l_S ≤ √(2L) - 1` in the case of Eq. (17), and as printed for a connected component (E9).
- The claim on any two interconnected modules: with `√(L/8)` (E8).
- The second form of Eq. (20): `n < √(2L)` (E7).
- The upper bound for the modularity of connected networks: `(1 - 1/√L)²` in place of `1 - 2/√L` (E4).
- The maximal modularity of a forest: among the partitions into at most `m` modules (E3).

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| The upper limit of the modularity is `1` | the limit of Eq. (11) | `1 - 1/L` bounds the modularity of every network ([`modularity_le_one_sub_inv`](../../Fortunato2007/MostModular/Connected.lean#L85)); Eq. (11) gives networks that come as close to `1` as one likes ([`exists_modularity_eq`](../../Fortunato2007/MostModular/Connected.lean#L137)) | Eq. (11) does not bound the modularity of every network | E4 |
| Any two interconnected modules below a threshold are merged | Eq. (17) | `ΔQ` from the total degrees, with `d_i ≤ 4 l_i` from Eq. (5) ([`modularity_le_of_weak`](../../Fortunato2007/ResolutionLimit/WeakModules.lean#L35)) | Eq. (17) is about single links, and the claim is false with its threshold | E8 |
| Eq. (17) for a module without internal links | Eq. (15) with `a = b = 1/l` | the formula for `ΔQ` itself ([`equation17_unequal`](../../Fortunato2007/ResolutionLimit/Thresholds.lean#L207)) | the ratios `1/l` have no meaning for `l = 0`; for `l > 0` the proof is Eq. (15) | |

Every other derivation follows the paper's. The paper asserts some claims without an argument, and the
formal proofs supply one:

- the partition into cliques is the best one for disjoint cliques, Eq. (6): the bound `1 - 1/m` for
  partitions into `m` modules, and a clique without external links is not split by a best partition;
- the partitions given for the ring of cliques and for the four cliques of Fig. 3 are the best ones:
  a clique with few external links is not split ([`exists_superset_of_isOptimal`](../../Fortunato2007/Cliques.lean#L66)), so that the best
  partitions are groups of cliques, which are then compared ([`IsRing.modularity_le_groups`](../../Fortunato2007/MostModular/RingGroups.lean#L395));
- Eq. (9) is attained, by a ring of copies of any network with the right number of links
  ([`modularity_ringOf`](../../Fortunato2007/MostModular/RingNetwork.lean#L102));
- a network with at least one link has a partition of negative modularity ([`modularity_bot_neg`](../../Fortunato2007/Modularity.lean#L232)).

## 8. What each result depends on

[`scripts/Audit.lean`](../../scripts/Audit.lean) prints, for every labelled result, the results of
[`External/`](../../Fortunato2007/External) that its proof uses. They are the following; the other
results use none.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| The limit of Eq. (6) (`sec3:cliquesLimit`) | [`tendsto_equation6`](../../Fortunato2007/MostModular/Disconnected.lean#L77) | [`External.DanonEtAl2005.tendsto_modularity`](../../Fortunato2007/External/DanonEtAl2005/DisjointComponents.lean#L42) |
| The best partition of the lattice (`sec3:lattice`) | [`isOptimal_lattice`](../../Fortunato2007/MostModular/Lattice.lean#L111) | [`External.GuimeraEtAl2004.equation4`](../../Fortunato2007/External/GuimeraEtAl2004/OneDimensionalLattice.lean#L39) |
| The maximal modularity depends on the network (`sec2:differs`) | [`modularity_lattice_lt`](../../Fortunato2007/Conclusions.lean#L20) | [`External.GuimeraEtAl2004.equation4`](../../Fortunato2007/External/GuimeraEtAl2004/OneDimensionalLattice.lean#L39) |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) compares the results that each
proof uses with those that the paper's derivation cites. The differences are in
[`route_differences.tsv`](route_differences.tsv), each with its reason: the departures of Section 7,
claims that the paper asserts, steps where the paper refers to an equation whose content is, in the
formalization, a definition, and the maximum of `Q_M(m, L)` over `m`, which is proved from the sign of the
derivative and implies that `√L` is its zero.

## 9. Not formalized

- The analysis of real networks: Table 1, the simulated annealing, the substructure of the modules
  found, and the estimate that most of the modules of the Amazon network are below the limit of Eq.
  (21).
- Estimates and expectations without a precise statement: a value of `Q` larger than `0.3`–`0.4` is "a
  clear indication" of modules; a very large module conceals substructures with a small probability;
  the problem "can only get worse if we increase the network size";
  the problem is "most likely to occur" for modules with about `√(2L)` links or fewer.
- The beliefs of the published Conclusions: quality functions that are sums over the modules "will have
  a resolution limit", and an average over the modules would give "very different results". Section 10
  says what is known.
- The methodological advice to examine the modules found by optimizing the modularity inside each of
  them.
- The citations that give context (Section 2).

## 10. The paper in the literature

Searches of 21 December 2026: Crossref and arXiv for errata, comments and later versions of the paper;
web searches for the resolution limit of modularity, the maximum of the modularity over classes of
networks, and formalizations; the reference lists of the works found. Among the many works that cite
the paper, the list keeps those that prove or claim something about its results. No erratum or comment
was found.

### Before the paper

- Newman and Girvan (Phys. Rev. E 69, 026113, 2004, <https://doi.org/10.1103/PhysRevE.69.026113>)
  introduced the modularity.
- Guimerà, Sales-Pardo and Amaral (Phys. Rev. E 70, 025101(R), 2004,
  <https://doi.org/10.1103/PhysRevE.70.025101>) computed the largest modularity of a one-dimensional
  lattice divided into equal modules, `1 - 2/√S`, in a study of the modularity of random graphs. This is
  the value of Eq. (11). What the paper adds is the interpretation of `√L` as a scale, the comparison
  of partitions that differ by one merger, and its consequence for communities.
- Danon, Díaz-Guilera, Duch and Arenas (J. Stat. Mech. P09008, 2005,
  <https://doi.org/10.1088/1742-5468/2005/09/P09008>) gave the example of Eq. (6).
- Muff, Rao and Caflisch (Phys. Rev. E 72, 056107, 2005,
  <https://doi.org/10.1103/PhysRevE.72.056107>) are cited by the paper for the observation, on data, that
  optimizing the modularity groups small modules.

### Concurrent work

- Brandes, Delling, Gaertler, Görke, Hoefer, Nikoloski and Wagner, *On modularity clustering* (IEEE
  Trans. Knowl. Data Eng. 20, 172–188, 2008, <https://doi.org/10.1109/TKDE.2007.190689>; first version
  of August 2006, under the title *Maximizing Modularity is hard*,
  <https://arxiv.org/abs/physics/0608255>, a month after the paper's). They prove that maximizing the
  modularity is NP-hard, and in both versions that a partition of maximal modularity splits none of the
  cliques of the networks that they build (Lemma 4.1 of the published version). Both cite the paper.
  The published version also has results that overlap with what the formalization proves beyond the
  paper's text: the maximal modularity of `k` disjoint cliques of the same size is `1 - 1/k` (Corollary
  6.4), and the partitions of maximal modularity of a cycle of any length (Proposition 6.5, Lemma 6.6
  and Theorem 6.7).

### Since the paper

Extensions of the resolution limit:

- Kumpula, Saramäki, Kaski and Kertész (Eur. Phys. J. B 56, 41–45, 2007,
  <https://doi.org/10.1140/epjb/e2007-00088-4>) extend the paper's argument to the Potts model of
  Reichardt and Bornholdt, with its resolution parameter `γ`: the best number of modules is `√(γL)`.
- Good, de Montjoye and Clauset (Phys. Rev. E 81, 046106, 2010, <https://arxiv.org/abs/0910.0165>)
  revisit the ring of cliques: groups of `ℓ` cliques are better than groups of `ℓ - 1` when the number
  of cliques exceeds `ℓ (ℓ - 1) (m (m - 1)/2 + 1)`, and if the same weight is spread over links from each
  clique to all the others, merging two cliques never helps. They attribute the limit to the difference
  between the number of links between two modules and the one that the null model expects, and show that
  many partitions have a modularity close to the maximum. They give the modularity of the best partition
  of the ring without a proof (Appendix A), with a number `ℓ` that is smaller by one than their
  inequality implies. [`IsRingOfCliques.isOptimal_groups`](../../Fortunato2007/Consequences/RingOfCliques.lean#L187) proves that, between their thresholds, the
  groups of `ℓ` cliques are the best among all partitions when `ℓ` divides the number of cliques.
- Berry, Hendrickson, LaViolette and Phillips (Phys. Rev. E 83, 056119, 2011,
  <https://doi.org/10.1103/PhysRevE.83.056119>, <https://arxiv.org/abs/0903.1072>) derive the limit for
  weighted networks, `√(Wε/2) - ε` for a total weight `W` and links of weight `ε` between modules, and use
  weights to lower it. For `ε = 1` it is the threshold `√(L/2) - 1` of E6.
- Lancichinetti and Fortunato (Phys. Rev. E 84, 066122, 2011, <https://arxiv.org/abs/1107.1155>) show
  that a resolution parameter does not solve the problem: small modules are merged and large ones are
  split, and in networks with modules of very different sizes no value avoids both.
- Lu, Cross and Szymanski (Information Sciences 525, 54–66, 2020,
  <https://doi.org/10.1016/j.ins.2020.03.082>, <https://arxiv.org/abs/1902.04243>) explain the limit in
  stochastic block models by the densities of links inside and between the modules.

Sharper forms of the paper's statements, for the maximum of the modularity:

- Trajanovski, Wang and Van Mieghem (Eur. Phys. J. B 85, 244, 2012,
  <https://doi.org/10.1140/epjb/e2012-20898-3>) determine the largest modularity of a connected network
  with given numbers of links and modules. The modules are joined by `m - 1` links that form a tree
  (their Corollary 2), not by the ring that the paper assumes (E4). Their Eq. (4) is the identity
  `Q = 1 - l_inter/L - 1/m - ∑_s (d_s/2L - 1/m)²` ([`modularity_eq_sub_sum_sq`](../../Fortunato2007/MostModular/Bounds.lean#L84)), in another form.
- McDiarmid and Skerman (J. Complex Networks 6, 596–619, 2018,
  <https://doi.org/10.1093/comnet/cnx046>, <https://arxiv.org/abs/1606.09101>) prove in their Proposition
  10 the two bounds of E4: `1 - 2/√L + 1/L` for connected networks, and `1 - 2/√L` for connected networks
  without bridges, attained by a cycle whose length is a square. Their proof is the short one: the
  convexity bound `∑_s d_s² ≥ (2L)²/m` and the number of links between modules. It takes partitions into
  at least two parts, and the second bound needs `L ≥ 4`: it fails for the triangle, whose maximal
  modularity is `0`.

Sharper forms, for the resolution limit:

- McDiarmid and Skerman (Random Structures and Algorithms 57, 211–243, 2020,
  <https://doi.org/10.1002/rsa.20910>, <https://arxiv.org/abs/1808.02243>) state the paper's result as: a
  connected component with fewer than `√(2L)` links is inside one module of every partition of maximal
  modularity. This is the form of Eq. (21) that holds as printed (E9).
- McDiarmid and Skerman, *Modularity and random graphs* (preprint, 2025,
  <https://arxiv.org/abs/2509.22066>), recall this form and show that `√(2L)` is exact for a component
  made of two connected graphs with the same number of links joined by one link, as in E9.
- Louf, McDiarmid and Skerman (ITCS 2024, LIPIcs 287, 78:1–78:21,
  <https://doi.org/10.4230/LIPIcs.ITCS.2024.78>, <https://arxiv.org/abs/2312.07521>) prove an exact
  criterion (Theorem 1.4). Let `α` be the fraction of the links that a connected component `H` holds, and
  `ĥ` the minimum over the sets of nodes `U` of `H`, other than the empty set and `H`, of
  `e(U, H∖U) vol(H) / (vol(U) vol(H∖U))`, where `e` counts links and `vol` is the total degree. Every
  partition of maximal modularity splits `H` if `α > ĥ`, none does if `α < ĥ`, and some do and some do not
  if `α = ĥ`. It implies the form of Eq. (21) above, and explains E3: for the two trees, `α = 1/2` and
  `ĥ ≤ 2/5`.

Other quality functions, on which the published Conclusions express two beliefs:

- Traag, Van Dooren and Nesterov (Phys. Rev. E 84, 016114, 2011, <https://arxiv.org/abs/1104.3083>) define
  "resolution-limit-free" methods, and prove that the constant Potts model is one. Its quality function
  is a sum over the modules, so that under their definition the belief that every such sum has a
  resolution limit is wrong; its resolution is set by a parameter instead of by the network.
- Kawamoto and Rosvall (Phys. Rev. E 91, 012809, 2015, <https://arxiv.org/abs/1402.4385>) estimate the
  resolution limit of the map equation, which is set by the number of links between modules instead of
  the number of links of the network.
- Fortunato (*Quality functions in community detection*, Proc. SPIE 6601, 660108, 2007,
  <https://doi.org/10.1117/12.726703>, <https://arxiv.org/abs/0705.4445>) works out the average of the terms
  of the modularity for ring-like configurations. Its best partition has two modules, whatever the
  network, so that its scale is of order `L`.
- Peixoto (Phys. Rev. Lett. 110, 148701, 2013, <https://doi.org/10.1103/PhysRevLett.110.148701>) finds a
  limit of the same order for the inference of stochastic block models by minimum description length: at
  most about `√N` blocks are found in a sparse network with `N` nodes.

Methods that respond to the limit: Ruan and Zhang (Phys. Rev. E 77, 016104, 2008,
<https://doi.org/10.1103/PhysRevE.77.016104>) optimize the modularity recursively inside the modules
found, and Arenas, Fernández and Gómez (New J. Phys. 10, 053039, 2008,
<https://doi.org/10.1088/1367-2630/10/5/053039>) change the scale by adding the same self-link to every
node.

### Formalizations

No formalization of the paper, of its results or of the modularity of networks was found, in Lean or in
another system, outside the collection that this repository belongs to.

## 11. What's next

### Open directions

- **When a set of nodes with external links is not split.** Louf, McDiarmid and Skerman characterize the
  connected components that are split by a best partition. [`exists_superset_of_isOptimal`](../../Fortunato2007/Cliques.lean#L66) is a sufficient
  condition for a clique with external links not to be split. A criterion for any set of nodes, in terms
  of its expansion and its number of external links, would contain both. For two cliques joined by one link
  that form a component, Willson and Warnow (<https://arxiv.org/abs/2309.09386>, Lemma 7) prove that a best
  partition keeps the component whole or splits it into the two cliques.
- **How likely hidden modules are.** The paper says that a very large module conceals smaller ones with a
  small probability. For a fixed number of planted modules, Bickel and Chen (PNAS 106, 21068–21073, 2009,
  <https://doi.org/10.1073/pnas.0907096106>) and Zhao, Levina and Zhu (Ann. Statist. 40, 2266–2292, 2012,
  <https://doi.org/10.1214/12-AOS1036>) prove that the best partition is the planted one with high
  probability, under conditions on the densities. The open case is a number of modules that grows with the
  network, where the statement to aim for is a bound on the size of a module of the best partition that
  contains two planted ones. It needs control of all partitions at once.
- **Quality functions that are averages.** Fortunato's computation (Section 10) is for ring-like
  configurations: the average of the terms of the modularity is at most `1/m - 1/L - 1/m²`. The statement to
  aim for is the same for all networks and partitions, and an answer to whether some average of the
  qualities of the modules is resolution-limit-free in the sense of Traag et al.

### Simpler proofs

- **Eqs. (10) and (11) without a derivative.** `Q_M(m, L) = 1 - 2/√L - (m - √L)²/(m L)`: completing the
  square gives the maximum, where it is attained, and by how much the other values of `m` fall short. The
  paper differentiates and checks the zero. Checked in Lean, as the proof of
  [`External.GuimeraEtAl2004.equation4`](../../Fortunato2007/External/GuimeraEtAl2004/OneDimensionalLattice.lean#L39).
- **Section 4 without the ratios `a_i`, `b_i`.** For any two modules, `ΔQ = l_int/L - d_1 d_2/(2L²)`, so that
  the merger raises the modularity if and only if `l_int > d_1 d_2/(2L)`: the number of links between the
  modules exceeds the number that the null model expects. Eqs. (14) to (17), (21) and the correct
  thresholds of E6 and E8 are special cases, by `d_i = 2 l_i + l_int + b_i l_i`, in the notation of
  Section 4. Checked in Lean ([`IsMerge.modularity_sub`](../../Fortunato2007/ResolutionLimit/Merge.lean#L72)). The formula is that of Newman's greedy algorithm
  (Phys. Rev. E 69, 066133, 2004, <https://doi.org/10.1103/PhysRevE.69.066133>). Good et al. and Fortunato's
  review (Phys. Rep. 486, 75–174, 2010, <https://doi.org/10.1016/j.physrep.2009.11.002>) derive the limit from
  it, the review as a bound of about `√(2L)` on the total degrees, which for modules with `l^out ≤ 2 l` gives
  the `√(L/8)` of E8.

### The formalization

- The best partitions of a ring of cliques for every number `n` of cliques. The library has them when `t`
  divides `n` and `t (t - 1) M ≤ 2 n ≤ t (t + 1) M`, with `M = m (m - 1) + 2`
  ([`IsRingOfCliques.isOptimal_groups`](../../Fortunato2007/Consequences/RingOfCliques.lean#L187)). In general they consist of `k` groups of sizes `⌊n/k⌋` and `⌈n/k⌉`,
  where `S(k - 1) - S(k) ≥ 2n/M ≥ S(k) - S(k + 1)` and `S(k)` is the sum of the squares of the sizes. The
  argument is that of Proposition 6.5 and Lemma 6.6 of Brandes et al. for cycles.
- The theorem of Brandes et al. for cycles of any length, and the largest modularity of connected networks
  with given numbers of links and modules, by Trajanovski et al., would complete Section 3.
- The criterion of Louf et al. would replace [`IsOptimal.exists_superset_of_component`](../../Fortunato2007/ResolutionLimit/Components.lean#L60), which it implies.
- [`Fortunato2007/Basic/`](../../Fortunato2007/Basic) holds one general result: a connected graph whose
  vertices are divided into `k` classes has at least `k - 1` edges between different classes, through the
  quotient of a graph by a map. It would go in Mathlib's `Combinatorics/SimpleGraph/`, and depends on
  Mathlib only.
- [`Fortunato2007/External/`](../../Fortunato2007/External) holds the modularity of Newman and Girvan with
  its matrix `e`, the weak communities of Radicchi et al., and the values of Guimerà et al. and Danon et
  al., which other papers on modularity cite.
- [`Fortunato2007/Partitions.lean`](../../Fortunato2007/Partitions.lean) and [`Fortunato2007/Labellings.lean`](../../Fortunato2007/Labellings.lean) compare the modularities of
  partitions that differ by a merger, a split or a move, for any network. They are what a formalization
  of another result on partitions of maximal modularity would use first.
