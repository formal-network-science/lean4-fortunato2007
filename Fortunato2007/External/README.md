# The results the paper cites

One directory per source, `Fortunato2007/External/<Source>/`, with modules
`Fortunato2007.External.<Source>.…`,
declarations in the namespace `External.<Source>`, and a `README.md` giving the source, the
statement, and how the paper uses it. Each result is stated in its source's terms and proved
(formalize-math-paper, Phase 5). These modules import Mathlib, `Fortunato2007/Basic/` and the libraries
this repository requires, never the paper's library.

A source that another repository of the collection already formalizes (lean4-netsci, a hub's
library, or the repository of a paper) is not formalized again: its statement here is proved from
that repository's theorem (lean4-netsci, docs/CONVENTIONS.md, Sections 4 and 6).

| Source | What it gives |
| --- | --- |
| [`NewmanGirvan2004/`](NewmanGirvan2004) | the modularity `∑_i (e_ii - a_i²)`, which Eq. (1) writes with the numbers of links |
| [`RadicchiEtAl2004/`](RadicchiEtAl2004) | the definition of a community in the weak sense |
| [`GuimeraEtAl2004/`](GuimeraEtAl2004) | the modularity of the partitions of a one-dimensional lattice, and its maximum |
| [`DanonEtAl2005/`](DanonEtAl2005) | the modularity of disjoint fully connected components, and its limit |
