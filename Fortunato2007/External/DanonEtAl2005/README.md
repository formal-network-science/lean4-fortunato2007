# Danon et al. 2005

L. Danon, A. Díaz-Guilera, J. Duch and A. Arenas, *Comparing community structure identification*,
Journal of Statistical Mechanics (2005) P09008,
<https://doi.org/10.1088/1742-5468/2005/09/P09008>.

[`DisjointComponents.lean`](DisjointComponents.lean) states the example of the source's Section 2: a
network of `n_c` fully connected components of the same size, without links between them, has the
modularity `1 - 1/n_c` for the partition into the components, and this value tends to `1` as `n_c`
grows. The proof is the source's computation, `e_ii = 1/n_c` and `e_ij = 0` for `i ≠ j`.

The paper starts its search for the most modular network from this example, Eq. (6). The theorem
`Fortunato2007.equation6` ([`MostModular/Disconnected.lean`](../../MostModular/Disconnected.lean))
proves it by the paper's own computation, with numbers of links, `tendsto_equation6` takes the limit
from this module, and
`Fortunato2007.equation6_cliques` proves that no partition has a larger modularity.
