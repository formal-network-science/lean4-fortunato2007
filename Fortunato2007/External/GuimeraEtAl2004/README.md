# Guimerà, Sales-Pardo and Amaral 2004

R. Guimerà, M. Sales-Pardo and L. A. N. Amaral, *Modularity from fluctuations in random graphs and
complex networks*, Physical Review E 70, 025101(R) (2004),
<https://doi.org/10.1103/PhysRevE.70.025101>.

[`OneDimensionalLattice.lean`](OneDimensionalLattice.lean) states the source's Eq. (3), the modularity
`(S - r)/S - 1/r` of the division of a one-dimensional lattice with `S` nodes into `r` modules of
contiguous nodes, as a function of real numbers, and proves its Eq. (4): the maximum is `1 - 2/√S`, at
`r = √S`. The source gives the maximum without a derivation; the proof here writes the function as
`1 - 2/√S` minus a square.

The paper says that its Eq. (11) coincides with this result. The module
[`MostModular/Lattice.lean`](../../MostModular/Lattice.lean) proves it on the lattice itself: Eq. (3)
is the modularity of the partition, and for `S = k²` the partition into `k` modules is the best among
all partitions.
