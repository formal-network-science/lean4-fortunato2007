# Newman and Girvan 2004

M. E. J. Newman and M. Girvan, *Finding and evaluating community structure in networks*, Physical
Review E 69, 026113 (2004), <https://doi.org/10.1103/PhysRevE.69.026113>.

[`Modularity.lean`](Modularity.lean) defines the matrix `e` of the fractions of edges between
communities, the fractions `a_i = ∑_j e_ij`, and the modularity `Q = ∑_i (e_ii - a_i²)`, and proves
the second form of the source's Eq. (5), `Q = Tr e - ‖e²‖`, which the source writes without a proof:
it follows from the symmetry of `e`.

The paper takes the modularity from this source and writes it, in Eq. (1), as
`∑_s [l_s / L - (d_s / 2L)²]`. The theorem `Fortunato2007.equation1`
([`Modularity.lean`](../../Modularity.lean)) proves that the two agree.
