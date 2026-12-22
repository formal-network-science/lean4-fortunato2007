# Radicchi et al. 2004

F. Radicchi, C. Castellano, F. Cecconi, V. Loreto and D. Parisi, *Defining and identifying
communities in networks*, Proceedings of the National Academy of Sciences 101, 2658–2663 (2004),
<https://doi.org/10.1073/pnas.0400054101>.

[`WeakCommunity.lean`](WeakCommunity.lean) defines the inner and the outer degree of a node of a
subgraph, and a community in a weak sense, the source's Eq. (2): a subgraph whose nodes have a sum of
inner degrees larger than the sum of their outer degrees. The source states no theorem that the paper
uses.

The paper compares its notion of module with this definition: a subgraph with `l_s^out = a l_s`
external links is a community in the weak sense if and only if `a < 2`
(`Fortunato2007.isWeakCommunity_iff_lt_two`, [`Modularity.lean`](../../Modularity.lean)).
