# Fewer prescribed sites for stacked MCA lower bounds

Private proof, 13 December 2026. This extends the [public shifted construction](https://starks.provably.fast/threads/bt1_b4f9c8159f46f8745e1e901d). Novelty is unconfirmed. The final section gives conditions for avoiding collisions in linear triple systems.

## The r = 10k endpoint in one paragraph

Use a common zero core of k−3 sites and three distinct labels a,b,c elsewhere. Put V equal to its monic locator. Use the three formal graphs

    0,  V(X)·(X−a)/(c−a)·(t+(X−c)u),  V(X)·(X−b)/(c−b)·(t+(X−c)v).

They have degree at most k−1. Receive the shared value at a,b,c. The two normalized linear factors coincide only at c. All direction calculations from the three-graph construction now apply verbatim after discarding V at each noncore site. Alternatively use the cycle proof below. With A=n−r, give each graph A−k additional singleton sites, using k+3(A−k) sites in all. At n=16k and A=6k that is exactly n. No triple-counting choice lemma is necessary.

## Common mechanism

Let C be any linear [n,k] MDS code over a finite field of size q. Suppose A≥k+1, m≥3 and

    N = m(n−A+1),        q > max(N, binom(N,2)).

Shorten at k−d fixed zero coordinates, leaving an MDS code of dimension d. That is, each shortened word vanishes at the removed coordinates, and arbitrary values on any d remaining coordinates determine one such word. Formal graphs are codewords linear in independent indeterminates. At other coordinates the received word takes either one graph value, a value shared by several graphs, or a new site-specific indeterminate. Ensure that each graph agrees identically at exactly A−1 sites and the N nonzero differences of received value minus graph value represent distinct projective points.

Choose a parameter vector b avoiding all N kernels. With b fixed, equality of two ratios of the corresponding forms at a and b excludes one proper hyperplane for a. This gives a simultaneous choice by the field bound. Evaluate the received forms at a and b to give f,g and do the same to the graphs. Each mismatch cancels at its own finite challenge. The resulting A-site fit cannot lift jointly because on the original A−1≥k sites the second component is uniquely determined and then fails at the added site. Thus at least N distinct bad challenges occur. At unused sites the fresh coefficient immediately distinguishes mismatches across sites, and at a given such site the graph values must be distinct as forms.

## Cycle construction, no generic label assumptions

For d=3 take m distinct label sites c₁,…,cₘ and use cyclic indices. Graph i interpolates independent values t_{i−1},t_i at c_{i−1},c_i. Its third parameter u_i is private. For Reed–Solomon, divide by the core locator and use the affine interpolant plus u_i(X−c_{i−1})(X−c_i), absorbing the nonzero core values into the labels. For MDS choose any third interpolation site for u_i. Receive t_i at c_i, using unscaled form values in the MDS convention. At nonincident sites the u_i coefficient is nonzero by the MDS property. Add A−k singleton sites per graph. The requirement is

    n ≥ k−3+m + m(A−k).

A mismatch at an edge site c_j has just one private coefficient u_i and the sole t-label outside the two incident labels of i is t_j. A singleton mismatch has two private coefficients, identifying the unordered pair i,h. One of i's labels is not used by h. The ratio of its coefficient to that of u_i determines x. In the MDS convention, were this ratio equal at two distinct sites, some nonzero combination of these two basis words would vanish at both those sites and at i's other label, contradicting dimension three. A linear combination vanishing at both exists because the two ratios agree. This includes the possibility that a coefficient is zero. These arguments prove the required distinctness.

The public shifted bound at the same m needs n≥k−2+m(A−k+1). The cycle saves one site, independently of m. At m=3 the savings give the endpoint in the first paragraph.

## General blocks without exceptional sites

Take d≤k. Let m distinct d-subsets E_i of a b-element label set meet pairwise in at most t positions, with t≥1 and d>3t. Realize the labels by b distinct noncore coordinates. Graph i interpolates the d independent t-labels on its block. Receive the designated t-label at every label site. Allocate L=A−k−1 singleton sites per graph. The requirement is

    n ≥ k−d+b+mL.                                               (1)

Each graph has k joint sites initially, and it gets L more. At a point outside a block all d interpolation coefficients are nonzero by MDS. A mismatch at a label outside E_i therefore has support E_i plus that label. The support identifies i since any other block meets it in at most t+1<d positions.

At a singleton the mismatch between i and h has support contained in E_i∪E_h. Each active block contributes at least d−t labels. Every other block meets the union in at most 2t<d−t positions. The active pair is determined, even if every shared coefficient cancels. Support size is at least 2(d−t)>d+1, so these directions cannot coincide with label mismatches. The ratio of two coefficients exclusive to E_i determines the site by the dimension-d MDS argument, using the other d−2 interpolation sites. This proves (1).

For example, graphs of functions on d arguments over an auxiliary field with s≥d elements, given by polynomials of degree ≤t, give m=s^(t+1) blocks on b=sd labels. There is no need to embed that auxiliary field in the coding field. One can also use only O(log m) labels when k is large enough. Use words of length d over a 16-letter alphabet as sets of position-letter pairs, with t=floor((d−1)/3). Each selected word forbids at most binom(d,t+1)·16^(d−t−1) words having more than t agreements with it. Greedy selection therefore gives at least 16^(t+1)/2^d ≥ 2^(d/3) words, with b=16d. Take d=max(4,ceil(3 log₂ m))≤k.

## Linear triple systems and the Hall condition

In the special case d=3, t=1, allow a simple collection of triples with pairwise overlap at most one. Put Δ equal to the maximum number of other triples meeting a block. Then Δ≤3 floor((b−3)/2). For the arbitrary-MDS version below use

    u = n−(k−3)−b−mL,      v = n−(k−3).

For Reed–Solomon the common core can be selected *after* label and singleton assignment by working with residual quadratics and then multiplying all values by the chosen locator. Thus in the RS case use instead

    u = n−b−mL ≥ k−3,      v = n.

In either case require u≥0, along with the indicated RS restriction. Any one of the following is sufficient.

1. u≥Δ.
2. u+L≥Δ and there are disjoint blocks i,j with (u+1)(v−b+1)>deg(i)·deg(j).
3. u+L≥Δ and (u+1)(v−b+1)>Δ²+Δ for arbitrary triples.

Indeed, for blocks i,j sharing a, the difference of their interpolation coefficients of a is a nonzero dimension-three word, vanishing at a. It is nonzero because its value at another label of i differs from the corresponding value for j. It therefore has at most one further zero. Forbid each such nonlabel site for assignment to both i and j. Graph i excludes a set F_i of size at most deg(i). Now singleton supports have size 5 or 6 and contain the two entire active blocks. There is no third block in this union. At a label mismatch the support has size 4 and contains its unique active block. Ratios recover the site as before.

Assign the L positions per block by matching against allowed sites. For any proper nonempty subset of blocks the union of allowed sites has size at least mL+u−Δ≥(m−1)L. For all blocks the union has size mL+u−|∩F_i|. Hall's condition follows if |∩F_i|≤u. Case 1 is immediate. For the other cases choose a uniformly random injection of labels into the v available sites.

For any two **distinct** intersecting pairs of blocks the expected number of common forbidden nonlabel sites is at most 1/(v−b+1). Their two five-label unions differ since each union contains exactly the two constituent blocks. Expose all labels except one belonging to the second union but not the first. The missing label may be the shared center itself, as in a Pasch configuration. Both possibilities must be handled.

When a new noncentral label exists, condition on all labels except it. The first pair determines at most one nonlabel site x. In the second pair the required coefficient at x equals a fixed value. Changing one of the two roots while fixing the other root and the normalization point changes this coefficient injectively. Otherwise two different coefficient words agree at x, their common root and the normalization point, a contradiction. The two words are distinct since the union of their roots has three points. When only the center is new, let f,g be nonzero basis words vanishing respectively on the two pairs of fixed roots. The condition at x for a center c is f(x)g(c)−g(x)f(c)=0. This nonzero dimension-three word has one zero at x, leaving at most one other permissible c. In either case at most one of the v−b+1 choices succeeds.

For case 2 every common forbidden site must arise from two distinct pairs incident to i,j. Summing the expectations gives the stated inequality, hence an assignment with |∩F_i|≤u by integrality. For case 3 choose any three distinct blocks i,j,h. Count all distinct pair choices incident to i and j as above. If a common forbidden site arose from the same pair ij, it also arises from a distinct pair incident to h. This adds at most Δ choices. The strict inequality again proves existence.

In particular (1) works for every Steiner triple system with b≥9 and L≥max(14,Δ). Its m=b(b−1)/6 blocks have degree Δ=3(b−3)/2 and at least one disjoint pair. Then v−b+1≥mL+1>Δ², and condition 2 applies.
