# Sharp links and single-vertex changes at every balanced order

Let T(n) be the number of triples in the balanced cyclic construction on n vertices. These triples meet all three color classes, or meet one class twice and its cyclic successor once. For every n, the largest admissible link on a complete balanced cyclic core of order n has exactly T(n+1)−T(n) edges. An admissible link is a graph on the old vertices whose triangles contain no triple of the old system. Its edges specify the triples incident to the new vertex.

Put B(k)=2k²+k(k−1)/2. The values are

| Old class sizes | Maximum link size |
|---|---|
| k, k, k | B(k) |
| k+1, k, k | B(k)+2k |
| k+1, k+1, k | B(k+1)−(k+1) |

Each maximum is attained by placing the new vertex in a smallest class. The balanced configurations with two equal sizes agree up to cyclic rotation. The cases with fewer than three old vertices follow by inspection.

## Deleting a vertex from a larger class

Suppose A has m vertices and its successor B has fewer than m. In any admissible link there is a vertex of A with at most m−1 neighbors in A and B combined. To see this, choose a maximal clique Q in the link induced by A. For each q in Q, count its nonneighbors in A, counting q itself. These sets cover A: an outside vertex adjacent to every member would enlarge Q. Hence the sum of their sizes is at least m.

The B-neighborhoods of distinct members of Q are disjoint, because otherwise their edge would complete a forbidden triangle with a B vertex. Thus the sum of their B-degrees is at most |B|, strictly less than m. Some q has fewer B-neighbors than A-nonneighbors. This gives the claimed degree bound. [Lean proof of the deletion lemma](./CliqueDeletion.lean)

For sizes k+1,k,k, apply the lemma to the largest class. Some vertex in it has at most k neighbors in that class and its successor together and at most k more in the third class. Delete it. The remaining link lies on a balanced k,k,k core, where the [equal-class theorem](./README.md) bounds its size by B(k). Restoring the deleted vertex adds at most 2k link edges.

For sizes k+1,k+1,k, add an old vertex to the deficient class and connect it in the link only to its entire successor, of size k+1. Any new link triangle uses two members of that successor and one member of its predecessor. Such a triple is allowed in the link. The enlarged link has k+1 additional edges and lies on a core with three classes of size k+1. Its size is at most B(k+1). Direct counting in the cyclic construction gives equality in all three rows.

## Arbitrary deletions and additions through one vertex

For every balanced cyclic C on n vertices, every vertex x, and every tetrahedron-free family H on the same vertices,

    |C ∖ H| ≥ |{ e ∈ H ∖ C : x ∈ e }|.

First consider the complete old cyclic core obtained by deleting x from C. We claim that its maximum link size is precisely the degree of x in C. If this old core is balanced, the table applies, and restoring x puts it in a smallest class (including a tie). Otherwise x belonged to a smallest class of C. Let b be the size of that class's successor. Complete its deficient class by adding a replacement old vertex adjacent in the link only to those b successor vertices. This extends any admissible link by b edges to an admissible link on C. The table bounds the latter by the cyclic degree obtained by adding a new vertex to the class of x. That degree is exactly b more than the original degree of x in C: the replacement gives one new choice for the second vertex in the class and b choices for the successor vertex. The claimed upper bound follows, and the original cyclic link attains it.

Return to H. Discard every edge of H outside C that avoids x. Among triples avoiding x, let M be those of C missing from H. Every link triangle at x supported on an old cyclic triple belongs to M; if its old triple were present, those four vertices would form a tetrahedron. For each such triangle delete one link edge. This costs at most |M| edges and leaves an admissible link on the complete old cyclic core. Its size is at most the degree of x in C. Equivalently the original link has at most that degree plus |M| edges. The old family has lost exactly |M| triples relative to C. Adding the two inequalities gives at most |C| triples after discarding the nonincident new edges, which is the displayed inequality.

In particular, even arbitrary deletions from a balanced cyclic construction cannot pay for a strict improvement if all added triples contain a common vertex. The global maximization over arbitrary tetrahedron-free systems remains open.

## Unequal classes

The group reduction and four-pattern enumeration in the equal-class proof also give an exact finite optimization for three arbitrary positive class sizes. In a class of size s choose a favorite of size a≥1, an alternative of size 0≤u≤min(a,s−a), and s−a−u singletons. The internal contribution is (s²−a²−u²−(s−a−u))/2. For each of the four patterns and its cyclic rotations, add the products of the source and target sizes for all arrows, including the singleton arrows to the favorite. Maximize over these integer choices in all three classes. The symmetrization gives the upper bound without using equality of the class sizes. Conversely each choice realizes its stated edge count: place complete multipartite graphs inside the classes and insert the cross edges specified by the arrows. A zero-size target contributes no edges, and deleting the dummy creates no forbidden triangle.

The [calculator](./unequal.py) takes the class sizes in the cyclic order of the old triples. For example, `python3 unequal.py 6 5 5` returns 70. Direct enumeration of every labelled graph on each positive ordered size profile of total order at most seven gave the same answer on all 35 profiles.
