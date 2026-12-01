# A sharp one-vertex extension bound for the cyclic Turán construction

Let C be the cyclic triple system with three classes of size k. Its triples are the rainbow triples and those having two vertices in one class and one in its successor. For every k ≥ 1, adding one vertex to C permits at most

**B(k) = 2k² + k(k−1)/2**

new triples in a tetrahedron-free system. This bound is attained by placing the new vertex in one of the three cyclic classes. On 3k vertices a consequence is that a balanced cyclic construction cannot be improved by additions all incident to one vertex, even if arbitrarily many original triples are removed. The unrestricted Turán problem remains open.

The [all-orders extension](./AllOrders.md) gives the sharp link size for the other two balanced class profiles and proves the single-vertex inequality at every order.

## The link graph

The new triples correspond to edges in a graph L on the old vertices. Its triangles must avoid all triples of C. In particular L has no rainbow triangle. For each old color A with successor B, two adjacent A vertices cannot have a common neighbor in B. These two conditions suffice because they cover exactly the triples of C. Placing the new vertex in class A gives k² rainbow triples, k² triples with another A vertex and a B vertex, and k(k−1)/2 triples with two vertices of the predecessor class.

## Symmetrization within each color

Among admissible graphs with the most edges, choose one maximizing the sum of squared vertex degrees. For nonadjacent vertices s and t of the same colour, either can take the other's neighbors while preserving admissibility. The old and new triangles have the same colour patterns under the map sending the copy to its original. The two vertices must therefore have equal degree.

For any vertex v write d for its degree and δ for the adjacency indicator of vs minus that of vt. Copying s onto t changes the degree of v to d+δ. Copying in the opposite direction changes it to d−δ. These formulas also hold at s and t because their degrees agree and they are nonadjacent. Both copies attain the original edge maximum, so neither can increase the sum of squared degrees. Adding the two comparisons and using (d+δ)²+(d−δ)²=2d²+2δ² forces δ=0 at every vertex. Thus s and t have identical neighborhoods globally.

Group vertices of the same colour with identical neighborhoods. Each group is independent, distinct groups inside a colour are completely joined, and adjacency between any two groups is uniform. Every adjacent pair of groups contributes exactly the product of their sizes to the edge count. [Lean verification of symmetrization and the weighted quotient](./ColoredSymmetrization.lean)

Each group in B can meet at most one group in A, since distinct A groups are adjacent. Draw an arrow from the B group to that A group when they meet. Thus each group chooses at most one target in the preceding color, and a rainbow triangle is exactly a directed three-cycle. Conversely any such triangle-free set of choices, with all intra-class edges between distinct groups, gives an admissible link.

## Reduction to four patterns

Order the groups within each color by nonincreasing size, breaking ties once. Call the first group the favorite. Keep the group sizes fixed and optimize the arrows. Among maxima choose an arrow map with the most sources pointing to their favorite. An arrow can be redirected to its favorite unless the favorite has a two-step directed path back to its source. Such a redirection either gains edges or improves the tie-break. A favorite has at most one two-step endpoint. Hence in each class at most one source fails to choose the favorite of its target class. [Lean proof of favorite optimization and uniqueness](./FavoriteArrows.lean)

All incoming arrows to a class therefore choose its favorite or one other group, called the alternative. The exceptional source itself has an incoming arrow, since it ends a two-step path. Thus it is either a favorite or an alternative. Groups outside those two receive no arrows and all choose the favorite. Splitting each such group into singletons retains cross-edges and adds all the intra-class edges between its members. This creates no forbidden triangle: the original group has no neighbors in its successor color. We may thus take every remaining group to be a singleton.

Label favorites 0 and alternatives 1, using a dummy of weight zero when there is no alternative. An untargeted dummy can point to the favorite. In the following table each column gives the targets of sources 0 and 1 in a class, in that order. A dash means no target. The three classes follow the direction of the arrows.

| Pattern | Class 1 | Class 2 | Class 3 |
|---|---|---|---|
| I | (–,0) | (0,0) | (0,0) |
| II | (0,–) | (0,0) | (1,0) |
| III | (0,1) | (0,1) | (1,0) |
| IV | (1,0) | (1,0) | (1,0) |

Every permissible pattern is dominated by a cyclic rotation of one of these four. Domination means every target is at least as good in the order 0 ≥ 1 ≥ no target, hence the dominating pattern has at least as many edges. To check exhaustively, each class has five possible ordered actions: (0,0), (1,0), (–,0), (0,1), (0,–). Discard triples of actions that return either starting core source to itself in three steps. Comparing the remaining patterns coordinate by coordinate gives the table. The finite statement is checked by `four_cases` in the [Lean source](./CyclicLinkBound.lean). The [short enumeration](./patterns.py) prints its four rows.

## Four integer inequalities

Let a,b,c be the favorite sizes and u,v,w the corresponding alternative sizes. Thus 0 ≤ u ≤ a, a+u ≤ k, and similarly in each other class. Put x = k−a, y = k−b, z = k−c. Write f(t)=t(t+1), g(t)=t(t−1), both nonnegative for every integer t. Relative to always targeting favorites, let L be the number of cross-edges lost. If E is the link edge count, summing the complete multipartite edge counts and the chosen cross-edges gives

    D = 2(B(k)−E)
      = 2k² + 2k + g(a)+g(b)+g(c)+g(u)+g(v)+g(w) − 2[k(a+b+c)−L].

The four patterns give the following identities.

1. **I.** L=ab and D=f(x+y−k)+f(z)+g(u)+g(v)+g(w).
2. **II.** L=ub+c(a−u) and D=f(x+z−k)+f(y−u)+g(v)+g(w)+2uz.
3. **III.** L=u(b−v)+v(c−w)+c(a−u). The expression for D is the one in II with 2uz replaced by 2[uz+v(c−w)−uv]. This bracket is nonnegative. Indeed uz+v(c−w) ≥ min(u,v)(z+c−w) = min(u,v)(k−w) ≥ uv since u,v,w ≤ k/2.
4. **IV.** L=a(b−v)+b(c−w)+c(a−u). Let p=(a−u,b−v,c−w) and q=(k−a−u,k−b−v,k−c−w). Both vectors are nonnegative. With cyclic indices,
   
       2D = k(k−2) + 2Σqᵢ + Σ(qᵢ−pᵢ₊₁)² + 2Σpᵢpᵢ₊₁.

   This is nonnegative for k ≥ 2. For k=1 the entire core is one triple, so the link on its three vertices has at most two edges.

This proves the sharp bound. Lean checks the four integer inequalities. Lean also checks the passage to weighted groups and the uniqueness of predecessor neighbors. Lean verifies that an optimal arrow assignment has at most one exceptional source per class. The remaining passage from that assignment to the five allowed local actions, including the singleton splitting argument, is written above.

## Consequence on 3k vertices

Start with cyclic classes of sizes k−1,k,k, naming the deficient class A. Any admissible link on these old vertices can be extended to a link on a balanced old core by adding one A vertex adjacent only to every vertex of its successor B. This adds k link edges. Every link triangle through that added vertex uses two B vertices and one A vertex, which is an allowed triangle. Hence the original link had at most B(k)−k edges. Assigning the new hypergraph vertex to A attains this bound.

Now fix any balanced cyclic family C on 3k vertices, any tetrahedron-free family H, and any vertex x. Suppose every edge of H outside C contains x. Put M equal to the set of missing cyclic triples avoiding x. In the link of x, any triangle supported on an old cyclic triple must belong to M, by tetrahedron-freeness of H. Remove one link edge from each such triangle, taking the union of the removed edges. This costs at most |M| edges and makes the link admissible relative to the complete cyclic core on the other 3k−1 vertices. The preceding bound gives at most B(k)−k+|M| triples through x. The number avoiding x has fallen by exactly |M| from the cyclic count. Therefore |H| ≤ |C|.

More generally, remove the edges of H outside C that avoid x and apply the preceding argument. For every x,

    |C ∖ H| ≥ number of edges in H ∖ C containing x.

Thus any strict improvement requires new triples with no common vertex. This result allows arbitrary deletions from C. The same missing-triple argument applies when the old core has three classes of size k and the total order is 3k+1.

## Checking

From the pinned formal-conjectures environment run `lake env lean /path/to/CyclicLinkBound.lean`. The finite-pattern theorem uses propext; the four arithmetic theorems report at most propext, Classical.choice, and Quot.sound.
