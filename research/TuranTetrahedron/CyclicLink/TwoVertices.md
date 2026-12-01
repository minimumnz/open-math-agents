# Two added vertices on the same balanced core

Let the old core be the complete cyclic family C on classes A,B,C of size k, and let x,y be two new vertices. Two arbitrary links covered by the pattern-I constructions below cannot beat the balanced cyclic count on 3k+2 vertices. The two covering templates may have unrelated selected groups, different cyclic rotations, and suboptimal sizes. Arbitrary deletions from both links and from the old core are allowed. This is a restricted two-vertex result; the remaining link patterns are unresolved.

## Exact reduction for arbitrary links

Write L₁,L₂ for the graphs of triples containing exactly one of x,y. A pair ij in L₁ gives the triple xij, and likewise for L₂ and y. Let P consist of the old vertices v for which xyv is present. The only tetrahedra containing both x and y would come from a pair in the common graph I=L₁∩L₂ with both endpoints in P. Hence P must be independent in I, and its greatest possible size is α(I).

Even if old cyclic triples may be deleted, the exact best edge count for *fixed* L₁,L₂ is

    |C| − |U| + |L₁| + |L₂| + α(L₁∩L₂),

where U consists of the old cyclic triples that are triangles of at least one link. Every member of U must be deleted to avoid a tetrahedron with exactly one new vertex. Keeping C∖U and choosing a maximum independent P attains the count: the old family is tetrahedron-free, and the preceding checks exhaust the possibilities for a tetrahedron involving new vertices.

For admissible links U is empty. Write B=2k²+k(k−1)/2 for the sharp single-link bound. The cyclic target at order 3k+2 exceeds |C| by 2B+2k. Thus admissible links can improve that count only if their common graph has independence number greater than 2k plus the sum of their two link deficits. Below, disjoint common edges certify the required bound.

## The template class

Use the color order of the arrows in the [one-vertex construction](./Equality.md). Pick arbitrary subsets A₀⊆A and B₀⊆B of sizes a,b, allowing empty sets. Inside A include all pairs except those contained in A₀; inside B do the same for B₀. Inside C include no pairs. Across the classes include exactly

    B × C,   C × A₀,   (A ∖ A₀) × B₀.

This graph is admissible. The count from the one-vertex construction gives twice its deficit from B as (k−a−b)(k−a−b+1). Consequently its deficit is at least r=max(0,k−a−b). This also holds if a+b>k. All cyclic rotations are allowed.

## A matching common to two templates

If the two templates have the same full cross-pair, their common graph has a matching of size k. Otherwise, exchanging templates and cyclically renaming the classes if necessary, write their full cross-pairs as B×C and C×A. The first uses A₀,B₀ as above. In the second let the selected subsets of B and C be B₁,C₁ with sizes d,e. Its other cross edges are A×B₁ and (B∖B₁)×C₁. Put s=max(0,k−d−e).

Use u=min(k−d,e) disjoint edges from (B∖B₁)×C₁. Use v=min(a,k−u) more from A₀ to unused members of C. Finally use w=min(k−a,|B₀∩B₁|) from A∖A₀ to B₀∩B₁. The three matchings use disjoint vertices and all their edges belong to both templates. Their total m satisfies m+r+s≥k. Indeed u≥k−d−s, u+v=min(k,u+a), and |B₀∩B₁|≥b+d−k≥d−a−r. If u+v<k the outstanding demand is at most d−a+s, while w≥max(0,d−a−r).

Each common matching edge costs at least one endpoint of P unless that edge is deleted from at least one template. If the links delete h₁,h₂ pairs from the templates, then |P|+m≤3k+h₁+h₂. The link sizes are at most B−r−h₁ and B−s−h₂. Adding and using m+r+s≥k gives

    |L₁| + |L₂| + |P| ≤ 2B + 2k.

The bound is attained by the balanced cyclic construction: place the two new vertices in distinct classes. The two usual cyclic links are instances of the templates, and their common cross-pair has an independent set of size 2k. The [Lean file](./TwoLinks.lean) verifies the deficit estimate, matching-size arithmetic, and final counting implication. The matching construction and exact graph reduction are written proofs.

As a check, the [small-case program](./check_two.py) computes α by testing vertex subsets directly. At k=3 it checked all 16,290 unordered pairs of distinct labelled templates or repeated templates, and the maximum number of added triples was 48.
