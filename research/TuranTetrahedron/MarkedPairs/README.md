# Additions supported on marked pairs

Let C be the cyclic triple system on three equal colour classes. A cyclic triple is rainbow, or has two vertices of one colour and one of its successor. Mark r vertices in each class, with at least r unmarked vertices per class. In any tetrahedron-free family H, the number of added triples with two marks of distinct colours and one unmarked vertex is at most the number of missing cyclic triples. Other triples of H may be arbitrary. In particular, a modification consisting only of additions of this form and arbitrary deletions cannot increase the size of C. With one mark per class, this rules out improvements for which every addition contains at least two vertices of a fixed rainbow triple.

## Disjoint witnesses

Use the same labels for the marked vertices in each class. Identify the unmarked labels with a finite cyclic group U and fix an injection e from the marked labels into U. A noncyclic addition of the indicated kind has the form (i,a), (i+1,b), (i+1,z), with marked labels a,b and unmarked label z. Complete the four-set by the unmarked vertex of colour i+2 with label e(a)+e(b)+z. All three other faces are cyclic. At least one is missing from H.

The colours and mark statuses on a face determine the starting colour i and which of the four positions was omitted. The remaining labels recover the full four-set. If one original label is missing, subtract the two known summands from the fourth label and use injectivity of e for a marked label. Consequently no missing face can pay for two distinct additions. The Lean proof allows any additive commutative group of unmarked labels. [Formal proof](./MarkedPairs.lean)

## Monochromatic additions

Let S be one class and T its successor. Let M count the triples of H inside S and D count the missing triples with a pair in S and a singleton in T. Then

    |T| M ≤ (|S|−2) D.

For each y in T, every present triple in S contains a pair whose extension by y is missing, since otherwise those four vertices form a tetrahedron. A missing pair in S can be contained in at most |S|−2 triples in S. Summing over y gives the inequality. The proof works for arbitrary disjoint S and T. For equal class size k ≥ 3, summing the three inequalities shows that monochromatic additions alone cannot pay for the forward cyclic triples they remove. [Formal proof](./Monochrome.lean)

## Keeping every rainbow triple

Take three classes of size k. In a tetrahedron-free family containing every rainbow triple, a fixed pair in one class can have neighbours in at most one other class. Two neighbours of different outside colours would form a tetrahedron together with the pair. Consequently there are at most k³ + 3k·choose(k,2) nonmonochromatic triples, with equality in the cyclic construction. For incomplete rainbow coverage, the sum over pairs of the product of their two outside link sizes is at most (k−1) times the number of missing rainbow triples. [Mixed links](./MixedDeficit.lean) and [counting proof](./RainbowCore.lean)

Write d for the number of missing two-colour triples relative to the capacity 3k·choose(k,2). Assign each same-colour pair its unique outside target colour, choosing either other colour if the link is empty. Each pair has k possible slots in that target. If d < k−1, all present two-colour triples follow one global cycle. To see this, call a vertex clean if no missing slot targets it. Select two clean vertices from each class. Their three pairs cannot point reciprocally, since that would give all four faces of a tetrahedron. Hence they form a cycle, and every pair of clean vertices follows it by comparison with the selected pairs. If a pair reverses the cycle toward a class with g clean vertices, fix a clean pivot there. Each of the g−1 other clean vertices forms a pair with the pivot that points back. Each such pair requires a distinct missing slot targeting the original class. The k−g unclean vertices of the target class require additional slots. This would give at least k−1 missing slots. [Abstract counting lemma](./OrientationStability.lean) and [application to triple systems](./RainbowOrientation.lean)

Combining the orientation theorem with the monochromatic inequality above gives the ordinary cyclic upper bound for the whole family when d < k−1. Indeed, in the forced orientation the missing forward triples number d. Summing the three class inequalities gives k times the monochromatic count at most (k−2)d. This last combination is a deduction from the linked Lean theorems. The case with more missing slots and arbitrary monochromatic triples remains open here.

The orientation threshold is sharp for k ≥ 2. In the cyclic construction, choose a pair in class A, delete all k of its triples into the successor B, and extend it instead to just one vertex of the predecessor C. A tetrahedron containing the new triple would require a fourth vertex. A fourth vertex in A needs a monochromatic face, one in B needs the deleted extension of the pair, and one in C needs a second reversed extension. Thus the example has d = k−1 and uses both directions.

## Allowing missing rainbow triples

Let r count the missing rainbow triples and take a pair in A with b neighbours in B and c in C. Every one of the bc choices of outside neighbours requires a missing rainbow triple through one of the endpoints of the pair. Its vertices in B and C recover the choice, so bc ≤ r. If both links are nonempty, this gives b+c ≤ r+1. In particular, any pair with more than r+1 outside neighbours has just one outside target colour. If both outside classes have size at most k and r < k, every pair has at most k outside neighbours, even a pair using both target colours. [Lean proof](./RainbowLoss.lean)

For three classes of size k and r < k it follows by summing the pair bounds that there are at most k³ − r + 3k·choose(k,2) nonmonochromatic triples. The threshold r = k is sharp for the individual pair bound when k ≥ 2. Start with the rainbow triples, choose distinct a,b in A and y in B, and delete the k rainbow triples through a and y. Add the triple aby and the k triples abz with z in C. The only possible tetrahedron would use both a and b and two of their outside neighbours. Two neighbours in C lack a required face, and the choice of y and z lacks ayz. The pair ab now has k+1 outside neighbours.
