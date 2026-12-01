# Additions supported on marked pairs

Let C be the cyclic triple system on three equal colour classes. A cyclic triple is rainbow, or has two vertices of one colour and one of its successor. Mark r vertices in each class, with at least r unmarked vertices per class. In any tetrahedron-free family H, the number of added triples with two marks of distinct colours and one unmarked vertex is at most the number of missing cyclic triples. Other triples of H may be arbitrary. In particular, a modification consisting only of additions of this form and arbitrary deletions cannot increase the size of C. With one mark per class, this rules out improvements for which every addition contains at least two vertices of a fixed rainbow triple.

## Disjoint witnesses

Use the same labels for the marked vertices in each class. Identify the unmarked labels with a finite cyclic group U and fix an injection e from the marked labels into U. A noncyclic addition of the indicated kind has the form (i,a), (i+1,b), (i+1,z), with marked labels a,b and unmarked label z. Complete the four-set by the unmarked vertex of colour i+2 with label e(a)+e(b)+z. All three other faces are cyclic. At least one is missing from H.

The colours and mark statuses on a face determine the starting colour i and which of the four positions was omitted. The remaining labels recover the full four-set. If one original label is missing, subtract the two known summands from the fourth label and use injectivity of e for a marked label. Consequently no missing face can pay for two distinct additions. The Lean proof allows any additive commutative group of unmarked labels. [Formal proof](./MarkedPairs.lean)

## Monochromatic additions

Let S be one class and T its successor. Let M count the triples of H inside S and D count the missing triples with a pair in S and a singleton in T. Then

    |T| M ≤ (|S|−2) D.

For each y in T, every present triple in S contains a pair whose extension by y is missing, since otherwise those four vertices form a tetrahedron. A missing pair in S can be contained in at most |S|−2 triples in S. Summing over y gives the inequality. The proof works for arbitrary disjoint S and T. For equal class size k ≥ 3, summing the three inequalities shows that monochromatic additions alone cannot pay for the forward cyclic triples they remove. [Formal proof](./Monochrome.lean)
