#set page(margin: (x: 22mm,y: 19mm))
#set text(size: 10.5pt)
#set par(justify: true)
#align(center)[#text(size: 16pt,weight: "bold")[Four-letter realizations of word-pair correlation matrices]]
#align(center)[30 November 2026 · Paul Leopardi’s conjecture, OEIS A152139]
#v(4pt)
For every word length $1<=m<=32$ and every alphabet size $q>=4$, the same ordered correlation matrices occur as for $q=4$. At length 32 there are 50,009,390 ordered matrices and 13,044,446 symmetry classes. We prove this finite result by exhaustive generation of equality systems with explicit four-letter representatives. For arbitrary lengths we give a reduction to positivity of an integer recursion and settle the case where both cross-correlations are empty using the binary autocorrelation theorem.

*Closure and completeness.* Take two rows of $m$ positions. A shift $s=(A,B,i)$ asserts that $A_(i+j)=B_j$ for $0<=j<m-i$, using indices from zero. A set $R$ of shifts generates an equivalence relation on positions. Write $C(R)$ for the shifts all of whose comparisons are equal under that relation. This is a closure operator. Every actual overlap system is closed. Conversely assign a fresh letter to each equivalence class to realize a closed system. Discard systems identifying the two entire words.

The accompanying generator suppresses the two obligatory diagonal full matches, and separately rejects equal words, which excludes both full cross-matches. Order the remaining $4(m-1)$ shifts. Start at the closure of the empty set. From a closed node $F$ at which the next index is $h$, try each absent $i>=h$. Form $G=C(F union {i})$, rejecting equal words. Recurse from $G$ with next index $i+1$ exactly when $G$ adds no feature below $i$. For a target closed set $T$ containing $F$, take the least index in $T without F$. Closure stays inside $T$, so this child passes the test. Conversely, a child with a larger index cannot acquire that least missing feature in any descendant. Thus every admissible closed set is visited exactly once.

Reversing both words transposes the matrix, and exchanging the words exchanges both its rows and its columns. Together these independently swap the two diagonal entries and the two off-diagonal entries. For one representative of each orbit, the generator colors each position class with one of four letters and checks every shift of the actual two words. The search uses a fixed pseudorandom stream and aborts on failure. Only explicit, verified witnesses enter the count, so the choice of search strategy has no bearing on the certificate. The word pair supplies the other orbit members by symmetry.

*Independent check.* A second program reads a binary file of witnesses, recomputes each matrix directly, and rejects duplicates. It checks that the empty proper-overlap system is present. From every witnessed system it imposes every individually absent shift and requires the resulting closure to give equal words or another witnessed system. Iterating single extensions reaches every admissible closed system, proving completeness independently of the generator’s search order. This second audit was run for every $m<=23$. The generator itself checked all $m<=32$. The first twelve orbit counts agree with #link("https://oeis.org/A152959")[OEIS A152959].

#align(center)[#table(columns: 4, align: right, inset: 3.5pt,
[*Length*],[*Classes*],[*Length*],[*Classes*],
[13],[21,307],[23],[1,041,432],
[14],[35,370],[24],[1,434,363],
[15],[54,821],[25],[1,911,472],
[16],[82,518],[26],[2,624,989],
[17],[122,943],[27],[3,462,847],
[18],[185,600],[28],[4,579,661],
[19],[264,125],[29],[5,964,681],
[20],[383,378],[30],[7,892,378],
[21],[537,941],[31],[10,032,862],
[22],[762,278],[32],[13,044,446])]
#pagebreak()
*An integer criterion for all lengths.* Let $c(R)$ count position classes after imposing $R$. If the list $L$ contains shifts that must fail, define
$ W_q(R,[]) = q^(c(R)), quad
W_q(R,s::L)=W_q(R,L)-W_q(R union {s},L). $
The base count chooses a letter for each equivalence class independently. The subtraction removes precisely the assignments satisfying $s$. Thus $W_q$ counts assignments obeying every required equality and avoiding every listed shift. For closed $R$ giving distinct words the conjecture follows if $W_4(R,L)>0$ for the list of all absent shifts. If neither cross-correlation has any match, realize each autocorrelation using a binary word by the Guibas–Odlyzko theorem, using two disjoint binary alphabets. The other cases reduce to the displayed integer inequality. The Lean companion formally proves the counting identity, connects it to the definition of the correlation matrix, and derives the original conjecture from the single-word binary theorem and positivity on the remaining systems. Reference: L. J. Guibas and A. M. Odlyzko, #link("https://doi.org/10.1016/0097-3165(81)90005-4")[String overlaps, pattern matching, and nontransitive games] (1981).

*An all-length alphabet bound.* For each absent proper shift choose one pair of unequal letters whose comparison witnesses its failure. Include one witness to distinguish the complete words. Place an edge between the two original letters in each chosen pair. This graph has at most $4m-3$ edges. A proper coloring preserves every chosen mismatch and every originally true match. If the chromatic number is $k$, a vertex-minimal $k$-chromatic subgraph has minimum degree at least $k-1$ and at least $k$ vertices. Thus $binom(k,2)<=4m-3$. Every matrix has a realization using at most $floor((1+sqrt(32m-23))/2)$ letters.

*Why a global merger cannot prove four suffice.* For any alphabet of $q>=2$ letters, list its $t=binom(q,2)$ unordered pairs $(a_i,b_i)$. Start with two empty words $U_0,V_0$. Put
$ U_i=V_(i-1) a_i U_(i-1), quad V_i=V_(i-1) b_i U_(i-1). $
They differ only at their centers and have length $2^i-1$. The final word $U_t$ has suffix $U_i$ and $V_t$ has prefix $V_i$ for each $i$. Hence identifying $a_i$ and $b_i$ creates a new positive cross-match of that length. Every global letter map preserving this correlation must be injective, for arbitrarily large $q$. The conjecture allows newly chosen representatives in which distinct occurrences of an original letter can receive different colors. The equivalent positivity condition remains open for arbitrary lengths.
