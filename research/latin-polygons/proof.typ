#set document(title:"An upper area bound for Latin polygons")
#set page(paper:"a4",margin:(x:20mm,y:18mm),numbering:"1")
#set text(size:10.6pt)
#set par(justify:true)
#align(center)[#text(size:17pt,weight:"bold")[An upper area bound for Latin polygons]]
#align(center)[A finite proof for the upper half of OEIS A288249 · November 2026]

*Theorem.* Let $P$ be a simple $n$-gon whose two coordinate lists are permutations of $0,dots,n-1$ and whose edge directions are pairwise distinct modulo $pi$. For every $n>=23$,
$ 2 "area"(P) <= 2 n^2-9(n-1). $
The 2017 polygon contest discussion identifies this number as the expected upper bound and gives examples attaining it. The proof below supplies an explicit finite classification independent of $n$. Constructing equality examples at every size remains a separate question.

*Pick's count.* Put $N=n-1$, $T=2n^2-9(n-1)$, and let $c$ be the number of occupied square corners. Write $E=sum_e (gcd(abs(Delta x_e),abs(Delta y_e))-1)$ and let $O$ count lattice points strictly inside the square and strictly outside the closed polygon. The boundary of the polygon has $n+E$ lattice points. Exactly $4-c$ of these lie on the boundary of the square, because each side contains a unique vertex and every edge is nonaxial. The polygon interior therefore contains $(N-1)^2-O-(n+E-4+c)$ lattice points. Pick's theorem gives
$ 2 "area"(P)=T+5-D, quad D=2c+E+2O. $
Suppose for contradiction that $D<=4$. Then $O<=2$.

*Four forced edges.* In the leftmost column let the vertex be $(0,t)$. Reflect vertically so that $t<=N/2$. At $x=1$ the closed polygon meets the line in the interval between the two edges incident to $(0,t)$, possibly together with the isolated vertex in column 1. This follows by slicing at $0<x<1$, where those are the only intersected edges, and taking the limit. If neither neighbor were in column 1, both intersections at $x=1$ would have height at most $(N+t)/2<=3N/4$. At least $N-2-floor(3N/4)>2$ open-square lattice points on that line would be outside. Thus one neighbor is $(1,s)$, and the other has column $k>=2$. Its intersection height $w$ satisfies $t/2<=w<=3N/4$. Since at most two integer heights can be outside the interval, $s>=N-3$ and $w<=3$, hence $t<=6$. In fact the missing upper heights give $N-s<=3$ directly. Applying the same argument to the other three sides gives four distinct long edges, called rails here. Each connects a coordinate level 0 with level 1 as measured normally from its side. Its endpoint on the side is within 6 of one corner, and its other endpoint within 3 of the opposite corner.

*The finite data.* Number the corners southwest, southeast, northeast, northwest. At each corner reflect coordinates so they measure distances inward. The vertical rail ends at $(a,b)$ and the horizontal rail at $(c',d)$, with $a,d in {0,1}$. Either the points coincide, giving $(a,d)$, or $b,c'>=2$ by coordinate uniqueness. Here $b<=6$ for $a=0$ and $b<=3$ for $a=1$, and similarly $c'<=6$ for $d=0$ and $c'<=3$ for $d=1$. The two normal offsets of each rail are complementary. There are just four binary choices. The four-rail cycle with all ends shared is impossible for $n>4$. Discard any repeated coordinate belonging to distinct vertices, and any pair of parallel opposite rails.

At a corner let $(u,v)$ be the first free column and row offsets at least 2, excluding all the rail endpoints on the corresponding sides. Each is at most 4, and every remaining vertex has both local coordinates at least $(u,v)$ componentwise. Define a nonnegative local charge as follows. A shared square corner costs 2 and other shared ends cost 0. At a split corner consider the three points
$ A=(a,b), quad F=(u,v), quad C=(c',d). $
For each ordered pair among them with increasing first and decreasing second coordinate, keep the line if all three points lie on or to its left. Every vertex lies on or to the left of every retained line. This holds for ordinary vertices by the coordinatewise lower bound and the negative slope. For the other three corners, one coordinate is at least $N-6>=16$. Both axis intercepts of a retained line are at most 12, since it supports $A,C$, their normal offsets are at most 1, and its absolute slope and reciprocal are each at most 6.

Examine the integer box $1<=x<=c'$, $1<=y<=b$. Charge 2 for a point strictly on the wrong side of any retained line. Charge 1 for a point on a retained line, on the permitted side of all lines, that is neither endpoint and satisfies $x<u$ or $y<v$. A point of the latter kind cannot be a vertex or an interior point, so it contributes at least 1 through $E$ or $2O$. The four boxes are disjoint. Their total charge $K$ is a lower bound for $D$.

*The remaining triangle.* For every split corner compute
$ delta=det(C-A,F-A). $
The following table is obtained by the accompanying self-contained integer enumeration. It includes all $251842$ oriented frames before filtering. The last column is the least $delta$ over all split corners and all retained frames at that charge.

#align(center)[#table(columns:3,align:center,inset:(x:11pt,y:3pt),[Charge $K$],[Number of frames],[Smallest $delta$],[0],[0],[—],[1],[4],[8],[2],[24],[5],[3],[40],[3],[4],[140],[3])]

In every remaining case $delta>0$. Thus every ordinary vertex lies strictly above every split-corner chord $A C$, since its determinant increases with either coordinate. Joining the split-corner chords and the four rails gives the convex hull $H$ of the frame, and all ordinary vertices lie strictly inside it. For clarity, the rails themselves support all other points: on the side near the square boundary their open unit strip contains no other vertex, and beyond their endpoints the other corner points satisfy the same supporting inequality. For instance a left rail from $(0,t)$ to $(1,s)$ requires $y<=t+(s-t)x$ on the inside, which holds for $x>=2$ since $2s-t>=2N-12>=N$. The same estimate with reflections covers all four sides. The chords support the far corners by the intercept bound above. Thus all frame endpoints are vertices of $H$ and its boundary has the specified cyclic order.

Let $h$ be their number. Pick's count applied to $H$ gives $2 "area"(H)=T+5-D_H+(n-h)$, where $D_H$ uses its own exterior and boundary counts and $E_H$ subtracts $h$. The same local charging gives $D_H>=K$. A simple polygon visits its convex-hull vertices in cyclic order, since paths joining alternating boundary points in a disk must meet. Its $n-h$ interior vertices lie in chains between consecutive hull vertices. Each nonempty chain with $m$ intermediate vertices cuts off a pocket triangulable into $m$ positive-area lattice triangles. At least one such pocket exists since $n>8$. Its base must be a split-corner chord because all rails are polygon edges. The triangle on this base has doubled area at least $delta$, as its third vertex is an ordinary vertex. All remaining triangles have doubled area at least 1. Consequently
$ 2 "area"(P)<=T+5-K-(min delta-1)<=T $
by the table. This contradicts $D<=4$ and proves the theorem.

#text(size:9pt)[Sources: #link("https://oeis.org/A288249")[OEIS A288249], #link("https://dxdy.ru/topic113868-60.html")[2017 contest discussion], and #link("https://dxdy.ru/topic113868-75.html")[Tom Sirgedas's frame constructions]. The finite checker uses only determinants and enumeration of bounded integer tuples.]
