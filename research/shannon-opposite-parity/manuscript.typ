#set page(margin: (x: 20mm, y: 17mm))
#set text(size: 10.7pt)
#set par(justify: true)
#align(center)[#text(size:16pt,weight:"bold")[Even coverage in Shannon’s opposite-parity sequence]]
#align(center)[30 November 2026]

Scott R. Shannon’s sequence starts with $1,2,3$. After a term $x$, find the most recent term $t$ of the opposite parity. Append the least unused positive integer that shares a factor greater than one with $t$. Shannon conjectured in 2024 that the sequence is a permutation of the positive integers. An earlier formal submission by fundedkaizen split the claim into even and odd coverage. We prove the entire even part with an explicit upper bound on the position of each even number, characterize the odd part by pure prime powers, and give a local sufficient test using doubled powers. #link("https://oeis.org/A373623")[OEIS A373623] · #link("https://github.com/lefttosolve2/open-math-agents/pull/111362")[Earlier reduction].

*Every positive even integer appears.* At each step both the last term and the opposite-parity target exceed one. Initially they are 3 and 2. Any newly chosen term shares a nontrivial factor with the target and thus exceeds one. On a switch of parity the old last term becomes the target, and otherwise the target stays fixed. There are infinitely many positive multiples of any target, so the greedy rule always has an unused candidate. Its values are distinct and therefore eventually exceed any fixed bound.

Both parities recur arbitrarily late. Otherwise, from some index onwards the sequence would have constant parity and use a fixed target $t$ of the other parity. Take an odd multiple of $t$ larger than the entire initial history up to that index. It has the opposite parity to every later term, so it remains available forever. The greedy rule would bound all later terms by this fixed integer, a contradiction. In particular the target is even infinitely often. Any missing even number $m$ would be eligible at every one of those steps, bounding the next term by $m$ infinitely often. This proves the assertion. In particular the lower asymptotic density of the image is at least $1/2$.

*Exactly what remains for surjectivity.* A prime $p$ that divides the active target arbitrarily late forces every positive multiple of $p$ into the sequence, by the same bounded-candidate argument. Every time the rule chooses a pure power $p^j$, its target is divisible by $p$. Consequently the full permutation conjecture holds if and only if, for every odd prime $p$, unbounded powers of $p$ appear. For sufficiency take any integer $m>1$, choose a prime divisor, and apply even coverage or the preceding argument. Necessity follows immediately from surjectivity.

*An obstruction visible among even terms.* Fix an odd prime $p$. We already know that every $2p^j$ occurs. If this term follows an even entry, the target used to select it was odd and had to be divisible by $p$ for $j>=1$. If the term precedes an odd entry, it itself becomes the most recent even target immediately after that odd entry. Thus either neighbor pattern activates $p$. If the conjecture fails, some odd prime $p$ must therefore have the following property: for every sufficiently large $j$, the entry $2p^j$ is preceded by an odd number and followed by an even number. In words, each such doubled power begins a run of at least two even terms.

*First appearances.* Every prime occurs as a factor because $2p$ occurs. If $p>3$ is new to the entire preceding history, choose a prime $q$ shared by its first multiple $x$ and the target. The target is in the history, so $q!=p$. We have $q p divides x$. The candidate $q p$ is unused and eligible, forcing $x=q p$. Further, every $q r$ with $1<=r<p$ must already have appeared, since it would otherwise be a smaller candidate. In particular $q$ has appeared as a term in its own right.

#pagebreak()
*How long can an even number be missing?* For each positive even $m$, some $n$ satisfies
$ a(n)=m, quad n <= (m+2)(floor(log_2(m+2))+3). $
In particular, every positive even number appears within $O(m log m)$ terms.

Consider a prefix of length at least three missing $m$. Write $O$ for its set of odd entries and $h$ for their number. Each odd entry starting from the third position, except possibly the last entry of the prefix, has a distinct successor of value at most $m$: the target is then even, so $m$ is eligible. Allowing for the initial 1 and the last entry gives $h <= m+2$.

Consider now an even entry $x>m$. It cannot follow an odd entry. Its predecessor was even, so the target used to select $x$ was odd. Write $x=2^(b+1)s$ with $s$ odd. Some odd prime $q$ divides both $x$ and the target, and hence divides $s$. Each of the $2^b$ odd integers
$ s, 3s, 5s, dots, (2^(b+1)-1)s $
would have been a smaller eligible candidate. All were already used. Thus $s in O$ and $2^b<=h$. Every even entry above $m$ is determined by its odd part $s$ and one exponent $b$ between zero and $floor(log_2 h)$. The initial even entry 2 is covered by $2<=m$.

The prefix is therefore contained in the union of $O$, the integers from zero through $m$, and at most $h(1+floor(log_2 h))$ even numbers from the preceding construction. Since entries are distinct, its length is at most
$ (m+1)+h+h(1+floor(log_2 h)) < (m+2)(floor(log_2(m+2))+3). $
A prefix whose length equals the integer on the right must already contain $m$.

*Verification.* The Lean companion checks the even-coverage theorem, the explicit index bound, both prime-power criteria, and the first-appearance theorem against the registered definition. The independent enumerator matched all 10,000 published terms. After one million terms the least missing positive integer was 127,579. This last figure describes a finite prefix. The general odd-coverage question remains open.
