# First-occurrence bounds in the greedy hexagonal spiral

Scott R. Shannon's A397826 spiral starts with 2. At every later cell it places the smallest unused integer greater than 2 that is coprime to all earlier adjacent labels. The index $i$ below starts at zero. The prime-support closure property and the qualitative occurrence of every prime power were previously published by Brean0. [OEIS A397826](https://oeis.org/A397826) · [Earlier checked proofs](https://github.com/lefttosolve2/open-math-agents/pull/148490#issuecomment-7275054085)

## Prime powers occur by an explicit index

If $p$ is prime and $e>0$, then $M=p^e$ appears at an index at most

$$
(M-2)+6(p^{e-1}-1).
$$

For $M=2$, use index zero. For $M>2$, suppose a prefix omits $M$. Prime-support closure says that any multiple of $p$ in the prefix is below $M$. Indeed, an occurrence of any larger multiple would force $M$ to have occurred by then. Injectivity of labels gives at most $p^{e-1}-1$ such multiples. Each can block at most six cells. At most $M-2$ indices carry labels below $M$. A prefix with one more index than the sum of those two bounds has an index with label greater than $M$ and no earlier adjacent multiple of $p$. The still-unused $M$ would have been eligible there, contradicting minimality.

The companion Lean file proves that the declared walk visits every axial cell exactly once. Ring $h$ starts at index $1+3(h-1)h$ at $(h,1-h)$, and its six half-open sides partition the shell $\max(|x|,|y|,|x+y|)=h$. This verifies the geometry used in the count.

## Mixed powers with one fixed prime

Fix a prime $p$ and positive integers $a,c$. Let $E(X)$ count the primes $q\le X$ for which $p^a q^c$ never appears. Then

$$
E(X)=O_{p,a,c}(\log\log X).
$$

There are at most $3c$ such primes in $(X/2,X]$ for all sufficiently large $X$.

An unused prime cannot divide any earlier label, since prime-support closure would have forced it to appear. Thus the label at index $i$ is at most the $(i+1)$-st prime, which is $O((i+1)\log(i+2))$. One elementary bound comes from $2^n\le\binom{2n}{n}\le(2n)^{\pi(2n)}$. The first inequality follows from the product formula. The second follows since each prime-power part in the binomial coefficient is at most $2n$, by the factorial valuation formula. Taking $n=\lceil K j\log j\rceil$ with $K>1/\log 2$ yields $\pi(2n)\ge j$ for all large $j$.

Choose the least power $M=p^e\ge p^a X^c$. It is below $p^{a+1}X^c$ and occurs at an index $i=O(M)$ by the first bound. Every earlier neighbor of this cell is already coprime to $p$. If none of those labels were divisible by a particular $q\le X$, then $p^a q^c$ would either have occurred already or be eligible at $i$. In the latter case the label must be selected by $i$ because its value is at most $M$. Therefore every exceptional prime through $X$ divides the same product $D$ of earlier neighbor labels, and their product divides $D$.

There are at most three earlier neighbors. A noncorner has two inward neighbors and at most one earlier same-ring neighbor. A corner has one inward neighbor and at most two same-ring neighbors. The ring visits the same-ring cycle in order and its final cell is a corner, so its closing edge respects both bounds. As all the labels in $D$ are $O(M\log(M+1))$, this gives $D=O_{p,a,c}(X^{3c}(1+\log X)^3)$. A product of $3c+1$ distinct primes exceeding $X/2$ surpasses this bound for large $X$.

For the total count, list the exceptional primes as $q_1<q_2<\dots$, and let $S_r=\sum_{j\le r}\log q_j$. For any fixed $K>3c$, the bound on $D$ with $X=q_r$ gives $S_r\le K\log q_r$ eventually. Hence $S_{r-1}=S_r-\log q_r\le(1-1/K)S_r$. If the list is infinite, its logarithmic sums grow at least geometrically in $r$, while $S_{E(X)}\le K\log X$ for large $X$. The same count bound holds for a finite list.

## Varying both exponents

For a fixed $p$, let $H_p(q)$ be the least missing mixed power $p^a q^c$ with $a,c>0$, or infinity if all occur. Choosing a single $M=p^e\ge T$ in the same argument gives the simultaneous estimate

$$
\prod_{\substack{q\ {\rm prime}\\H_p(q)\le T}}q
\ \le\
\bigl(64pT(1+\lfloor\log_2(8pT)\rfloor)\bigr)^3.
$$

The exponents witnessing an exception can vary with $q$. The Lean theorem checks this inequality for any finite collection of exceptional primes. Every $q$ being counted is at most $T$, so the complete set through $T$ is finite.

For any fixed $D>1$, only $O_{p,D}(\log\log X)$ primes $q\le X$ have $H_p(q)\le q^D$. Apply the product estimate at $T=q_r^D$ for the $r$-th such prime and use the same geometric recurrence for the logarithmic sums, now with $K>3D$.

More generally, if $f(q)\ge0$ and $f(q)=o(q)$, then for a density-one set of primes $q$, every mixed power at most $\exp(f(q))$ occurs. Apply the product estimate with $T=\max(2,\lceil\exp(\max_{q\le X} f(q))\rceil)$. The logarithm of this threshold is $o(X)$. Each exceptional prime above $\sqrt X$ contributes at least $\tfrac12\log X$ to the log of the product, so there are $o(X/\log X)$ such exceptions. The smaller primes contribute at most $\sqrt X$ to the count. The central-binomial inequality above gives $\pi(X)\gg X/\log X$. For example, for every fixed $0<\gamma<1$, almost every prime $q$ admits **all** exponent pairs $1\le a,c\le q^\gamma$ by taking $f(q)=q^\gamma(\log p+\log q)$.



## Maximum number of distinct prime factors

Write $K(N)=\max_{0\le i<N}\omega(b(i))$, where $\omega$ counts distinct prime divisors. Then

$$
K(N)\sim\frac{\log N}{\log\log N}.
$$

For the lower bound, take $M=2^E$, which occurs by index $i_0\le4M-8$. Every label at an index at most $i_0$ is at most $2^{2E+9}$ by the quadratic label bound. The product of a current label and its at most three earlier neighbor labels is at most $2^{36+8E}$. At most $36+8E$ distinct primes can divide this product, since the product of those distinct primes is a divisor and each prime is at least 2.

Let $L=37+8E$ and $t=1+\lceil\log_2 p_L\rceil$, where $p_L$ is the $L$-th prime. At each step choose a prime $q$ from the first $L$ primes outside the support of the current label and its earlier neighbor labels. Starting from the occurrence of $2^E$, construct labels

$$
B_r=2^{E-rt}\prod_{s=1}^r q_s,
\qquad 0\le r\le\left\lfloor\frac{E-1}{t}\right\rfloor.
$$

At a step the new target is $B_rq/2^t$, strictly smaller than $B_r$. It retains a factor of 2. Every old prime in the target already divides the current label and hence avoids its earlier neighbors. The newly added prime avoids those neighbors by choice. If the target were still unused, it would be a smaller eligible label. It therefore occurs strictly earlier, within the same prefix. This also keeps all the chosen primes distinct.

The last target has $\lceil E/t\rceil$ prime factors. With $E=\lfloor\log_2(N/4)\rfloor$ its witness index is less than $N$. The elementary prime estimate $p_j=O(j\log(j+1))$, along with $p_j\ge j+1$, yields $t\sim\log_2 E$. Hence $K(N)\ge(1-o(1))\log N/\log\log N$. For an explicit lower bound with $E\ge4$, one may also take $t=12+2\lceil\log_2 E\rceil$, since $L\le18E$ and $p_L\le8L^2<2^t$.

For the upper bound, a label with $r$ distinct prime factors is at least $r!$, while all labels in the first $N$ positions are $O(N\log N)$. The inequality $\log(r!)\ge r\log r-r$ gives $r(\log r-1)\le\log N+O(\log\log N)$. Taking $r=(1+\epsilon)\log N/\log\log N$ for any fixed $\epsilon>0$ would eventually violate the bound. This proves the matching upper bound.

Lean verifies the finite construction for any sufficiently large pool of small primes, an explicit prefix witness for every prescribed factor count, and the factorial bound. The displayed asymptotic uses the elementary estimates above.



## A bounded-degree counterexample to full coverage

The factor-count asymptotic extends to greedy coprime labeling of any infinite graph of maximum degree $\Delta<\infty$ with a fixed enumeration and labels starting at 2. A prefix omitting $M=p^e$ contains at most $M/p-1$ multiples of $p$, each blocking at most $\Delta$ later cells, and at most $M-2$ smaller labels. Thus $M$ occurs by index $(M-2)+\Delta(M/p-1)$. The proof of the factor-count asymptotic then goes through with the prime pool adjusted for $\Delta$. The product of a current label and the at most $\Delta$ earlier neighbor labels still has only $O_\Delta(E)$ distinct prime divisors at indices through the first occurrence of $2^E$.

For full coverage, the shape of the graph matters. Take the vertices $n\ge2$ with $6\nmid n$, in increasing order. Vertex 2 is the root. Give residues 1, 3, 4, and 5 modulo 6 the parents $n-3,n-1,n-1,n-1$, respectively. For $n=6k+2$ with $k\ge1$, use parent $3k$ when $k$ is odd and $3(k+1)$ when $k$ is even. Each parent is earlier, divisible by 2 or 3, and coprime to its child. In the last case the parent is odd and the difference between $n$ and twice its parent is 2 or $-4$.

A residue-3 vertex has at most three children, a residue-4 vertex at most two, and a residue-2 vertex at most one. Repeated parent steps reach 2 because the vertex numbers decrease. A cycle would give its largest vertex two earlier neighbors, so this graph is a tree of maximum degree four. At vertex $n$, assume that all earlier greedy labels are their vertex numbers. Every smaller unused label is a multiple of 6, and the parent blocks it. The label $n$ itself is unused and coprime to its parent, so the greedy sequence is exactly the enumerated vertex numbers. It therefore omits every multiple of 6 even though all prime powers occur. The Lean companion **A397826TreeCounterexample.lean** verifies the exact indexed greedy sequence, the degree bound, and that the graph is a tree.



The Lean file checks the indexing bound, the local criterion for mixed powers, and an explicit upper bound on the product of exceptional primes. The logarithmic counting argument above uses those bounds and elementary estimates. Run **lake env lean A397826Quantitative.lean** from a project with Mathlib to check the file and audit its axioms.
