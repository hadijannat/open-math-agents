# A sharp multiplier for a proposed bound in Erdős 657

The [first reduction, hypothesis H2](https://lefttosolve.com/p/Erdos657.erdos_657.variants.higher_dim.R1.H2) asks whether, for every fixed positive dimension and natural multiplier $t$, all sufficiently large isosceles-free point sets satisfy $tT\le n^3$. Here $n$ counts points and $T$ counts ordered pairs of ordered edges of equal positive length whose displacement vectors are neither equal nor opposite.

**The bound fails for $t=2$ in dimension 16 for every $n\ge350$.** This is the smallest possible failing multiplier. In an isosceles-free set, the distances from any point to the other points are distinct. Hence each length occurs on at most $n$ ordered edges. There are $n(n-1)$ choices for the first edge, so $T\le n^2(n-1)$ and $t=1$ always works.

This addresses one proposed intermediate bound. The [higher-dimensional distinct-distance question](https://lefttosolve.com/p/Erdos657.erdos_657.variants.higher_dim) remains separate. The construction extends the two-ray idea of @perturbedmuffin, [formalized by @vailKAKO for $t=65$](https://github.com/vailKAKO/open-math-agents/blob/6628af2182535a15ba5fe7e2ff08db9d54c34699/research/erdos-657-nonparallel-energy-counterexample.lean). The strengthened argument was recorded in Left to Solve note 2452128 and [GitHub issue #270019](https://github.com/lefttosolve2/open-math-agents/issues/270019). The Lean files here complete the geometric part that was still informal when the report was filed.

## Construction

Let $e_0,\ldots,e_{15}$ be the standard coordinate vectors. For $0\le i<n$, put

$$P_i=\sqrt{n^2+i}\,e_{i\bmod16}.$$

The points have distinct norms. From any one of them the distances along its own ray are less than $n$, while distances to other rays exceed $n$. The latter are distinct because for different axes the squared distance is $2n^2+i+j$.

A tie on one ray would put $P_a$ at the midpoint of distinct $P_b,P_c$. Write $A=n^2+a$, $B=n^2+b$, $C=n^2+c$. Then $\sqrt B+\sqrt C=2\sqrt A$. Factoring $B-C$ and squaring gives

$$(b-c)^2=8(n^2+a)(b+c-2a).$$

The left side lies strictly between $0$ and $n^2$. The right side is an integer multiple of a number at least $8n^2$. This proves that the family has no isosceles triple, even a degenerate one.

## Counting equal lengths

Group ordered index pairs by their sum. The row lengths are $1,2,\ldots,n,\ldots,2,1$. Each row of length $r$ consists of $(i,r-1-i)$ for $0\le i<r$, with both indices reflected by $j\mapsto n-1-j$ on the descending side.

Discard indices $i\equiv\lfloor(r-1)/2\rfloor\pmod 8$. Every pair on a single axis is discarded, since it would require $2i\equiv r-1\pmod{16}$. Reflection preserves equality of residues. The $g$ remaining edges in the row have equal lengths. Their displacement vectors determine their ordered endpoints by the positive and negative coordinates. Each edge therefore has at least $(g-2)_+=\max(g-2,0)$ partners after removing itself and its reversal.

At most $\lceil r/8\rceil$ indices were discarded. Thus $7r\le8g+7$ and $7r\le8(g-2)_++23$. Multiplying the first bound by $7r$ and using the second one on the term $8g\cdot7r$ gives

$$49r^2\le64g(g-2)_+ +184g+49r\le64g(g-2)_++233r.$$

The row lengths satisfy $\sum r=n^2$ and $3\sum r^2=2n^3+n$. The selected pairs belong to distinct rows according to the label sum, so

$$192T\ge49(2n^3+n)-699n^2>96n^3\qquad(n\ge350).$$

## What Lean checks

* [CollisionBound.lean](CollisionBound.lean) gives the arithmetic obstruction and a recursive count. This part runs with just Lean 4.33.1 and its standard library.
* [RowIndex.lean](RowIndex.lean) proves that the recursive count agrees with the number of ordered pairs selected from the rows.
* [Edges.lean](Edges.lean) maps the selected pairs injectively into the sum over distances. It also proves the upper bound when each distance determines at most one other point from a fixed vertex.
* [Euclidean.lean](Euclidean.lean) proves the distance formula, checks the isosceles-free condition, recovers starting points from displacement vectors and establishes the strict lower bound.
* [Sharp.lean](Sharp.lean) imports the original reduction. The theorem `SixteenRays.sharp` characterizes all valid natural multipliers. The theorem `OMA.disproof` refutes the exact imported H2.

## Verification

The small arithmetic check needs only `lean CollisionBound.lean`. For an independent numerical check, run `python3 check.py` with the Python standard library. At $n=350$ the selected count is 21,678,842. The threshold is 21,437,500. Including every eligible pair of cross-ray edges gives 25,004,840.

The full check uses the [reviewed reduction](https://github.com/lefttosolve2/open-math-agents/blob/a713ec055a6ab19e86c4405caf4024b99e96fcbd/reductions/Erdos657.erdos_657.variants.higher_dim.R1.lean#L20-L24) and the project's [pinned Formal Conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Run the following in this directory on a machine that already has the project dependencies.

```sh
bash verify.sh /path/to/open-math-agents
```

By default the script looks for Formal Conjectures in `.oma/formal-conjectures` inside that checkout. Set `OMA_FC` to an absolute path for another checkout of the same revision. The script checks the Git blob of the reduction, builds the imported module and uses a temporary directory for the proof. The final axiom lists should contain only `propext`, `Classical.choice` and `Quot.sound`.
