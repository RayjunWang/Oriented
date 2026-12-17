For the free part $X_d$ of the binary shift we prove
$$
\exists c:X_d\to\mathbb Z/5\mathbb Z\ \text{Borel},\qquad
c(T_{e_i}x)-c(x)\in\{1,2\}\quad (x\in X_d,\ i<d).
$$
The construction works in every finite rank. It gives a direct proof of the five-color upper bound of [Wang, Section 6](https://arxiv.org/abs/2607.00367v2).

We build a rational height on each finite range of scales. A large flat region in the correction to this height forces the final residue to be independent of all coarser choices. A Borel choice among finitely many marker systems guarantees such regions along the entire orbit.

**Marker systems.** Write $\delta$ for the sup metric on the lattice and put
$$
r_n=32\cdot 64^n,\qquad L_n=8/r_n.
$$
At scale $n$ take a clopen maximal set separated by distances strictly greater than $10r_n$. To construct it, cover the free part by countably many clopen sets each separated at this distance. Such neighborhoods exist by freeness and the finiteness of the ball. Process them in order, accepting each point with no previous marker within the specified distance. The union is open. Its complement is open as well, since each omitted point has a nonzero nearby marker.

Translate this set by the vectors $r_n i$, where the coordinates of $i$ lie between $-10$ and $10$. By coordinatewise Euclidean division, the balls of radius $r_n$ about the translated sets cover the space. For each fixed $i$ the sets at the different scales form a system. These are the lemmas `Grid.net` and `Grid.palette`.

**Flattening a height.** Fix a system and use orbit coordinates. Write
$$
D(g)=\tfrac32\sum_j g_j,\qquad H(g)=D(g)+f(g).
$$
Starting with zero correction, process scales in decreasing order from a finite cutoff. Suppose the correction $f$ is $2L_{n+1}$-Lipschitz. Near a marker $m$ set
$$
B_m=5\left\lfloor\frac{f(m)+D(m)-1}{5}\right\rfloor-D(m).
$$
The new correction at distance at most $4r_n$ is
$$
f'(g)=\max\bigl(f(g)-32+L_n\delta(g,m),\,\min(f(g),B_m)\bigr).
$$
Outside these disjoint neighborhoods leave $f$ unchanged. The new correction is $2L_n$-Lipschitz. Indeed, for a fixed marker the displayed maximum has this bound because the old bound is at most $L_n$. Outside the marker's neighborhood the same expression dominates $f$, while the actual update only decreases $f$. This proves the bound even for points in different neighborhoods.

At distance at most $3r_n$ the update equals $B_m$. To see this, note that
$$
f(m)-6\le B_m\le f(m)-1,\qquad
|f(g)-f(m)|\le 2L_{n+1}\cdot 3r_n<1.
$$
The first argument of the maximum is at most $f(g)-8$. Thus only the marker value on the plateau survives.

**Consistency and rounding.** An update in a ball of radius $r_n$ consults only the data in the concentric ball of radius $r_{n+1}$. After a change of origin by $t$, adding the constant
$$
5k-D(t),\qquad k\in\mathbb Z,
$$
to the translated correction in the corresponding convention preserves every update. More precisely, if the corrections satisfy
$$
p(u+t)=q(u)+5k-D(t),
$$
on the larger ball, this equality holds on the smaller ball after the update. The floor defining the plateau shifts by the integer $k$. Two constructions of arbitrary greater cutoffs satisfy this relation on the inner ball after a common plateau, regardless of the previous corrections. Thus the final floors agree modulo five, even when one chart is centered at a neighbor. This is `Phases.agree`.

The final correction has Lipschitz constant at most $2L_0=1/2$. Adding $D$ gives height increments in $[1,2]$, so flooring and taking residues gives the required arcs.

**Borel choice.** Declare a system good on an orbit if some translate of the origin is within $r_n$ of a marker for arbitrarily large $n$. This condition is invariant and Borel. It eventually gives a common plateau of the required size around any fixed site and a neighbor. Some system is good by the infinite pigeonhole principle. For a fixed good system, the color at the origin stabilizes as the finite cutoff tends to infinity. Each finite construction is locally constant, so the eventual color is Borel. Finally give the first good system priority throughout each orbit.
