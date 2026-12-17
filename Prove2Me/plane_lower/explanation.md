For the directed free binary shift of the plane, we prove
$$
X_2\xrightarrow{\mathrm{continuous}}R,\qquad R\text{ oriented on }k\text{ vertices}
\quad\Longrightarrow\quad k\ge 7.
$$

The proof uses the square weights and triple markers of [Wang, Sections 3 and 4](https://arxiv.org/abs/2607.00367v2). A finite local transfer argument lets us test both obstructions on the same strip with consecutive boundary periods. In particular no tiles theorem is assumed.

**1. Encoding a finite list of freeness conditions.** Consider auxiliary arrays $w_s(g)$ with values in a fixed sixteen-element alphabet. For a finite guard radius $b$ impose
$$
w_s(g)\ne w_s(g+s)
\qquad (0<\|s\|_\infty\le b,\ g\in\mathbb Z^d).
$$
The local transfer theorem produces a finite-radius rule on all arrays satisfying a sufficiently large finite guard. The rule is translation invariant and its output respects the target arcs.

Here is the encoding argument. Maintain a local binary code with unassigned sites, called holes, meeting every sufficiently large ball. To enforce the next nonzero displacement $s$, choose a sparse maximal set of holes $A$. This can be done in finitely many local rounds after increasing the guard. The tuple of labels for all displacements in a prescribed ball distinguishes sites within that ball, so we process the finitely many tuples in order. At each site in $A$ write the opposite of the current bit at its $s$-neighbor, and protect both from further changes. Maximality and the old bound on gaps give a uniform bound on the distance to $A$. To retain holes, choose a vector $t$ longer than the old gap bound plus the length of $s$, and make the separation of $A$ larger than their sum with the length of $t$. Near the translate by $t$ of each new marker there is an old hole outside both protected sets. This is the construction in `Coding.protect`.

Enumerating all nonzero displacements gives nested closed sets of permitted binary configurations. Each stage contains every completion of its code. Their intersection is compact and free because each displacement has a witness to nonperiodicity at a bounded distance. Continuity on this intersection gives a uniform radius $n$ on which the color is determined among all free extensions. At a sufficiently late finite stage the radius-$n$ patterns still determine colors and every radius-$(n+1)$ pattern extends to a free point. Indeed both are open requirements on a configuration. A single free extension of the larger block checks the color at the origin and all its positive neighbors. Composing with the local binary code proves `Coding.transfer`.

**2. A common test strip.** Set
$$
p=6b+1,\qquad q=p+1.
$$
For a horizontal displacement, use a separating sequence of period $p$ below a horizontal cut and period $q$ above it. For a displacement with nonzero vertical component use a separating sequence depending only on the vertical coordinate. A sequence for distance $a>0$ and period at least $2a$ is obtained by grouping a period into blocks of length $a$, truncating the last block if necessary. Use a separate color on the first block and alternate two others thereafter. This also separates pairs crossing the period boundary.

The entire array has horizontal period $pq$. Far enough from the cut the output has periods $p$ and $q$ respectively on two boundary rows. The resulting strip is `Energy.make_panel`.

**3. Binary weights.** Suppose each arc has weight zero or one and every directed diamond satisfies
$$
w(a,b)+w(b,e)=w(a,c)+w(c,e).
$$
Summing along a row of length $pq$ cancels the vertical terms by periodicity. If the sums over the boundary periods are $S_p$ and $S_q$, this gives
$$
q S_p=p S_q,\qquad 0\le S_p\le p .
$$
Consecutiveness forces the lower boundary to have a single weight throughout. For each weight the certificate supplies a nondecreasing rank and a phase advancing by one modulo two or three whenever the rank stays flat. On a closed walk the rank is constant. Neither clock can return after $6b+1$ steps. This gives `Energy.block`.

**4. Triple signals.** The remaining strong cases have a Boolean signal on three consecutive entries. Its value on the upper row at position $x$ equals its value on the lower row at $x+1$. This follows from the four-column condition in `Signals.Transport`. Thus the signal on the last row has both periods $p$ and $p+1$. It is constant. For each of the two possible values the certificate supplies a strict rank increase along consecutive pairs. This contradicts periodicity, proving `Signals.block`.

**5. Exhaustion.** Enlarge any smaller palette to six vertices by adding unused vertices. A row-major bit matrix records which arcs are still allowed. Starting with every nonloop arc, each split deletes one of two opposite arcs, as justified by asymmetry. The two children can be relabeled. The check for each child verifies injectivity and inclusion of every remaining arc. At a terminal case the corresponding weight or signal conditions are checked. In two cases one first discards edges incident to a source or sink, since every image vertex has both a predecessor and a successor.

The proof contains 696 splitting lemmas and 56 terminal cases. All finite checks use kernel reduction. The case generator and any prior count of tournament isomorphism classes play no logical role.
