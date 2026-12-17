$$
\forall k\in\mathbb N,\qquad
\operatorname{HasContinuous}(3,k)\ \Longrightarrow\ k\geq 8.
$$

The domain is the free part of the binary shift of the integer lattice of rank three, with an arc for each positive coordinate step. The target is finite, irreflexive, and has no pair of opposite arcs. No radius of continuity is assumed. The planar lower bound is used for the cases with an unused color.

The main obstruction comes from reading a periodic coloring along a staircase with successive steps in the three coordinate directions. Swapping two consecutive steps changes only the middle color. We record this change by moving a token on an auxiliary graph. Consistency around a cube implies that a continuous coloring would force a short cyclic permutation of three distinct tokens. We choose the auxiliary graph so that such a permutation is impossible.

### 1. Finite local transfer

Use an auxiliary array of symbols from an alphabet of size sixteen. There is one field for each displacement. At guard radius $r$ require

$$
w_s(p)\ne w_s(p+s)
\quad\text{for every }p\text{ and }0<\|s\|_\infty\leq r.
$$

The finite local transfer lemma gives a finite guard and a rule of finite radius which preserves all arcs on every array satisfying the guard. To see why, successively exclude each nonzero period of a binary configuration. At each stage the partial local code leaves a syndetic set of holes. A finite greedy selection of sufficiently separated holes lets us force a disagreement with the prescribed translate, while retaining syndetically many holes for the next stage. The resulting nested compact sets of possible binary configurations have intersection in the free part. The increasing open sets on which a binary block decides the given color cover this intersection. Compactness puts an entire finite stage inside one of these open sets. Reading one more layer of the binary block gives consistent colors at both ends of an arc. This is the content of the coding and transfer lemmas. In particular we may now test periodic auxiliary arrays.

### 2. Routes and the motion group

Let $E$ be an undirected graph containing distinct vertices for the colors. For each directed diamond

$$
a\longrightarrow b\longrightarrow e,\qquad
a\longrightarrow c\longrightarrow e
$$

assign a path in $E$ from $b$ to $c$ avoiding $a,e$, of length at most $D$. Interchanging the two intermediate colors reverses this path. Equal intermediate colors use the empty path.

A move specifies a slot of the cyclic word and an oriented edge of $E$. It changes the vertex at that slot along the edge, keeping adjacent slots distinct. Moves in distinct nonadjacent slots commute. Moves in adjacent slots commute if their edges have disjoint endpoint sets. Opposite moves in the same slot are inverses. The proof develops the group of words modulo these rules, including reduced forms and legal cancellation. In particular passing to a reduced representative preserves the endpoints of a legal motion.

The six paths through a unit cube obtained by permuting its three positive steps form a hexagon of swaps. We require the corresponding product in the two-slot group to be the identity. These are precisely the route hypotheses used in the motion theorem.

### 3. From periodic input to transport

Fix a sufficiently large period $N$. Read the coloring on the staircase of length $3N$ and use slots indexed by the sum of the coordinates modulo $3N$. Moving a staircase across a face amounts to a route in one slot. The cube equation yields both triangular identities for comparing parallel staircases. Consequently the comparisons integrate to a potential. Translation by the full diagonal preserves the staircase reading with its absolute slot indices.

A second comparison accounts for translating the **input**. At each residue transverse to the diagonal, the periodic input has a phase and one of five disjoint three-symbol palettes. Equal choices or choices in distinct palettes are compatible. Change one transverse residue at a time. A reading sufficiently far from the changed residue compares the two potentials without changing the observed colors. The safe readings give the same comparison, and a common safe reading for two changes makes their square commute by cancellation. The fifth palette supplies a common compatible choice for any four labels. This makes the comparison independent of the intervening choices and gives the composition law.

First changing the input and then translating the staircase gives a motion $P(g)$ from the initial state to its rotation by the sum $H(g)$ of the coordinates. With $\rho$ denoting slot rotation, the identities and length estimates are

$$
\begin{aligned}
P(g+h)&=P(g)\rho^{H(g)}P(h),\\
P(N\eta)&=1,\qquad \eta=e_1+e_2+e_3,\\
|P(Ne_i)|&\leq 2N^2D.
\end{aligned}
$$

At these periods the input comparison disappears. The last bound counts at most two columns of $N$ routes per unit translation.

### 4. Collapse to three tokens

The diagonal motion has trivial twisted $N$th power for the rotation by three slots. The legal straightening lemma changes the base state so that the diagonal motion itself is trivial. It uses cancellation across consecutive rotated copies of a reduced word. Rotation preserves the underlying oriented edge, so no orbit of letters meets its inverse. The changed state repeats every three slots. Commuting an arbitrary translation with the diagonal now shows that its motion is fixed by rotation through three slots.

The fixed words are expansions of three-slot words. Indeed a possible first letter brings along its full orbit of pairwise independent first letters. Remove this orbit and proceed by induction on reduced length. Expansion multiplies length by $N$ and reflects legality on repeated states. Erasing the slot indices after this collapse yields three commuting motions $g_1,g_2,g_3$ of three distinguishable tokens, each effecting the same cyclic permutation. They satisfy

$$
g_1g_2g_3=1,\qquad |g_i^{Nn}|\leq C_i+2DNn.
$$

Here the constants account for the change of base state.

Suppose no cyclic permutation is possible in at most $D$ moves at any state. The length $s_i$ of a cyclically reduced conjugate gives the linear growth rate of the powers. Cyclic reduction can be performed legally, so

$$
D<s_i\leq 2D.
$$

A legal cyclic permutation has connected dependence support. A commuting legal permutation is commensurable with it. The proof multiplies the commuting word by a sufficiently high power of the first word, then projects the two commuting words to pairs of dependent letters. The resulting ordinary word equations give a common ratio of multiplicities along the connected support. There is no independent extra component, since every token moves. Thus for some nonnegative $m,k$ and positive $n$,

$$
g_1^m=(g_2g_1^k)^n.
$$

Comparing lengths of powers and using the product relation shows that one of the three growth rates equals the sum of the other two. This contradicts the displayed interval. This proves the short motion theorem.

### 5. Excluding the short motions

Two moves cannot move all three tokens. For the seven-move bound we certify the radius-three tree condition at every vertex of $E$ by a truncated distance and parent table. Every nonempty closed walk of length at most seven has an immediate reversal, as one sees at the first descent. Erasing such pairs shows that the walk visits at most four vertices.

Follow each of the three tokens in turn. Their trajectories concatenate in cyclic order to such a closed walk. There is at most one vacancy among the visited vertices. The vacancy walks in reverse move order and returns to its initial position. An immediate reversal in this vacancy walk contradicts reduction of the original motion. Hence the seven-move bound is impossible as well.

### 6. Finite exhaustion

Pad a smaller palette to seven vertices and start with every off-diagonal arc available. For each unresolved pair, at least one of its two arcs is absent from the oriented target. The two children remove the respective arcs. The proof checks containment after every relabeling and possible reversal. Reflection of the input lattice reverses all arcs, so reversal preserves the obstruction. The root covers every oriented relation, including those omitting both arcs of some pair.

There are 2,492 binary splits with reuse of earlier results and 272 terminal certificates.

* In 54 cases there is a source or sink, which no coloring can use since every domain vertex has a predecessor and successor. Delete that color and restrict to dimension two. This contradicts the planar lower bound.
* In 78 cases a binary edge weight has equal sums along both sides of every diamond. A periodic strip with boundary periods $p=6r+1$ and $p+1$ gives equal average weights by summing these identities. Coprimality and the binary range force a constant weight on the first boundary. Each fixed weight has a nondecreasing rank and, at equal rank, a clock advancing modulo two or three. A closed walk of length $6r+1$ with that weight is impossible.
* In 111 cases the route bound is two. In the remaining 29 cases it is seven, with the distance and parent certificates above. The checker tests all required paths, including their endpoints and avoidance conditions. Triangle and square identities handle cubes with additional chords. The remaining hexagons are checked directly by commuting disjoint moves and canceling inverse pairs.

The table lookup only proposes witnesses. Every required identity, relabeling, and branch is proved by kernel reduction. The final application of the exclusion lemma gives the asserted bound.
