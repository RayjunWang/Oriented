For the free binary shift in dimension two the construction gives
$$
\exists c:X_2\longrightarrow \{0,\ldots,6\}\quad
 c\text{ continuous},\qquad R_7(c(x),c(T_{e_i}x))\quad (i<2).
$$

We use the four small rectangles of [Wang's seven-color certificate](https://arxiv.org/abs/2607.00367v2) together with a six-step interpolation table. The table joins arbitrary words in the two block types pointwise. This makes it possible to resolve a change of charts in a strip of fixed width, including points near the ends of strips.

**Two finite tables.** Let $W$ be the directed graph consisting of the two cycles
$$
0\to1\to2\to0,\qquad 0\to3\to4\to5\to0 .
$$
The symmetric table $P$ in `tile` maps its Cartesian square to $R_7$, with $P(0,a)=a$. For each ordered pair of letters the table `bridge` specifies a path of six edges
$$
F_0(a,b)=a,\qquad F_6(a,b)=b.
$$
For each fixed step it maps the direct product to the target. In particular,
$$
a\to a',\ b\to b' \quad\Longrightarrow\quad
F_t(a,b)\to F_t(a',b').
$$
On the three-cycle the table satisfies
$$
F_t(i,i)=(i+t)\bmod 3\qquad (i<3).
$$
These finite checks include the compatibility needed where two strips cross.

**Placing squares.** Work in orbit coordinates. For a large integer $C$ use finitely many clopen marker classes. Within a class the separation exceeds $200C$, and every point is within $20C$ of some marker. These classes are a fixed finite collection of translates of a maximal separated set, as shown in `Grid.palette`.

Place a half-open square at each marker, with integral radius strictly greater than $20C$ and at most $21C$. Process the classes in a fixed order. Require the parallel sides of two squares with centers at distance at most $100C$ to differ in their respective coordinates by at least twenty. Each earlier class has at most one center within range. For a given earlier class, axis, choice of the two sides, and small signed error, at most one radius is excluded. The number of classes is independent of $C$, so there is an available radius. The finite local choice is clopen. This is formalized in `Plane.radii`.

**Words in each chart.** Choose a square containing the current point by a fixed choice from the set of applicable classes. The selected square stays the same across a step that crosses no side. For each square and axis, mark the positions of the parallel faces of every square with center within $45C$ of its center. These positions are at least twenty apart. Place a bi-infinite $W$-word along the axis, prescribing
$$
0,1,2,0,1,2,0
$$
from each marked position. This is possible since every letter can reach zero by a path of length ten. Process the marks from left to right and use the ten positions preceding the next mark to reach zero. Read both letters from the chart of the selected square.

**Crossing a side.** In direction $a$, use an interval of six consecutive sites starting at a side perpendicular to $a$. Such intervals are disjoint along the line. At step $t$ of the interval use $F_t$ on the transverse letters read six sites back and at the current point. Off both kinds of intervals use $P$ on the two current letters. At a crossing of intervals the pinned three-cycle patterns make both choices equal.

Along a step in direction $a$, the transverse letter stays fixed unless a side is crossed. Inside a transition interval the two arguments of $F$ stay fixed until the last step, so the path property verifies the edge. At entry and exit the endpoint identities give the adjoining letter. Along the other direction the direct-product property verifies the edge. A transverse interval can start or stop being present near the end of a side. There the parallel face forces both relevant letters to be zero and the two formulas agree. The lemmas `regular` and `join_step` cover these cases.

All the marker membership tests are clopen. The data used in chart selection and in reading the two intervals are locally constant. Consequently the color at the origin defines the required continuous map.
