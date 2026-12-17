$$
d\ge 3\quad\Longrightarrow\quad
\exists\,c\in C(F(2^{\mathbb Z^d}),\{0,\dots,7\})\
\forall x\ \forall i<d,\quad c(x)\longrightarrow_{T_8} c(e_i\cdot x).
$$

Here $T_8$ is the tournament in the statement, with out-neighborhoods
$$
136,\quad237,\quad067,\quad257,\quad0123,\quad0124,\quad1345,\quad0456
$$
in vertex order. The construction only uses finiteness of the dimension. The action convention is
$$
(g\cdot x)(v)=x(v+g).
$$

The key is to allow a bounded connected region of conflicts between local choices. This permits a hexagon of changes on two consecutive layers to bound a disk. A finite calculation with nine-letter words then gives a path to a translate whose translated copies form a null loop. A cyclic lifting argument turns this one loop into a rule for any finite number of marker layers.

### The space of choices

Fix a positive period $M$ and an integer homomorphism $\chi$ on the lattice. Write $w_i=\chi(e_i)$. A point of the space **Room** assigns a nonempty set of colors $S(t)$ to each integer phase $t$, periodically modulo $M$. We require a selection with
$$
f(t)\in S(t),\qquad f(t)\to f(t+w_i)\quad\text{for all }t,i.
$$
For every initial phase $t$, mark a lattice edge from $u$ to $u+e_i$ if some pair in
$$
S(t+\chi(u))\times S(t+\chi(u+e_i))
$$
fails the arc test. In the undirected graph of marked edges every component must have supremum diameter at most two. The test is on the infinite lattice.

Order these points by pointwise inclusion and take all downward closed sets as open. Translation of the phase by one defines a homeomorphism $A$ of period $M$. We use paths modulo homotopy fixing the ends, with products traversed from left to right.

Two points below a common upper bound $U$ have a canonical connecting path class. Indeed a path from $S$ to $U$ can stay at $S$ until the last instant and then take the value $U$. The whole principal down-set contracts to $U$ in the same way. Hence all paths there with the same ends agree up to homotopy. The pointwise union of the two endpoints is itself a point below each common upper bound. A selection from one endpoint works for this union and the marked edges are contained in those of the upper bound. This proves independence of the upper bound and equivariance of canonical edges. These are **Room.as_path** and **Room.move_jump**.

### Cyclic coordinates

Choose pairwise coprime moduli
$$
9,\quad p_i=2K_i+1,\qquad K_i>0.
$$
Starting at $s_0=4$, use the moduli $2s_r+1$ in order, with
$$
s_{r+1}=s_r(2s_r+1).
$$
Every earlier modulus divides each later $s_r$. Take $M$ to be their product. By the Chinese remainder theorem choose positive integers $w_i$ with
$$
w_i\equiv-1\pmod9,\qquad
w_i\equiv\delta_{ij}\pmod {p_j},
\qquad \chi(v)=\sum_i w_i v_i.
$$
A cyclic word $a$ of length nine with all consecutive arcs legal gives the singleton choices
$$
S_a(t)=\{a_{-t\bmod 9}\}.
$$
Thus $A$ induces right rotation $\rho$ by one position. Call two words compatible if both cross choices at every pair of consecutive positions give arcs. Three pairwise compatible legal words lie under their pointwise union. Hence the triangle of canonical edges contracts. We use two such triangles across a diagonal to fill a square.

### A disk for two consecutive positions

A **Panel** specifies a position $h$ and three entries $F(k,a)$ at each position $k$, indexed by $a\in\{0,1,2\}$. Repetitions are allowed. Its condition is
$$
F(k,a)\to F(k+1,b)\quad\text{if } k\ne h\text{ or }a\ne b .
$$
The word at corner $(a,b)$, for $a\ne b$, uses index $a$ at $h$ and $b$ elsewhere. We join corners with either coordinate fixed.

Let $r_i(t)$ be the representative of $t$ modulo $p_i$ between zero and $2K_i$. Define
$$
C(t)=\sum_i w_i\left(\left\lceil r_i(t)/2\right\rceil,
                       \left\lfloor r_i(t)/2\right\rfloor,0\right),
\qquad B(t)=z-C(t),\quad z\in\mathbb R^3 .
$$
At phase $t$, with $k=-t\bmod9$, allow all $F(k,a)$ for which $a$ minimizes $B(t)$ if $k=h$, and all maximizers otherwise.

In direction $i$ only $r_i$ advances. Label this step by the symbol at $r_i$ in the string
$$
(01)^{K_i}2 .
$$
The score changes by subtracting a positive amount from the labeled coordinate $j$, up to adding a common scalar. At the wrap the first two scores rise together, giving precisely the same description with $j=2$. Two successive labels in that direction are distinct.

An index minimizing the old scores and maximizing the new ones cannot be $j$. If it exists, both off-label coordinates must tie at both ends, since their difference does not change. Choosing the least minimizing index and the greatest maximizing index therefore gives a legal selection even at a tie. Every marked edge forces the two off-label scores to coincide at each endpoint.

Here is the diameter argument, formalized in **Dial.diameter**. On a walk of label $j$ the following integer vector is constant, where $s=t+\chi(u)$ and $\ell_i(s)$ is the label of the next positive $i$-step.
$$
K_j(u)_i=u_i+\mathbf 1_{\ell_i(s)=j}.
$$
An edge of that label increases the physical coordinate by one and changes its indicator from one to zero. All other indicators are fixed. Thus a one-label walk has diameter at most one.

At a change of label all three scores coincide. Two such flat vertices on a one-label walk are equal. Indeed $C_2=0$, so flatness determines $C$ from $z$. The congruences
$$
C_0(s)+C_1(s)\equiv s\pmod {p_i}
$$
then recover all the residues and hence all the indicators. The constant vector recovers the vertex. Consequently a simple path changes label at most once. The Lean induction allows repetitions and discards the last run if both its ends are flat. This proves the required diameter two.

As $z$ varies, in a neighborhood of each parameter the choices can only shrink. There are finitely many phases to consider and all strict inequalities persist locally. This proves continuity into **Room**.

Choose $R>0$ larger than every coordinate difference of every $C(t)$. At the corner $(a,b)$ put $-R$ in coordinate $a$, $R$ in coordinate $b$ and zero in the remaining coordinate. The two extremes are unique for every phase. On a segment with common first index $a$, that index stays strictly below the other two. On one with common second index $b$, that index stays strictly above the other two. In both cases a fixed set of indices lies strictly below its complement. Allowing the lower set at $h$ and the complement elsewhere gives a common upper bound with no marked edges. Hence each segment represents the canonical edge. Joining the origin to the corners gives paths $L_{ab}$ with
$$
L_{ab}\,E_{ab,cd}=L_{cd}
$$
on every side, by the straight-line homotopy in score space. This is **Panel.swing** and fills the hexagon.

### The finite loop

Here is the path $P$ in order, read across each row.

```
612612612  612652612  652652612  652652012  652654012
752654012  752754012  751754012  751764012  761764012
761264012  761265012  765265012  765265013  765265063
765265263  761265263  261265263  261261263  261261261
```

It starts at $a=612612612$ and ends at $\rho a$. Since $\rho^3a=a$, the three paths
$$
P,\quad AP,\quad A^2P
$$
form a loop. We prove this loop null by a finite system of path identities.

The certificate has 837 words. The code of a word is the integer
$$
\sum_{i=0}^8 a_i\,8^i .
$$
On a tree rooted at $a$ assign each word $v$ a path $T_v$ from the root by appending a canonical edge to the path for its parent. A **Fact** for a pair $u,v$ records that both words are legal and compatible and that
$$
T_u E_{uv}=T_v.
$$
Converses follow by reversing paths. The certificate then derives 824 more facts, using 72 triangles, 713 squares and 39 hexagons. For the triangles and squares the checker tests compatibility including the chosen diagonal. For each hexagon it checks the panel condition and the six word identities in the cyclic order
$$
(0,1),(0,2),(1,2),(1,0),(2,0),(2,1)
$$
or with both coordinates interchanged throughout. The five established sides and the spoke equations prove the sixth identity. All the finite tests reduce in the kernel using the actual out-neighborhoods.

Finally **Trip.more** follows the three rows of rotated paths simultaneously, checking the rotations at every step. The successive path identities give
$$
T_a\,P\,(AP)\,(A^2P)=T_a .
$$
Cancel $T_a$. Since $3$ divides $M$, concatenating translates gives a null loop of $M$ steps. It remains to explain how a null loop implies a continuous coloring.

### Lifting one closed step

Suppose $A$ acts on a space $X$ with period $m>0$. Call a path $p$ from $x$ to $Ax$ a closed step of length $m$ when
$$
W_m=p\,(Ap)\cdots(A^{m-1}p)=1
$$
in the fundamental group at $x$. Write $W_i$ for the initial $i$ steps. The result **Rotor.raised** gives a space with an action of period $m^2$ and a closed step of that length, together with an equivariant map to $X$ which is nullhomotopic as an ordinary map.

Use the space of fans consisting of a common tip $y$ and paths from prescribed anchors to $y$, with the compact-open path topology. The tip map contracts to any one anchor along its arm. We need two facts about these spaces.

* Every based loop group of a fan is abelian. Move the tip back along the reverse of one arm, appending the moving segment to every arm. The resulting map factors through the product of path spaces with both endpoints fixed and is homotopic to the identity, after removing a pause. It is therefore injective on loop groups. For a path space, appending the reverse of the base path reduces to a loop space by cancellation. At the constant loop the two orders of composing loops of loops agree by the square obtained by concatenating the two paths pointwise in independent parameters. These are **Curve.at_path** and **Fan.abelian**.
* Given a path from a fan to its translate, one can change its starting point along the preceding tip homotopy and its endpoint along the translated homotopy. After $m$ steps the connecting paths telescope, so the new lap is represented by a loop in the fixed-tip fiber. This is **Fan.in_fiber**.

Take $m$ anchors $A^i x$. The action on fans applies $A$ and takes the old arm $i-1$ for the new arm $i$, modulo $m$. Start with tip $x$ and arms representing the reverses of $W_i$. Moving the tip along $p$ gives arms homotopic to the translated ones, including at the wrap by the closed-step equation. This gives a path to the translate. Change its base point as in the second fact, so its lap comes from a loop in the fiber.

Repeat all arms in $m$ equal blocks. On the $m^2$ arms use the action $B$ which applies $A$ and takes the old arm numbered $i+m-1$ modulo $m^2$ for the new arm $i$. This is equivariant on repeated fans and $B^m$ cycles the blocks. Let $q$ be the repeated step and $L$ its $m$-step lap. Both the base point and $q$ are fixed by $B^m$. Let $c$ be the fiber loop just obtained, placed in the first block with the other blocks fixed. On the loop group write $\alpha$ for transport by $B$ followed by change of base point along $q$, so
$$
\alpha(g)=q\,(Bg)\,q^{-1}.
$$
We have $\alpha(L)=L$ by cyclically moving the first step to the end. The action $\alpha^m$ agrees with $B^m$ on loops since conjugation by $L$ is trivial. In additive notation, copying the fiber loop one block at a time gives
$$
\sum_{r=0}^{m-1}\alpha^{rm}(c)=L .
$$
Summing its first $m$ translates gives
$$
\sum_{j=0}^{m^2-1}\alpha^j(c)=mL .
$$
The uncorrected $m^2$-step lap is also $mL$. Prefixing $q$ by the inverse of $c$ cancels it exactly. The tip map on this larger fan proves the lifting assertion.

### From the lift to the free shift

For any fixed finite set of marker layers, **mix_layers** supplies a multiple $L$ of $M$ and maps
$$
F_a\colon [0,1]^k\longrightarrow X,\qquad a\in(\mathbb Z/L)^k.
$$
A label at a zero weight is immaterial. Whenever some weight is one we have
$$
F_{a+n}(w)=A^n F_a(w).
$$
Induct on the number of layers. For no layers take a constant map. For the induction step apply the preceding lift, writing $B$ for the lifted action, $\pi$ for the projection and $H$ for a homotopy from $\pi$ to a constant. Apply induction to the old layers in the lifted space. If their output is $y$ and the new label and weight are $b,s$, use
$$
A^b H(s,B^{-b}y).
$$
At zero this equals $\pi(y)$. At one it depends only on $b$. At intermediate weights equivariance follows from the old layers whenever one of their weights is one.

Apply this with $X$ the space of choices and with the layers indexed by the integer ball of radius ten. Compactness of the cube gives a scale $R\ge5$ with the following property. Fix any label vector and center weight vector. All values for weights within $5/R$ in supremum distance lie under one point of **Room**. Indeed, at each cube point take the intersection over the finitely many label vectors of the preimages of the principal down-sets of the corresponding values there. These open sets cover the cube. Take $5/R$ smaller than a Lebesgue number.

A greedy clopen construction gives a maximal $10R$-separated marker set on each orbit. To see this, cover the free part by countably many clopen sets each separated at that scale, using freeness and second countability. At each round retain the sites of the next set not within $10R$ of an earlier retained site. The union is open and its complement is open by the nonzero witnessing translates. Translating this set by $Ri$ for the layer indices $i$ gives separated layers with some marker within $R$ of every site, by rounding each coordinate.

At $x$, find the unique marker of a given layer within $3R$ if present, with displacement $h$. Give that layer label and weight
$$
-\chi(h)\pmod L,\qquad
\frac{\min(R,\max(0,2R-\|h\|_\infty))}{R}.
$$
Use weight zero if absent. Some weight is one. For $y=g\cdot x$ with $\|g\|_\infty\le5$, the weights change by at most $5/R$. Every layer active at $y$ sees the same marker from $x$, so its label at $y$ is the label at $x$ plus $\chi(g)$. Equivariance and independence at zero weights put all the translated-back outputs under a common point $U_x$. Choose a legal selection $f_x$ from the output at each $x$, using the same choice for each output. All the marker readings are locally constant, and hence so is this chart. The common-bound property is
$$
f_{g\cdot x}(t-\chi(g))\in U_x(t)
\quad\text{for all }t,\ \|g\|_\infty\le5.
$$

In orbit coordinates the chart centered at $v$ proposes at $u$ the color
$$
f_{v\cdot x}\big(\chi(u-v)\big).
$$
Flag a positive edge if some choices from charts centered within two of their respective endpoints fail the arc test. On a walk from the origin up to and including the first exit from the radius-two ball, all centers are within five. The common-bound property puts every flagged edge of that walk among the marked edges of $U_x$. The diameter bound forbids the exit.

Choose the lexicographically least site in each resulting component and use its chart throughout the component. A flagged edge uses one legal chart. An unflagged edge passes the test for the two chosen charts. The order is translation invariant, and the component at the origin is determined by bounded searches in locally constant data. Reading the resulting color at the origin gives the continuous map. This last step is **Survey.Atlas.transfer**.
