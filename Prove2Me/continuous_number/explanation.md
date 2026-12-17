$$
d>1\quad\Longrightarrow\quad
\chi^{\mathrm{or}}_{\mathrm{cont}}\big(\vec F(2^{\mathbb Z^d})\big)=
\begin{cases}
7 & d=2,\\
8 & d\ge 3.
\end{cases}
$$

The arcs are the positive coordinate shifts. A target on $k$ vertices is an irreflexive relation on $\operatorname{Fin}(k)$ with no opposite pair of arcs. The minimum ranges over all such relations and all continuous homomorphisms to them.

The key point is that a lower bound passes to higher dimensions by restriction. One can place a binary configuration in a coordinate slice without creating any new periods. This lets the three-dimensional obstruction apply in all higher dimensions.

### Restriction

Fix $n>0$. For a free configuration $x$ in dimension $n$, put
$$
J(x)(t,v)=
\begin{cases}
x(v) & t=0,\\
0 & t\ne 0 .
\end{cases}
$$
Each output coordinate is constant or one input coordinate, so $J$ is continuous. Since $n>0$, the identically zero point has a nonzero period. There is therefore a site $v$ with $x(v)\ne 0$. If $(s,w)$ fixes $J(x)$, evaluation at $(0,v)$ gives $s=0$. Restriction to the slice then shows that $w$ fixes $x$, whence $w=0$. This proves **free_zeroExt**.

For every original generator,
$$
J(e_i\cdot x)=(0,e_i)\cdot J(x).
$$
Thus composing a continuous coloring in dimension $n+1$ with $J$ yields a continuous coloring in dimension $n$ with exactly the same target. Iteration gives **reduce_to_three**.

### Attainment and minimality

In dimension two, **plane_upper** gives a continuous homomorphism to the specified oriented relation $R_7$, and **plane_lower** gives
$$
\operatorname{HasContinuous}(2,k)\ \Longrightarrow\ 7\le k .
$$
In dimension $d\ge3$, **higher_upper** supplies a continuous homomorphism to the oriented tournament $T_8$. If a target on $k$ vertices works in dimension $d$, restriction gives a coloring in dimension three. By **three_lower**,
$$
\operatorname{HasContinuous}(3,k)\ \Longrightarrow\ 8\le k .
$$
In each case the indicated number belongs to the set of attainable sizes and is bounded above by every element of that set. This is precisely the asserted least-element property.
