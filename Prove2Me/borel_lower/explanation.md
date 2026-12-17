For the directed free binary shift of rank $d$, we prove
$$
d>1,\quad X_d\xrightarrow{\mathrm{Borel}} R,\quad
R\text{ oriented on }k\text{ vertices}
\quad\Longrightarrow\quad 5\leq k .
$$

A Baire category argument on a single diagonal gives a finite graph with a strong branching property. Counting the vertices of that graph suffices. This gives a category proof of the Borel lower bound in [Wang, Section 6](https://arxiv.org/abs/2607.00367v2).

**A recurrent orbit.** Let $v=e_0-e_1$. In the full shift, a generic point visits any fixed nonempty open set along its positive $v$-ray. Indeed, for any two nonempty cylinders we may translate one by a sufficiently large multiple of $v$ so that their finite supports are disjoint. The union of the inverse images of the target under all such translations is therefore dense open. The same argument along a coordinate direction, applied to the cylinder where the coordinates at zero and at a fixed nonzero displacement differ, shows that freeness is comeager after intersecting over all displacements.

Lift each color class from the free subspace to a Borel set of the full shift and replace each lift by an open set modulo a meager set. Require that every translate of the chosen point avoid all the exceptional sets and that its positive ray visit each nonempty open representative. The Baire theorem applies since the conditions are countable and translation is a homeomorphism. Thus with $f(g)=c(T_g x)$ we have
$$
\forall g,h\in\mathbb Z^d\quad \exists n\in\mathbb N,\qquad
 f(g+nv)=f(h).
$$
This is the content of `Diagonal.generic_orbit`.

**Branching.** Work in the image of this orbit. Each color has a successor. Starting at an occurrence of a color $a$, follow the positive diagonal ray until the color first changes. It must change because the ray sees the color of the outgoing horizontal neighbor. The last point of color $a$ and the next point are the two positive coordinate neighbors of a common predecessor. Thus every color has a predecessor with two distinct successors.

**The finite obstruction.** Call a vertex branching if it has two distinct successors in the image. Choose a branching vertex $a$, a branching predecessor $b$ of $a$, and a branching predecessor $c$ of $b$. Let $x$ be another successor of $b$. The four vertices are distinct by asymmetry and irreflexivity. If there are at most four colors, these exhaust the palette. The two successors of $a$ must be $c$ and $x$. The two successors of $c$ must now be $b$ and $x$. Consequently each of the other three vertices points to $x$, leaving $x$ with no successor. This contradiction is formalized in `Diagonal.branching_bound`.
