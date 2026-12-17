For $d>1$ the directed free shift satisfies
$$
\min\{k\in\mathbb N:\ \exists\text{ a Borel homomorphism into an oriented graph of order }k\}=5 .
$$

The minimum has two requirements, membership and a lower bound for every competing target.

The upper-bound theorem gives a Borel coloring in which every positive coordinate step increases the residue by one or two modulo five. Neither increment is zero and neither has its negative among the allowed increments. Hence the five-vertex target is oriented, as verified by `oriented_P5`. This supplies membership.

The lower-bound theorem applies to every oriented target with a Borel coloring. On a generic orbit each color has a predecessor with two distinct successors, and no color is a sink. These two facts rule out a palette of order at most four. Applying this bound to an arbitrary member of the set proves minimality.
