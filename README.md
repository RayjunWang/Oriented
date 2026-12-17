# Oriented colorings of free lattice shifts

This repository proves the following exact values in Lean for the directed Schreier graph of the free part of the binary shift, using positive coordinate steps.

| Setting | Dimension | Least number of colors | Lean theorem |
| --- | --- | --- | --- |
| Continuous | 2 | 7 | `OrientedLatticeShift.plane_number` |
| Continuous | every d ≥ 3 | 8 | `OrientedLatticeShift.continuous_number` |
| Borel | every d > 1 | 5 | `OrientedLatticeShift.borel_number` |

The complete results are [`continuous_number`](OrientedShift.lean) and [`borel_number`](OrientedShift/BorelNumber.lean). Together they cover every finite dimension greater than one.

The [formal definitions](Definitions/Def_OrientedLatticeShift.lean) specify the action on binary configurations, the topology, the two regularity conditions, the arc relation and the finite targets. An oriented palette is irreflexive and has no opposite pair of arcs. The continuous and Borel minima are stated using `IsLeast` over natural numbers. In particular each theorem includes an attaining coloring.

## Building

The toolchain is Lean 4.33.1. The Lake manifest pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474` and records its dependencies. With elan installed, run these commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command checks all eight target signatures in [Audit.lean](Audit.lean) and prints the axioms of the results. Each has only `propext`, `Classical.choice` and `Quot.sound`. The library includes its finite certificates. Its build uses no solver, generated binary, external data or network service after fetching the dependencies.

The [GitHub Actions workflow](.github/workflows/ci.yml) runs on pushes, pull requests and manual dispatches. It reproduces the three finite certificates, fetches the Mathlib cache for the imported modules, builds the library and checks the audit. A missing axiom report or any dependency outside the three axioms above fails the job.

## Theorem index

All eight results are in the namespace `OrientedLatticeShift`. The linked explanations present the mathematical arguments, including the finite checks.

| Result | Standalone proof | Explanation |
| --- | --- | --- |
| Continuous, dimension 2, lower bound | [`plane_lower`](OrientedShift/Six.lean) | [Read](Prove2Me/plane_lower/explanation.md) |
| Continuous, dimension 2, upper bound | [`plane_upper`](OrientedShift/PlaneUpper.lean) | [Read](Prove2Me/plane_upper/explanation.md) |
| Continuous, dimension 3, lower bound | [`three_lower`](OrientedShift/Seven.lean) | [Read](Prove2Me/three_lower/explanation.md) |
| Continuous, dimensions ≥ 3, upper bound | [`higher_upper`](OrientedShift/Eight.lean) | [Read](Prove2Me/higher_upper/explanation.md) |
| Continuous minimum | [`continuous_number`](OrientedShift.lean) | [Read](Prove2Me/continuous_number/explanation.md) |
| Borel lower bound | [`borel_lower`](OrientedShift/BorelLower.lean) | [Read](Prove2Me/borel_lower/explanation.md) |
| Borel upper bound | [`borel_upper`](OrientedShift/BorelUpper.lean) | [Read](Prove2Me/borel_upper/explanation.md) |
| Borel minimum | [`borel_number`](OrientedShift/BorelNumber.lean) | [Read](Prove2Me/borel_number/explanation.md) |

## Reading the proofs

* [Borel lower bound](OrientedShift/BorelLower.lean). A Baire category argument gives an orbit with diagonal recurrence. The resulting finite image has no sinks and every vertex has a branching predecessor. Four vertices cannot have both properties.
* [Borel upper bound](OrientedShift/BorelUpper.lean). [Clopen markers](OrientedShift/Markers.lean) give finitely many systems of separated sets. The [height construction](OrientedShift/Phases.lean) flattens a Lipschitz correction near each marker. A good system on an orbit stabilizes the residue of the rounded height modulo five. [BorelNumber](OrientedShift/BorelNumber.lean) combines the bounds.
* [Planar lower bound](OrientedShift/Six.lean). [Local binary coding](OrientedShift/Coding.lean) and [compactness](OrientedShift/Transfer.lean) give a finite local rule on test inputs. A strip of consecutive boundary periods yields [weight](OrientedShift/Energy.lean) and [triple signal](OrientedShift/Signals.lean) obstructions. The [finite checker](OrientedShift/Check.lean) verifies the full case tree, including relabelings.
* [Planar upper bound](OrientedShift/PlaneUpper.lean). The [interpolation table](OrientedShift/Interpolation.lean) joins two arbitrary boundary words in six steps. The [square placement](OrientedShift/Boxes.lean) and [locally constant chart selection](OrientedShift/Walls.lean) control crossings of the interpolation strips.
* [Restriction of dimension](OrientedShift/Reduction.lean). Extension by zero embeds the shift of positive dimension into the next one on the original generators. The general implications in this file display their hypotheses explicitly.

For optional independent regeneration of the planar case tree run `python certificates/six.py` with Python 3.10 or newer. It compares the generated Lean proof with the checked-in version. The Lean kernel checks all 56 terminal cases and 696 splits using `decide +kernel`.

## Three-dimensional motion obstruction

[The motion theorem](OrientedShift/Bridges.lean), `OrientedLatticeShift.Ribbon.short_motion`, is a conditional result for every finite palette. A [route system](OrientedShift/Routes.lean) replaces the middle color of a diamond along a path of length at most D, keeps clear of its two neighbors, and makes the six changes around any unit cube multiply to the identity. If a continuous coloring exists, three tokens on the route graph must be able to execute a three-cycle in at most D elementary moves.

The proof first reads [periodic paths](OrientedShift/Reading.lean) and verifies [the two triangular identities](OrientedShift/Triangles.lean). Integrating them gives a [potential](OrientedShift/Potential.lean). Five disjoint palettes of three symbols let us [change the input](OrientedShift/Inputs.lean) along safe lines, with comparison maps that [telescope](OrientedShift/Charts.lean). The resulting [transport](OrientedShift/Transport.lean) acts on a cyclic word of length 3N. [Legal conjugation](OrientedShift/Straighten.lean) and [expansion of letters](OrientedShift/Expansion.lean) reduce it to three sites. The [commuting-word argument](OrientedShift/Commutation.lean) bounds the length of a token loop. [Two moves](OrientedShift/Tokens.lean) never suffice. [Seven moves](OrientedShift/Girth.lean) are impossible when the route graph has girth at least eight.

The resulting lower bound is unconditional. [Seven](OrientedShift/Seven.lean) proves `OrientedLatticeShift.three_lower`. Every continuous oriented coloring in dimension three uses at least eight colors, hence the same lower bound holds in every higher dimension by restriction. [Faces](OrientedShift/Faces.lean), [Erase](OrientedShift/Erase.lean), [Decode](OrientedShift/Decode.lean), [Verify](OrientedShift/Verify.lean) and [Height](OrientedShift/Height.lean) verify the route tables. [Split](OrientedShift/Split.lean) handles deleting an unused color, reflecting the input and splitting on an unordered pair. The case tree has 2,492 internal nodes and 272 terminal certificates. The latter consist of 54 unused-color cases, 78 binary weights, 111 two-move tests and 29 seven-move tests.

For the three-dimensional proof, `python certificates/seven.py` rebuilds the Lean case tree using the candidate route data in [seven.jsonl](certificates/seven.jsonl). The program computes the ranks and weights, the truncated distances on the route graphs, and the permutations needed at every split. [Weights](OrientedShift/Weights.lean) and [Shuffle](OrientedShift/Shuffle.lean) give the correctness proofs for the faster binary weight check and bit matrix operations.

## Eight colors in every higher dimension

[Eight](OrientedShift/Eight.lean) proves `OrientedLatticeShift.higher_upper`. A [single path](Prove2Me/higher_upper/explanation.md) of 19 changes on nine-letter words starts at `612612612` and ends at `261261261`. This is right rotation by one position. Two more rotated copies bring the walk back to the initial word. The main steps of the proof are as follows.

1. [Room](OrientedShift/Room.lean) describes periodic sets of allowed colors. Conflicting choices may occur on lattice components of diameter at most two. [Ceiling](OrientedShift/Ceiling.lean) defines canonical paths under a common bound.
2. [Dial](OrientedShift/Dial.lean) assigns independent odd periods to the lattice directions. [Offset](OrientedShift/Offset.lean) and [Extremes](OrientedShift/Extremes.lean) perturb three scores. [Strand](OrientedShift/Strand.lean) bounds the components of ties. [Panel](OrientedShift/Panel.lean) and [Rim](OrientedShift/Rim.lean) fill a six-sided circuit using changes on two consecutive layers.
3. [CornersCheck](OrientedShift/CornersCheck.lean) and [RimCheck](OrientedShift/RimCheck.lean) check the finite identities. [Lap](OrientedShift/Lap.lean) combines three rotated paths. The data contain 837 words, 72 triangles, 713 squares and 39 hexagons. The kernel checks every use of those data.
4. [Fan](OrientedShift/Fan.lean), [Rotor](OrientedShift/Rotor.lean) and [Blocks](OrientedShift/Blocks.lean) lift a closed step of period m to one of period m² with an equivariant projection homotopic to a constant. [Blend](OrientedShift/Blend.lean) iterates this to handle finitely many marker layers.
5. [Scale](OrientedShift/Scale.lean), [Survey](OrientedShift/Survey.lean) and [Glue](OrientedShift/Glue.lean) produce locally constant choices and patch them using the least site of each conflict component.

The optional command `python certificates/nine.py` reads [nine.json](certificates/nine.json), removes a free edge from one polygon at a time, and reconstructs the proof from the resulting tree in reverse order. It compares the generated Lean text with [Eight](OrientedShift/Eight.lean). All three Python scripts use only the standard library. The Lean build itself does not call Python.

## Source and submission notes

The values in the plane and in the Borel case, the specific target tournaments, the weight and marker obstructions and the four basic product rectangles are from [R. Wang, *The continuous oriented chromatic number of directed Schreier graphs of ℤ²-shift actions*](https://arxiv.org/abs/2607.00367v2). The proofs here include separate arguments for local transfer, a six-step interpolation, and Borel flattening. The marker and tiling background comes from [Gao, Jackson, Krohne and Seward](https://arxiv.org/abs/1803.03872), and the local transfer problem is related to [Bernshteyn](https://arxiv.org/abs/2102.08797).

The [Prove2Me](Prove2Me) directory contains submission files and mathematical explanations. Each submission is intended to be read separately. The platform proofs import established results under the platform’s module names when needed. In particular the three-dimensional lower bound uses the planar lower bound in the unused-color cases. The proof of the continuous minimum imports the four bounds and proves the dimension restriction. The Borel minimum combines the two Borel bounds. The standalone Lake library uses only definitions and proofs in this repository and the pinned dependencies.

[Verification records](Prove2Me/accepted.json) give the theorem and submission IDs and the SHA-256 digest of each accepted proof file. [SHA256SUMS](SHA256SUMS) covers all other files in the release, with LF line endings. From a fresh extraction, `sha256sum -c SHA256SUMS` checks their contents on systems with GNU coreutils.
