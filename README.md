**SELF-CONTAINED / EXPLICIT**

# Sharp Hajós bounds for clique blowups

Let F be a finite simple graph. Replace each vertex by a clique with at least
two vertices, and join two cliques completely exactly when their base
vertices are adjacent. Bag sizes may differ. Write G for the resulting
graph and TKₖ for a subdivision of the complete graph on k vertices.

**Theorem B.** For k = 5 or 6, if the chromatic number of G is at least k,
then G contains TKₖ. Among counterexamples in this class, the least
threshold is **7** and the least number of vertices, across all thresholds,
is **13**. A single weighted pentagon attains both minima.

The graph family is essential. Allowing singleton bags includes every finite
simple graph. The unrestricted cases at 5 and 6 remain open in the
[pinned upstream problem](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/HajosConjecture.lean).
Theorem A, including the characterization of multiplier sets and the
992-vertex example with multiplier set {2}, is deferred and unformalized.

## Exact statements

The vertex map b from V to B records the bag of each vertex. The predicate
`Thick b` supplies two distinct preimages for every i in B. No ordering,
uniformity or connectivity assumption is imposed. The definitions
`IsSubdivisionModel` and `ContainsSubdivision` reproduce the linked Formal
Conjectures definitions. Each path is simple, its interior avoids all branch
vertices, and distinct unordered pairs have disjoint interiors.

| Compared declaration in HajosL4 | What it proves |
| --- | --- |
| `five_six` | The upstream implication at both thresholds for this family. |
| `lower_bounds` | For each natural k, a counterexample forces both k ≥ 7 and card V ≥ 13. |
| `catlin_thirteen` | The explicit graph on Fin 13 has thick bags, chromatic number exactly 7 and no TK₇. |
| `least_pair` | (7, 13) is the least element of the set of counterexample parameters in the coordinatewise order. |

The last statement rules out a smaller vertex count even at larger k.
The witness is Catlin's known example. Its existence was already formalized
in [PALOMAR-2026-11-29-000041](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000041).
The sharp lower bounds for the restricted family are the focus here.

## Proof guide

1. **Paths and bags.** `Routing` and `Lanes` turn allocated path interiors
   into the upstream subdivision model. A path between two neighbors that
   avoids a bag of size s supports two disjoint lifts. Together with the
   bag and three endpoint vertices these give TK of order s + 3.
   `Color` pastes colorings by permuting colors on a shared clique.
   `Bounds` treats every k through five. For six, this reduces the
   remaining coloring obligation to bags of size two.
2. **Two colors per bag.** `Marked` labels a base vertex by a two-element
   subset of five colors. Real edges require disjoint labels. A virtual
   edge across a two-vertex cut requires an intersection of size one.
   This makes the palettes on both sides agree after a permutation.
   `Realization` routes each piece in the original graph separately.
3. **Three-connected pieces.** `Menger` and `FlowProof` prove the required
   linkage theorem by deleting an arc and joining two linkages along a
   minimum separator. `Connect`, `Connector`, `ArmJoin`, `Gadget` and
   `Expansion` construct the fifteen paths of TK₆ when a real edge
   survives or when a virtual edge resists every two-vertex separator
   after deletion. Otherwise the clique induction in `Mader` gives
   four colors. Appending one common color satisfies every virtual edge.
   `Core` discharges the hypotheses of the reduction in `Six`.
4. **Small order.** For k ≥ 7 and at most twelve vertices a minimal
   coloring obstruction meets bags with at most two non-neighbors each
   in the remaining base. The `Small` modules use a minimal imperfect
   induced subgraph to extract three disjoint nonedges or a complementary
   pentagon. Explicit colorings or the doubled wheel construction settle
   these cases. `Tiny` offers an independent check at six on bases of
   order at most six.
5. **Attainment.** `Catlin` uses bag sizes (3, 2, 3, 2, 3). Each color
   covers at most two vertices. An explicit coloring attains seven.
   A separator between sides carrying a and b branches of TKₖ must
   contain at least k − a − b + ab vertices. Applying this count to
   the pentagon rules out TK₇. `Theorems` and `Solution` combine the results.

## Audit boundary

[Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) both
import the shared [Theorems](Theorems.lean) library. They prove the four
statements separately. Neither imports the other. The reference proofs
use the simultaneous lower bounds to deduce the cases five and six,
while the solution uses the constructive results through six directly.
No unproved research theorem is a premise of either module.

The comparator checks the public types and kernel acceptance. It does
not give an independent interpretation of the shared graph definitions.
The permitted proof dependencies are `propext`, `Quot.sound` and
`Classical.choice`.

The source is the supplied L4-Pilot-04 note, specifically Theorem B.
The finite linkage argument and small-order reduction differ from the
informal proof. AI agents produced and checked the Lean development.
No independent human review or registry approval is claimed.

## Reproduction

Use Lean and Mathlib v4.36.0 and a Linux host supporting Bubblewrap user
namespaces. The GitHub Actions workflow loads a dedicated AppArmor profile
on Ubuntu 24.04. From a clean repository root, run the following in Bash.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 scripts/verify.py
mapfile -t mods < <(sed -n 's/^\(public \)\?import \(Mathlib\..*\)$/\2/p' *.lean | sort -u)
lake exe cache get "${mods[@]}"
lake --wfail build Challenge Solution Tiny
lake env bash scripts/replay.sh
python3 scripts/targets.py | lake env lean --stdin | tee axioms.log
python3 scripts/targets.py axioms.log
lake env python3 scripts/mutate.py
ulimit -s 262144
lake comparator
```

## Prior work and limitations

The duplicate screen used public PR metadata and registry records on
2026-12-30. Upstream PR [8658](https://github.com/google-deepmind/formal-conjectures/pull/8658)
links the general disproof, Dirac through four and Catlin for every
threshold from seven. The metadata screen found no exact match for
Theorem B as a whole. This is a limited search and does not establish
priority. See [formalization.yaml](formalization.yaml) for related records.

The supplied literature audit left five full-text comparisons **UNVERIFIED**.
In particular, partial overlap with Thomassen (2005) remains possible.

| Original source | Full text |
| --- | --- |
| Catlin (1979), [Hajós' graph-coloring conjecture](https://doi.org/10.1016/0095-8956(79)90062-5) | UNVERIFIED |
| Thomassen (2005), [Some remarks on Hajós’ conjecture](https://doi.org/10.1016/j.jctb.2004.08.005) | UNVERIFIED |
| Casselgren and Pedersen (2016), [Hadwiger’s conjecture for inflations of 3-chromatic graphs](https://doi.org/10.1016/j.ejc.2015.05.003) | UNVERIFIED |
| Erdős and Fajtlowicz (1981), [On the conjecture of Hajós](https://combinatorica.hu/~p_erdos/1981-17.pdf) | UNVERIFIED |
| Stahl (1976), [n-Tuple colorings and associated graphs](https://doi.org/10.1016/0095-8956(76)90010-1) | UNVERIFIED |

Licensed under [Apache-2.0](LICENSE). The upstream subdivision definitions
retain the Formal Conjectures authors' copyright notice.
