# Closed cubic contractions through sixteen vertices

AI-generated calculation for review. Inputs are a positive real primary cubic satisfying the four trace laws in [Capacity §4](../../Papers/Capacity.md), and their [fifth trace consequence](../../AxisMoments/FifthFromRanks.md).

**Claim.** Every closed metric contraction of at most sixteen copies of the primary cubic has the same value on any two such tables. The required enumeration is included. Merely having a value for one named exceptional graph at each order would not on its own prove this assertion.

Run [coverage.py](coverage.py) with `python3 -B coverage.py`. It uses [higher_graphs.py](../../AxisMoments/higher_graphs.py) and its neighboring local dependency. No graph catalogue or supplied graph value is used in the deductions. The final two integers in the check are only regression tests after solving the equations.

## Reduction and coverage

Use $C=\sqrt3 f$. A closed contraction is a cubic multigraph after suppressing the metric wires. A metric circle contributes $d=196883$. Disconnected components multiply. The four trace rules remove a loop, digon, triangle or square, lowering the number of vertices. On a pentagon exchanging two external attachments changes sign modulo shorter contractions by the fifth trace consequence. Hence a pentagon with two adjacent external neighbors reduces immediately. Make their attachments consecutive to obtain a square. At girth five the five neighbors are distinct. Through order twelve some two must be adjacent, since otherwise ten edges would have to go into at most two further vertices. Girth six needs fourteen vertices by counting two levels from both ends of an edge.

For $n=14,16$ take a connected simple graph remaining after these reductions. Its girth $k$ is five or six, since girth at least seven would require $1+3+6+12=22$ distinct vertices around a root. Choose a shortest cycle and number it $0,\ldots,k-1$, with its distinct external neighbors $k,\ldots,2k-1$ in cycle order. Their distinctness follows since the shorter of the two arcs has length at most three, and a shared external neighbor would produce a shorter cycle.

Complete the first unfinished vertex, taking its remaining neighbors in increasing order. Number unseen vertices in order of discovery. Reject an added edge if the old distance is at most $k-2$, or an endpoint is already full. With $k=5$, also discard edges between the five external neighbors by the immediate reduction. An unfinished disconnected component is unnecessary. This is exactly the search in `generate`. Every graph under consideration has such a numbering, with repetitions harmless. The search then removes graphs with another immediately reducible pentagon and groups isomorphic graphs by explicit relabelings.

| Order | Seeded pentagon completions | Further immediate | Remaining pentagon classes | Seeded hexagon completions | Hexagon classes |
|---|---:|---:|---:|---:|---:|
| 14 | 72 | 46 | 2 | 1 | 1 |
| 16 | 1,924 | 1,292 | 12 | 5 | 1 |

For each remaining pentagon class the evaluator swaps attachments, recording the additive shorter terms and the sign. It terminates on reaching a short cycle or two opposite signs for the same class, the latter giving twice the desired value in terms of shorter ones. A failed search raises an error. The pentagon step runs before the corresponding order's hexagon is calibrated.

## Closing the last class

Use the overlap from [Fourth §4](../../AxisMoments/Fourth.md). Remove a six-cycle, leaving six attachments. Insert two pentagons sharing one edge, so each of the two outside paths has three attachment points. Sum over independently exchanging the first two attachments on each path. Expanding either pentagon first kills its alternating part. Equating the two evaluations eliminates the larger unexpanded graph. Every resulting term has at most $n$ vertices, because a five-cycle is replaced by at most three cubic vertices. Thus the only still unknown value is the single girth-six class at order $n$. The solver substitutes zero and one to find the slope, solves the resulting linear equation, then verifies the substitution. These are the outputs.

| Order | External order in canonical labeling | Slope | Scaled value |
|---|---|---:|---:|
| 14 | 0,1,4,2,10,6 | 54 | 157036919740266730200321584 |
| 16 | 0,1,4,2,10,5 | 54 | −170913791915360461996175833192 |

The value for unscaled $f$ is obtained by dividing by $3^{n/2}$. Only uniqueness matters for transferring identities. The overlap at order sixteen compares expansions of an eighteen-vertex auxiliary graph. It needs no eighteen-vertex value.

## Application to two weight-five zero modes

Use [ThroughFive §§3–5](../../Papers/ThroughFive.md). Regard $A_x,J_x$ as operators on the full skew space and put $C_x=156A_x-J_x$. The tensors are symmetric in their skew arguments and $C_x$ preserves both $N$ and $\mathcal L$. The $N$ diagonal block of a primary zero mode is $\Pi_N(C_x-146A_x)\Pi_N/4$. In a product of two of these blocks, before projecting the two external $N$ slots, one may therefore use
$$
 \frac1{16}\big(C_x C_y-146(C_x A_y+A_x C_y)+146^2 A_x\Pi_N A_y\big).
$$
The costs are at most $6,4,4,4$. The two extra vertices from an internal projector occur only in the last term. Hence each order in the commutator fits the budget $6+6+2+2=16$ for the squared error, assuming the other side also costs at most six before endpoint projection. The formula does not say that the two zero modes commute. In particular it does not identify the weight-six target or prove positivity of its Gram matrix by itself.
