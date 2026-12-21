# Turn five cubes together

Mark the midpoints of all 30 edges of a regular dodecahedron. Draw a line from the center through each mark. The opposite edge gives the same line, as does an edge of the dual icosahedron. The 15 lines divide into five sets of three, the face axes of five inscribed cubes. Each triple also gives an octahedron by marking both ends of each axis on a sphere.

Give each cube a three-cycle on its axes. Pick one axis in each of two different cubes, measure the acute angle between them and advance both by one place. Do it again.

**Exactly two choices of the five cycles make every pair visit all three angles.** In one choice the angles run

$$
60^\circ\longrightarrow36^\circ\longrightarrow72^\circ\longrightarrow60^\circ .
$$

The other choice reverses the arrows. This is a permutation of lines. Any rigid motion of the whole figure would preserve all angles.

![A cube and its tetrahedron in the dodecahedron, with the three successive angles between axes of two cubes.](FiveSolids.svg)

## The rule

Color the alternate corners of one cube to make a tetrahedron. Carry this choice around by rotations of the dodecahedron. The resulting five tetrahedra partition the 20 vertices. On each cube, look from any of its four colored corners towards the center. Cycle the three nearest face centers counterclockwise. The answer is independent of the colored corner.

Two cubes share one body diagonal. At each end of that diagonal exactly one of the cubes owns the colored corner. Looking down their common diagonal, the two cycles are therefore **opposite** rotations through 120 degrees. Relative to one cube, the other visits all three positions. This is why the angles change.

Reverse the rule on just one cube and it turns in step with each of its four companions. The 36 cross-pairs involving that cube keep their angle. More generally, reversing a set of $r$ cubes freezes $9r(5-r)$ pairs. This proves the uniqueness assertion once we verify the three angles.

## Why the parts fit

Put $\phi=(1+\sqrt5)/2$. Start with the cube $(\pm1,\pm1,\pm1)$ and add the cyclic shifts of $(0,\pm1/\phi,\pm\phi)$ to make the dodecahedron. The coordinate axes pass through midpoints of opposite edges. By duality they do the same for the icosahedron. A cube edge is a face diagonal of the dodecahedron. For the initial cube this follows directly from the coordinates. Any inscribed cube has the same circumradius and hence the same edge length. The only pairs at this distance are those face diagonals.

A cube uses exactly one diagonal per pentagon. Two different diagonals either cross or meet at a nonright angle. Rotating the initial cube about a pentagon supplies five cubes, exhausting the five diagonals there. A centered cube is determined by one edge. In the plane through the center perpendicular to the edge, its midpoint is one vertex of the square of parallel edge midpoints. So the five cubes exhaust the possibilities.

Each vertex lies in two cubes, as is seen by counting diagonals in one incident face. Two cubes cannot share two body diagonals, since that would give a common edge. Thus the four other cubes meet the first in its four body diagonals, one apiece. A face half-turn exchanges those four diagonals in pairs. The three half-turns give all three possible pairings. Each fixes just its own cube, so the fifteen axes are distinct.

The rotation group has 60 elements by counting directed edges. The stabilizer of the first cube therefore has 12. They are exactly the cyclic coordinate permutations and even sign flips, and preserve both alternate tetrahedra separately. Rotating either tetrahedron gives five. By vertex transitivity the resulting 20 corners use each vertex once. The even sign flips are transitive on the chosen tetrahedron, giving the same cyclic order at all four corners.

For a second cube, each axis through an edge midpoint is parallel to a cyclic shift of $(\pm1,\pm\phi,\pm\phi^2)$, by adding a corner of the initial cube to one of its dodecahedral neighbors. Its length in these coordinates is $2\phi$. Thus its three angles with the initial axes have cosines $1/(2\phi),1/2,\phi/2$. These are the required angles.

To fix the order, color $(-1,-1,-1)$ in the initial cube. The initial directions cycle $z,y,x$. Take the second cube through this diagonal. One of its axis directions is $(\phi^2,-1,\phi)$. Its opposite sense gives $(\phi,\phi^2,-1)$ next, then $(-1,\phi,\phi^2)$. The three angles with $z,y,x$ in succession are $60^\circ,36^\circ,72^\circ$. For this pair of cubes, a physical third-turn about their common diagonal advances the two cyclic orders by $(1,-1)$, and the rule advances by $(1,1)$. Together these generate all nine pairs of directions. Rotations of the dodecahedron take the ordered pair of cubes to any other, since the first cube's stabilizer permutes its four diagonals transitively.

## On five letters

Label the initial cube 0. At its four colored corners $---,++-,+-+,-++$, give the other cube the names $1,2,3,4$ respectively. In each row, an axis is named by its half-turn's action on the four other cubes. Read cyclically.

~~~text
0     12|34    13|24    14|23
1     02|34    04|23    03|24
2     01|34    03|14    04|13
3     01|24    04|12    02|14
4     01|23    02|13    03|12
~~~

For the sorted remaining letters $a,b,c,d$, take $ab|cd,ac|bd,ad|bc$ in order on even-numbered cubes and in reverse on odd ones. The first row is the action of the three coordinate half-turns. Rotations induce precisely the even permutations on the five cubes. Indeed their action is faithful since fixing all cubes fixes all four body diagonals of the first cube, and the image has index two. Transporting the first row by even permutations gives the alternating rule, since an odd permutation of four letters reverses the cyclic order on their three pairings.

Two half-turns with distinct fixed cubes have product of order three at angle 60 degrees and order five at either of the other angles. Thus each pair gets one turn of order three in each round of three.

## Extra game with a flag

The two compounds name every vertex by an ordered pair of cubes. Use the cube whose colored tetrahedron contains that vertex first. With the naming above, $(a,b)$ and $(c,d)$ are joined exactly when $a,b,c,d,e$ is an even permutation, with $e$ the unused letter. This follows by rotating the directed edge from $(-1,-1,-1)$ to $(0,-1/\phi,-\phi)$, which gives $01$ to $23$. The edge half-turn exchanges $a,c$ and $b,d$, fixing $e$.

Color every edge by its unused letter. Each face sees all five colors. Beginning on the indicated directed edge the two incident faces read $e,b,d,a,c$ and $e,a,c,b,d$. The script checks both lists. Antipodal flags have the same reading. To keep all 120 flags distinct, write $a,b,c,d,e$ when the next edge has color $a$, and $b,a,c,d,e$ when it has color $b$. Parity recovers the choice. All 120 permutations occur, and moving to the other face just swaps the first two entries.

## Replay

Run `python3 -B solid_axes.py` with assertions enabled. [The script](solid_axes.py) works in the ring of integer combinations of $1,\phi$. [The transcript](solid_axes.txt) includes all five cycles, the 32 direction assignments and the flag moves. The geometric rule explains how to choose simultaneous cyclic orders on five sets of three marks. The group calculation is in [One turn, five drawings](FiveSolids.md).

*AI-generated by GPT-6 (agent variant unverified) · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra (figure and links)*
