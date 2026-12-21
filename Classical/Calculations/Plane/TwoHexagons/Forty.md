# Forty drawings from one board

[Six beads](SixBeads.md) · [The full binary graph](CubeGraph.md) · [Replay](forty_board.py) · [Transcript](forty_board.txt)

Fix two cubes. On the other three, write one of three letters in each place. Join two different words when they **agree in at least one place**. These 27 words form a board.

**A local rule with a unique answer.** In a connected simple graph, suppose the neighbors of every point form this board, including all its edges and nonedges. Then the graph has exactly 40 points. Its edges determine 36 different switches, with no switch labels needed as input. A triangle of switches can return the drawing with two cubes exchanged.

## Draw the answer

Start with a point $o$ and its board. Use letters $0,1,2$ and calculate modulo three. Add four columns of three points, indexed by the four body diagonals of a cube. Write $d=(1,\pm1,\pm1)$ for a direction and $c=0,1,2$ for the position in its column.

* Join $o$ to its board only.
* Join $(d,c)$ to every board word $a$ except those on the plane $d\cdot a=c$.
* Join two column points exactly when their columns differ.

To see the same board at every point, use the quadratic form

$$
q(x,u,v)=x\cdot x+uv,\qquad x\in\mathbb F_3^3.
$$

The following are all the nonzero zeros up to sign. Join two when their polar product $b(y,z)=q(y+z)-q(y)-q(z)$ is nonzero.

$$
o=(0,1,0),\quad w(a)=(-a,-a\cdot a,1),\quad p(d,c)=(-d,c,0).
$$

For example $b(w(a),w(a'))$ is minus their Hamming distance modulo three. This gives the drawing above. For adjacent representatives $y,z$, the line they span contains a unique direction of norm one, represented by $r=y+b(y,z)z$. Reflection $s_r(t)=t-b(t,r)r$ exchanges the two endpoints up to sign. These maps are isometries, so connectedness gives the same board everywhere.

## Why no other graph fits

Call two board words one or two steps apart when they differ in one or two coordinates, respectively. These types are intrinsic. They have 13 or 11 common board neighbors, by counting the words differing everywhere from both. In the whole graph the two numbers count common neighbors of all three corners of a triangle. Thus all three corners see the same type.

Fix $o$ and a point $x$ at graph distance two. Write $A$ for their common neighbors in the board at $o$. At any $y\in A$, in the board at $y$ we can name $o,x$ by $000,111$. Their common neighbors there are the 12 words containing both 0 and 1. Three are one step from $000$, nine are two steps away. By the triangle test these are precisely the counts of one-step and two-step neighbors of $y$ inside $A$ in the board at $o$.

**The little calculation.** On a board let $P$ have entries $3,-1,1,0$ in order of Hamming distance $0,1,2,3$. Each line of three words obtained by varying one coordinate has sum one in every column. Also $P^2=9P$, by multiplying

$$
3P=J_{27}+(3I_3-J_3)^{\otimes 3}
$$

where $J$ has all entries one. For $a=1_A$, the previous count gives $(Pa)_y=3-3+9=9$ at every $y\in A$. But $\|Pa\|^2=9\langle a,Pa\rangle=81|A|$. The points of $A$ already use the entire squared length. Hence $Pa=9a$ everywhere. Every coordinate line meets $A$ in $|A|/9$ points. A member of $A$ has three one-step neighbors in $A$, so each of its three lines contains two points of $A$. Thus $|A|=18$.

The nine omissions meet every coordinate line once. Such a set is the table of a Latin square of order three. There are at most twelve, since the first row has six choices, the second has two derangements, and the third is forced. The twelve planes in the drawing all work.

There are $27\cdot8/18=12$ points at distance two. None can duplicate a plane. Indeed, for $y\in A$ look in the board at $y$. There $o=000$ and $x$ is a word with no zeros. Which of the six one-step neighbors of $000$ are adjacent to $x$? Exactly the three that copy one of its entries. These recover $x$. By triangle type these three are just the one-step neighbors of $y$ in $A$ in the board at $o$.

Parallel distinct missed planes give nonadjacent outside points. Take $y$ missed by neither. On each line through $y$ the two planes omit different words. The two triples of one-step contacts just described are disjoint. So in the board at $y$ the outside points disagree everywhere. Finally, any neighbor of $x$ outside $A$ is adjacent to some member of $A$, since both sets of 18 points in its 27-point board must intersect. This leaves no farther points. Each $x$ has nine neighbors outside the board at $o$, so it must see all nine points in other columns. This proves uniqueness.

## The switches can be read off the paper

Across an edge exchange the two ends and fix the six common neighbors that make triangles of type 13. There is exactly one graph symmetry doing this. With the edge named $o,000$, the reflection above is $(x,u,v)\mapsto(x,-v,-u)$. In plain words,

* exchange $o$ and $000$,
* leave words of weight one alone,
* negate words of weight two,
* exchange $d$ with $(d,-1)$ and $-d$ with $(d,1)$,
* leave the four column points of level zero alone.

Weight counts nonzero letters. Every edge has this description in suitable board coordinates, since independent permutations of the three letters in any slot preserve the board and permute its twelve Latin squares. For uniqueness, a difference would fix the center, the word $000$ and all six one-step neighbors of that word. The board recovers its one-step graph by the counts 13 and 11. Distances in this one-step graph from the seven fixed words recover each coordinate of every word. The twelve omitted planes then recover the outside points as well.

There are $40\cdot27/2=540$ edges. Each switch exchanges 15 pairs, all adjacent by the rule. To see that each of those pairs recovers this same switch, note that its two vectors span the reflecting direction as well. Thus there are 36 switches.

## The three moving cubes

In the binary planes use letters $0,1,2$ for the three nonblank axes in each slot. A sum of two different axes is the third. Marks on three slots occupy one or all three slots. The 36 marks have the following ternary representatives, up to sign, where $e_i$ are the three unit vectors.

$$
\begin{array}{ll}
\text{one axis }a\text{ at }i &(e_i,-a,0),\\
\text{three axes }a=(a_1,a_2,a_3)&(-a,1-a\cdot a,1).
\end{array}
$$

These exhaust the norm-one lines. On distinct marks their polar product is nonzero exactly for an odd number of disagreements at jointly occupied slots. In particular for triples it is two minus their Hamming distance modulo three. Reflection sends the second mark to the binary sum when that count is odd. For example for two triples differing once the difference represents the remaining axis in that slot, and for three differences the sum represents the third letter in each slot. The one-axis cases reduce to replacing $b$ by $-a-b$ in the indicated slot. Thus the geometric switches are the actual binary changes.

At a null line take the nine perpendicular marks. At $o$ these are the three original triangles of axes. Reflections transport these triangles everywhere. For adjacent points exactly three axes survive, one per triangle, as is immediate at $o$. At nonadjacent distinct points none survive. This also shows all drawings are distinct. These 40 exhaust the orbit on three slots because their family is closed under every mark and connected by the three-slot changes.

## What comes back around a loop

With an actual vector chosen on the starting line, at each step choose the representative at the far end whose polar product with the current vector is $-1$. This is exactly the image of the current vector under the edge reflection.

For a triangle $o,w(0),w(a),o$ the loop sign is positive for one nonzero letter of $a$ and negative for two. The same sign gives the **parity of the permutation of the three cubes**. Here is a verification. Write $R_a$ for reflection at the triple $a$. The middle switch is $R_0R_{a'}R_0$ with $a'=a$ in weight one and $a'=-a$ in weight two, by the paper rule. The return is $R_aR_0R_{a'}$. Its effect on the three slots is read on $o^\perp/\langle o\rangle$, where the slots give the three coordinate lines. In weight one the return is a single-axis reflection fixing all three lines. In weight two substitution gives $x\mapsto x-(x\cdot a)a$, exchanging precisely the two occupied coordinate lines.

This proves that triangular loops already generate the whole board stabilizer. A weight-one triangle gives a letter transposition in one slot. Taking its images under independent renamings gives every such transposition. Weight-two triangles provide all slot transpositions. Conversely a symmetry fixing $o$ permutes the three one-step directions at $000$ after moving its image back to $000$, and can only exchange the two neighbors in each direction. We proved that fixing these neighbors kills the symmetry. The full graph symmetry group therefore has order $40\cdot6^4=51,840$, generated by the edge switches alone.

The sign rule holds for every loop. One can cut any loop into triangles. First replace every edge between column points by a path via a shared board neighbor. Next eliminate each visit to a column point by routing through its 18 board neighbors. Their induced graph is connected, since each has 12 neighbors there. What remains lies in the cone on the board. Both transport signs and permutation parities multiply under these cuts.

## What fails in a weaker test

It is insufficient to ask for 40 vertices, 27 neighbors at each, and 18 common neighbors of every pair of different vertices. Take the 40 lines in a four-dimensional ternary space with nondegenerate alternating form, joining pairs with nonzero pairing. Each orthogonal hyperplane has 13 lines and two such hyperplanes meet in four, giving those same counts. In a neighborhood, adjacent pairs have 9 or 12 common neighbors, missing the required triangle types. The calculation is in [turns.py](forty_board.py).

These results concern three active slots and two fixed ones. They do not show that different such 40-point drawings glue consistently, or that the seventh direction in the larger switch problem is forced.

*AI-generated by GPT-6 (agent variant unverified) · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra (editing and links)*
