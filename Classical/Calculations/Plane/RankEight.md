# Two lines exclude rank eight

*AI-generated classical proof proposal · 16 December 2026 · For independent review*

[Previous calculation](OppositeCube.md#4-all-cubes-including-the-case-of-eight-positive-directions) · [Finite check](rank_eight.py) · [Consequence](OppositeCube.md#5-after-excluding-rank-eight)

This is a second count for the [single-edge contradiction](OneEdge.md). Both use the same coordinates. Two lines meet at point 1. On the first line a move carries one short coordinate to another. On the second line the star omitting 1 commutes with that move, so it must give the two coordinates the same sign whenever it acts by signs on them. **Rank eight would force opposite signs.**

## 1. The ten available places

Use the hypotheses and conclusions of [OppositeCube §§1–4](OppositeCube.md). We have yet to exclude positive rank eight per tensor character. Suppose it occurs. Then every cube in every rotated frame must have eight even words among its 24 simultaneous eigenvectors, counted with multiplicity. Indeed the tensor cube contains sixteen whole point characters and also sixteen copies of the common 24-space, with the same product of the eight signs on each copy. The positive eigenspace consists of the even words. All six face parities of each such word are zero.

Number the vertices $j=0,\ldots,7$ by the three bits for points $1,3,9$, starting at the low bit. For a cube of base $b$ the block index $d_j$ is $b$ with the corresponding bits of values $1,4,256$ flipped. Encode a sign word $u$ by its integer with bit $j$ recording a minus sign at vertex $j$. Its four-bit reading there is
$$
r_j(u)=(u_j,u_{j\oplus1},u_{j\oplus2},u_{j\oplus4}),
$$
again starting at the low bit. Let $m_{d,r}$ count the dimension of the given even block $E_d$ at reading $r$. Since $S_d\subseteq E_d$, a word can occur at most
$$
\min_j m_{d_j,r_j(u)}
$$
times. At a regular vertex $S_d=E_d$, so every reading must be filled exactly.

Take the first line $D=\{0,1,3,9\}$. On cube 178 the only even words of zero face parities with positive bounds are

| Word | 0 | 15 | 51 | 85 | 105 | 153 | 165 | 195 | 255 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper bound | 2 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

This gives ten places. We will rule out words 15, 51 and 105.

## 2. The move on the first line

Let the second line be $H=D-2=\{11,12,1,7\}$ and put $g=e_1(H)$. This star commutes with $x=P_0D$, $p_3=P_0P_3$ and $p_9=P_0P_9$. In fact the leaves in its defining diagram are $11,12,7$, off the first line, and its center $H$ misses $0,3,9$.

By [the definition of the cube bases](CalculatedSign.md#4-eight-commuting-signs-on-one-cube), $x$ carries $S_{d_j}$ to the corresponding tensor space $H_{d_j}$. In these tensor coordinates $p_3$ and $p_9$ flip vertex bits 2 and 4 respectively, leaving the 24 coordinates unchanged. Thus $x p_3 x^{-1}$ or $x p_9 x^{-1}$ takes the copy of a simultaneous eigenvector in $S_{d_j}$ to the copy of the same vector at the indicated neighboring vertex. Both moves commute with $g$.

For each proposed word start at vertex 1. In each of the six bins below the ambient dimension on the first line is **one**. The indices in the fourth column identify those short coordinates in [the original ordering](fromflag.py), counted from zero. To read $H$ as $D$, take them back by $U^{-2}$. Point 1 becomes point 3.

| Word | Point operation between $x$ and $x^{-1}$ | Vertices | Short indices | Second-frame $(d,r)$ at start and end |
|---:|:---:|:---:|:---|:---|
| 15 | $p_9$ | $1\to5$ | 53442, 59568 | $(735,4)$ and $(1997,0)$ |
| 51 | $p_3$ | $1\to3$ | 53446, 53520 | $(1999,4)$ and $(733,0)$ |
| 105 | $p_9$ | $1\to5$ | 53436, 59570 | $(2012,4)$ and $(975,0)$ |

## 3. The signs on the second line

All six second-frame blocks are regular. On each of their cubes the table of even bounds is the one in §1 with word 0 removed. The remaining eight words must occur once each. Subtract their readings from the ambient counts at every vertex.

* At all three starts, reading 4 has dimension one, filled by even word 51. Hence $g$ acts positively.
* At blocks 1997 and 975, reading 0 has dimension two. Among the odd words whose eight readings still have room, only word 22 supplies this reading.
* At block 733, reading 0 also has dimension two. This is vertex 3 of cube 728. At regular vertex 4 of that cube the remaining count of reading 7 is two. Only odd word 112 supplies it, and both copies give reading 0 at vertex 3.

The sign of $g$ is the parity on the face through the vertex perpendicular to the middle bit, since the omitted point now has label 3. Word 22 at vertex 7 and word 112 at vertex 3 each have odd parity on this face. Thus $g$ acts negatively at all three ends, on the entire indicated reading in each case.

An invertible map commuting with $g$ cannot take a positive vector to a negative one. Each row therefore excludes its proposed word. The first cube has at most seven places left for eight even words, a contradiction. The positive rank is zero.

The [checker](rank_eight.py) reads only the given coordinates and rotation. Every list in §3 can be obtained by inspecting at most 256 words. Run it in this directory with Python 3.10 or later and NumPy.

~~~sh
python3 -B rank_eight.py
~~~
