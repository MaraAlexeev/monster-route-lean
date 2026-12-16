# One edge rules out rank eight

*AI-generated classical proof proposal · 16 December 2026 · For independent review*

[Local spectra](OppositeCube.md) · [Shortest check](one_move.py) · [Separate count](one_edge.py) · [The original flag](FromFlag.md)

We use the ternary action and line equations of [CalculatedSign §1](CalculatedSign.md#1-statement-and-assumptions), omitting the comparison of two calculated stars. The input from [OppositeCube §§1–4](OppositeCube.md) is the following. On $T$ the three commutators $q_i(D)$ at $i=1,3,9$ for the line $D=\{0,1,3,9\}$ agree. Their common value $Q$ is an involution commuting with all point pairs. Its positive dimension on each 24-dimensional point character space is zero or eight, the same on every space. The three corresponding calculated stars for $D$ fix the positive space pointwise.

**Claim.** The dimension is zero. If it were eight, a particular edge on one cube would join two one-dimensional spaces with opposite signs for a star. Yet the operation along the edge commutes with that star.

![Two intersecting lines and the signs forced at the ends of one edge](../../Papers/figures/crossing-sign.svg)

## 1. How to test a reading

Use [the cube coordinates](CalculatedSign.md#4-eight-commuting-signs-on-one-cube), with directions $1,3,9$ in increasing order of significance. The [opposite-vertex argument](OppositeCube.md#4-all-cubes-including-the-case-of-eight-positive-directions) has shown that the eight sign matrices $K_j$ commute on every cube. Each nonanchor star acts by the product of the four signs on the face through the vertex perpendicular to its direction.

Suppose the positive dimension is eight. In a common eigenbasis, each vector gives an eight-bit integer $u$ with bit $j$ equal to one if $K_j$ is negative. The sign of $Q$ is the parity sign of $u$. Every cube has 16 point characters and 16 copies of the same product of all eight $K$ on the tensor side. Thus among the 24 strings of each cube **exactly eight are even**, counting multiplicities. Each even string has even parity on every face because the corresponding stars fix it. These are precisely the 16 affine functions on the binary cube. Indeed the face equations determine all values from the value at zero and its three neighbors, and all affine functions satisfy them.

The reading of $u$ at vertex $j$ is the four-bit integer

$$
r_j(u)=u_j+2u_{j\oplus1}+4u_{j\oplus2}+8u_{j\oplus4}.
$$

On the even space $S_d$ these bits give the signs of $p_{12},p_{12}p_1,p_{12}p_3,p_{12}p_9$. For cube $b$, the block $d$ at vertex $j$ is $b$ exclusive-or the $j$th entry of $(0,1,4,5,256,257,260,261)$. Let $m_d(r)$ count the given symbols with reading $r$ in $E_d$. Each reading can occur at most that often. At a regular vertex $E_d=S_d$, so its count is exact.

**Reserve one copy and count what can still fit.** Pick any candidate string $u$ with the required reading. Discard it if any one of its eight readings is absent. Otherwise, subtract one from the count for that reading at each vertex. For each affine string $a$ the least remaining count among its eight readings bounds its remaining multiplicity. Add these 16 bounds, including one extra if the reserved $u$ is itself affine. This gives an upper bound for the number of even strings. If it is below eight then $u$ is impossible.

Here are the full results for the three regular blocks we use. Each alternative in the third column is followed in parentheses by its upper bound. The [short checker](one_move.py) tests at most 256 strings per row.

| Block | Reading | Candidates and bounds | Only possible string |
|---:|---:|:---|---:|
| 434 | 8 | 1 (5), 7 (7), 11 (6), 13 (6), **15 (10)**, 131 (7), 133 (7), 137 (7), 143 (6) | 15 |
| 735 | 4 | 35 (6), **51 (8)**, 67 (5), 115 (6) | 51 |
| 1997 | 0 | 7 (6), 19 (6), 21 (5), **22 (8)** | 22 |

## 2. The edge and its two signs

On cube 178 the block at vertex 4 is $178\oplus256=434$. Reading 8 occurs there once. The first row forces string 15.

Follow one eigenvector with string 15. At vertices 1 and 5 its readings are 7 and 8. Both blocks are regular and each reading occurs just once. Hence the corresponding lines in the spaces $S_d$ are the short coordinate lines numbered 53442 and 59568, starting at zero in [the flag ordering](fromflag.py).

There is a small drawing behind the numbers. Take line $L_8=\{1,5,6,8\}$ and the outside point 2. The five points give coefficient index $179$. The line $L_7$ through 2 and 6 meets $D$ at 9. Adding 9 gives $435$. In the [singleton notation](FromFlag.md), the two coordinate lines are spanned by $W_{179,L_7}$ and $W_{435,P_1}$. These are indices of sums of code rows.

The operation $x p_9 x^{-1}$ carries the first line onto the second. Indeed $x$ takes $S_{179}$ to $H_{179}$, $p_9$ moves to $H_{435}$ by the identification used for the common eigenbasis, and $x^{-1}$ returns to $S_{435}$.

Consider $e=e_1(D-2)$. It commutes with $x=P_0D$ and $p_9=P_0P_9$, since its omitted point is 1, on $D$, and both point switches avoid 1. In particular the other three points of $D-2$ are $11,12,7$, all off $D$. If $e$ acts by signs on these two coordinate lines, the signs must agree.

Since $e=e_3(D)^{U^2}$, apply $U^{-2}$ to each coordinate line and evaluate $e_3(D)$ in the original frame. The sign of the rotation on a basis vector does not affect the line. The data are

| Original label | Rotated label | Block | Cube | Vertex | Reading | Only possible string |
|---:|---:|---:|---:|---:|---:|---:|
| 53442 | 66790 | 735 | 730 | 3 | 4 | 51 |
| 59568 | 97069 | 1997 | 1736 | 7 | 0 | 22 |

For each rotated cube the list of available affine places is exactly $15,51,85,105,153,165,195,255$. All eight are required. Subtract their readings from the eight blocks. An odd string can occur only if its readings still have positive counts everywhere. This gives the last column, including the affine strings already used. Both rotated blocks are regular. In block 1997 reading zero has multiplicity **two**, but both copies must have string 22, so the star acts by the same sign on the entire reading space.

By the face formula, the face for point 3 at both vertices consists of $2,3,6,7$. String 51 has no ones there and string 22 has one. The two signs are opposite. This contradicts the commutation along the edge.

It follows that $Q=-I$ on $T$. Rotation gives this result on every line. The argument has used no point commutator on the rest of $E$. Continue with [the tensor calculation after rank eight is excluded](OppositeCube.md#5-after-excluding-rank-eight).

## 3. A second way to check the first row

For each affine string put down as many copies as its smallest count $m_d(r_j(u))$ over the eight vertices permits. On cube 178 the resulting list is

$$
0,\ 0,\ 15,\ 51,\ 85,\ 105,\ 153,\ 165,\ 195,\ 255.
$$

At least eight of these ten places are needed. At vertex 4, block 434 is regular and reading 8 occurs once. The only affine string giving it is **15**. Each odd alternative excludes 15 and two other places. The table gives two such exclusions. An entry $(a,j)$ means the alternative and string $a$ use the same reading at vertex $j$, where it has multiplicity one.

| Odd alternative | First exclusion | Second exclusion |
|---:|:---:|:---:|
| 1 | $(105,0)$ | $(85,1)$ |
| 7 | $(195,1)$ | $(165,2)$ |
| 11 | $(195,0)$ | $(153,2)$ |
| 13 | $(165,0)$ | $(153,1)$ |
| 131 | $(195,0)$ | $(51,2)$ |
| 133 | $(165,0)$ | $(85,1)$ |
| 137 | $(105,0)$ | $(153,1)$ |
| 143 | $(195,5)$ | $(165,6)$ |

That would leave at most seven places. So string 15 occurs.

The [separate count](one_edge.py) verifies these exclusions and the two rotated readings. A [longer proof](RankEight.md) excludes three strings directly. Both use the same flag data. Run with Python 3.10 or later and NumPy.

~~~sh
python3 -B one_move.py
python3 -B one_edge.py
~~~
