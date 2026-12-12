# Recovering the Leech lattice from multiplication

[The 24 coordinates](OneToTwentyFour.md) · [Counting the common lines](SharedFrames.md#6-counting-the-frames) · [Exact arithmetic](one_to_twenty_four.py)

**Proposed classical derivation for review · 12 December 2026.** The lattice and code are classical. The question here is where their coordinates and constraints come from if the input is the multiplication in a theory with no currents.

Assume the [central charge 24 hypotheses](OneToTwentyFour.md#statement-and-a-test-using-only-multiplication) and one full symmetric matrix table $J$. Its coordinate space is Euclidean of dimension 24. We use the [common lines and frames](SharedFrames.md) derived there. No identification of the ambient theory with Moonshine enters the calculation.

## 1. A short route through sphere packing

For each common line record both signs of the unit vector $u$ representing its matrix $D=2uu^t$. This gives 196,560 **distinct** points. To measure angles, fix one direction $u$ and multiply by the rank-one projection $e_u$.

On the complement of all the common lines in $J^\perp$, the only energies are $1/16$ and $9/16$. Their multiplicities are constant as the coordinate varies, by continuity. Across an orthonormal frame each joint pattern has exactly one large entry. Thus the 98,304 remaining dimensions give multiplicities 94,208 and 4,096. This accounts for **every** occurrence of these two energies in [the six-column count](SharedFrames.md#6-counting-the-frames).

Removing those two columns, and recalling that energy one had count zero, leaves the following angles to other lines.

| Energy $2(u,v)^2$ | $0$ | $1/8$ | $1/2$ |
|---|---:|---:|---:|
| $\lvert(u,v)\rvert$ | $0$ | $1/4$ | $1/2$ |
| Number of lines | 46,575 | 47,104 | 4,600 |

The points are therefore the centers, after doubling, of 196,560 nonoverlapping unit spheres touching a central unit sphere. The [uniqueness theorem of Bannai and Sloane](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/uniqueness-of-certain-spherical-codes/DC891B62D2C6DE939B3FAAD16EF91B75) identifies this configuration with the shortest vectors of the Leech lattice, up to scale and orthogonal coordinates.

## 2. The binary code in a shared frame

Here is a second calculation which makes the sign restrictions explicit. Write $\Gamma=\{\pm 2u\}$ over all the lines and $L=\operatorname{span}_{\mathbb Z}\Gamma$. The angle table gives integral pairings and each generator has squared length four. Hence $L$ is even and integral.

For any unit direction $w$, the complementary 98,304 dimensions contribute $8192,1664$ to the first two traces of multiplication by $e_w$. Subtract these from $16382,3554$ on $J^\perp$. Rescaling the directions gives, for arbitrary $b$ and choosing just one of each pair $\pm\gamma$,

$$
\sum_\gamma(\gamma,b)^2=16380\|b\|^2,\qquad
 \sum_\gamma(\gamma,b)^4=7560\|b\|^4 .
$$

In particular the vectors span. For any nonzero $b\in L^*$ the fourth powers dominate the squares term by term. Thus $\|b\|^2\ge13/6$, excluding roots even in the dual.

Choose one of the shared frames of $J$ and write $\gamma=a/\sqrt8$. The energy along coordinate $i$ is $a_i^2/16$. At each frame point the [five-value spectrum](SharedFrames.md#7-why-the-rest-of-the-theory-matters) applies. Hence $a_i$ is an integer of absolute value at most four. All vectors with two nonzero entries $\pm4,\pm4$ occur by the bisection of each pair of positions in the frame. Their pairings with any $a/\sqrt8$ give $(\pm a_i\pm a_j)/2$. Thus every vector has a common parity in all positions. Since $\sum a_i^2=32$, the only absolute shapes are

$$
(4^2,0^{22}),\qquad (2^8,0^{16}),\qquad (3,1^{23}) .
$$

In the even case the apparent extra possibility of one 4 and four 2s is excluded by the energy-one count. At each position the 69 energy-one states include 23 matrix tangents. The remaining 46 common lines are already the two bisectors for each of the 23 other positions. No more 4s are available.

At each position the 6,144 states of energy $9/16$ include 4,096 in the complement of the common lines. Hence there are 2,048 common lines with a 3 at that position, giving **4,096 signed vectors**. Change the coordinate orientations so one such numerator is $a_0=(-3,1,\ldots,1)$. Pairing with it shows that every numerator $a$ of a vector in $L$ satisfies

$$
\sum_i a_i\equiv4m\pmod8,\qquad a_i\equiv m\pmod2 .
$$

Let $L_0$ consist of the even numerators in $L$, still scaled by $1/\sqrt8$. Define

$$
C=\{(a/2)\bmod2:a/\sqrt8\in L_0\}\subset\mathbb F_2^{24}.
$$

Integrality makes $C$ self-orthogonal, and evenness makes every weight divisible by four. Thus $\dim C\le12$. The 4,096 signed odd numerators with 3 in the first position in absolute value are distinct modulo four, since the two signs at each prescribed absolute value have different residues. Subtract $a_0$ from each. Their images in $C$ are distinct. Therefore **$\dim C=12$**.

The kernel in $L_0$ consists exactly of the multiples of $4/\sqrt8$ with integer coefficients of even sum. The congruence forces that sum condition, and the two-position generators span the kernel. Thus a nonzero word of weight four could be lifted to a numerator with just four entries $\pm2$, adjusting one sign if the kernel parity requires it. This would give squared norm two, already excluded. Words of weight eight occur by the remaining shape count. We obtain a doubly even self-dual binary code with parameters $[24,12,8]$. Puncturing one position gives the $[23,12,7]$ Golay parameters. By [uniqueness of the Golay code](https://www.sciencedirect.com/science/article/pii/0012365X75900473) and restoring the parity bit, $C$ is the extended binary Golay code up to coordinate permutation.

For completeness, the kernel has covolume $2(\sqrt2)^{24}=2^{13}$. The code contributes index $2^{12}$ and adjoining $a_0/\sqrt8$ contributes two. Thus $L$ is unimodular. The congruence and the condition $((a-m\mathbf1)/2)\bmod2\in C$ describe it exactly, by the kernel calculation and $a_0\equiv\mathbf1\bmod4$. These are the extended Golay code and Leech coordinate rules. Compare [Harvey and Moore, Appendix B](https://arxiv.org/pdf/1712.07986#page=24).

## 3. A sharp restriction on signs

Negating a set of coordinates preserves $L$ exactly when its indicator is a word of $C$. Necessity follows by applying the change to $a_0$. For sufficiency, even numerators retain their binary word, and odd numerators change their word by the given indicator. In either case the sum over the changed positions is divisible by four by self-orthogonality and divisibility of word weights by four. Thus the sum condition modulo eight is preserved.

This leaves 4,096 coordinate sign patterns on the lattice, of which opposite patterns agree on the matrix table. For a symmetry of the entire theory preserving that table, preservation of these common lines is necessary. The calculation by itself supplies no lift of those sign patterns to all states.

**Follow-up.** The [sign calculation](FrameSymmetries.md#4-exactly-which-signs-extend) realizes the code signs simultaneously on two tables and determines the image on the three tables. The [commutator calculation](FrameSpaces.md) explains why the image does not split.

[Licenses and reuse](../../LICENSING.md)
