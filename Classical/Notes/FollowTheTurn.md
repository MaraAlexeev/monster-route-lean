# Follow a lattice state through triality

[Why the turn preserves multiplication](ThreePieces.md) · [Exact finite checks](check_triality.py) · [Classical investigation](../README.md)

**AI-generated derivation for review.** The three-way permutation is classical. Compare [Seysen, §§8.1–8.2, especially Lemma 8.2 and Table 5](https://arxiv.org/pdf/2002.10921#page=20). The aim here is to specify individual lines using products, independently of a convention for signs in a spinor basis.

## One example

Use the frame and rotation of [the construction](LeechReason.md). Write the perpendicular roots as $\alpha_1,\ldots,\alpha_{24}$, each of squared length two, oriented so that $h=\sum_i\alpha_i/4$ gives the sign cutting $V_N$ down to $V_L$. The original lattice is $\Lambda$ and the common subalgebra is $U=V_L^+$. Set

```math
x=h-\alpha_1,\qquad v_x=e^x+\theta e^x
```

where $\theta$ is the chosen lift of inversion. This is a state of weight two in $A$. The 24 partial energies are particularly informative. Since $(\alpha_1,x)=-3/2$ and $(\alpha_i,x)=1/2$ for $i>1$, they are

```math
(9/16,1/16,\ldots,1/16).
```

Each rank-one energy vector $\omega_i=\alpha_i(-1)^2\mathbf1/4$ is fixed by the turn. Indeed the current zero modes in its own copy preserve its conformal vector and the other copies commute. The rotated state lies in the twist and has to have exactly the same 24 energies. A twisted ground state uses $1/16$ in each position. The only extra half unit is in position one. Thus

```math
t(v_x)=\alpha_1(-1/2)\xi
```

for a nonzero twisted ground vector $\xi$. The calculation below determines its line. The twisted oscillator facts used here are the half-integer Fock decomposition and ground shift in [Abe, Dong and Li, §3](https://arxiv.org/pdf/math/0310425#page=15).

## The 49,152 ordinary lines

Let $D=\bigoplus_i\mathbb Z\alpha_i$. Since $D\subset N\subset D^*$, the quotient $N/D$ is a binary code. Its words $S$ are the subsets with $\sum_{i\in S}\alpha_i/2\in N$. Unimodularity gives $|N/D|^2=2^{24}$. Every word has size divisible by four since $N$ is even. No word has size four, since that would give another root. The all-ones word occurs since $2h\in N$.

Put $\varepsilon_i=-1$ on a word and $+1$ elsewhere. With $k$ any position put

```math
h_\varepsilon=\tfrac14\sum_i\varepsilon_i\alpha_i,\qquad
x_{k,\varepsilon}=h_\varepsilon-\varepsilon_k\alpha_k.
```

These are exactly the squared-length-four vectors of $\Lambda\setminus L$. Here are the details.

* The class of $h$ in $L^*/L$ has odd norm. The two even nonzero classes come from the two neighbors $N$ and $\Lambda$. Hence $h-\alpha_k$ lies in $\Lambda\setminus L$. The difference $h_\varepsilon-h$ belongs to $N$ and pairs integrally with $h$ since the word size is divisible by four. It belongs to $L$, as does $2\alpha_k$. This proves membership for every displayed vector.
* Conversely for $y\in\Lambda\setminus L$ the integers $2(y,\alpha_i)$ are odd since $\alpha_i-\alpha_1\in L$ and $2\alpha_1$ defines the sign. For squared length four their squares sum to 32. Thus one has absolute value three and the others one. This gives the displayed shape. Comparing $y$ with $h-\alpha_k$ shows that $h_\varepsilon-h\in N$, so the signs come from a word.

Global sign reversal pairs the words freely. Each opposite pair of momenta contributes a single inversion-even line. This gives $4096/2=2048$ lines per position, or $24\cdot2048=49152$ in total. No oscillator descendants occur at this weight in $A$, since the shortest nonzero Leech momenta already have weight two.

## Recognizing all three sets with products

Fix $k$ and restrict throughout this section to the joint partial-energy space with $9/16$ at $k$ and $1/16$ elsewhere. There are no zero-momentum states here. All ordinary momenta in this space have odd doubled pairings, so lie in the list above. All other states have exactly the oscillator at position $k$ on a twisted ground state.

For distinct $a,b$ away from $k$ put

```math
H_{ab}=\alpha_a(-1)\alpha_b(-1)\mathbf1\in U,\qquad
D_{ab}=4L(H_{ab}),\qquad L(u)v=u_1v.
```

On an ordinary line the eigenvalue of $D_{ab}$ is $\varepsilon_a\varepsilon_b$. On the twisted part it is zero. Indeed for $u=(\alpha_a+\alpha_b)/\sqrt2$ one has $H_{ab}=4\omega_u-2\omega_a-2\omega_b$. All three energies are $1/16$ there since the oscillator is perpendicular to those directions.

Thus on this space the square of **one** such operator projects onto the ordinary summand. Rotating the two axes of the product gives two more projections. With $r=t|_U$ they satisfy

```math
16L(H_{ab})^2+16L(rH_{ab})^2+16L(r^2H_{ab})^2=I.
```

Their respective images are the parts of $A,B,C$ in this space. They annihilate one another in pairs. This is a restricted identity. When the oscillator lies in position $a$ or $b$ the vanishing argument no longer applies.

The pair signs off $k$ determine the word up to global complement. First they determine all signs but one up to common reversal. Even parity then fixes the missing sign. Consequently eleven independent binary tests among these pairs suffice, since the quotient by complement has dimension eleven. Write their operators as $D_j$ and desired signs as $\sigma_j$. The operators commute on this space by their explicit action. For $P=D_1^2$, the rank-one projector is

```math
\prod_{j=1}^{11}\frac{P+\sigma_jD_j}{2}.
```

Replace each $H_{ab}$ by $rH_{ab}$, or by $r^2H_{ab}$, for the two corresponding twisted lines. This specifies them by products with known states of $U$ without choosing an extension of $r$ in the calculation. The existence of an extension, [proved separately](ThreePieces.md), is what guarantees the ranks and the cycle. For each $k$ the three squared operators in the resolution of the identity have rank 2048 each. Each eleven-factor product selects just one line. The two twisted ranks together give the full 4096-dimensional ground multiplicity. Summing over $k$, the three parts have dimension 49,152 each. The remaining dimension in weight two is $196884-3\cdot49152=49428$.

## From lines to vectors in at most three products

The eigenlines do not settle the relative signs. Here is a way to recover them using only weight-two multiplication once the lift is known to exist.

For two of the ordinary lines take representatives $x,y$ with $(x,y)=2$. Then $\mu=y-x$ lies in $L$ and has squared length four. Put $u_\mu=e^\mu+\theta e^\mu$. The ordinary lattice product gives

```math
L(u_\mu)v_x=c\,v_y,\qquad
t(v_y)=c^{-1}L(ru_\mu)t(v_x),\qquad c\ne0.
```

Indeed the matching exponentials have inner product $-2$, contributing the leading double pole, while the crossed terms have inner product $2$. The scalar $c$ is determined by the chosen lattice phases. The analogous formula for $t^2$ uses $r^2$.

There are two convenient moves with $(x,y)=2$. Change $k$ while holding the word fixed, or flip a weight-eight word (an octad) avoiding $k$. In the first case the difference is a sum of two signed roots, in the second a sum of eight signed half-roots. Both have squared length four.

**Any two lines are at most three moves apart.** To see this, every five positions lie in a unique octad. Delete one of those positions from the code. The resulting 4,096 words have minimum distance at least seven. Their disjoint radius-three balls fill all $2^{23}$ words since each has size $1+23+253+1771=2048$. Decode the indicator of the four remaining positions. Its nearest word has weight seven and contains all four, so restoring the deleted position gives the desired octad. Two octads through five positions would contradict minimum distance eight.

Represent the difference of the two sign words by the unique representative avoiding the starting $k$. Its possible sizes are $0,8,12,16$.

* For size 12 choose an octad through five of its positions avoiding $k$. Such a choice exists by fixing four positions and varying the fifth. Only one octad through those four can contain $k$, and it cannot cover the remaining eight positions. The intersection has size six, by even intersections and minimum distance eight. The difference is another octad avoiding $k$.
* For size 16 the complement is an octad. Through four positions of the 16-set there are five octads, disjoint outside those four. At most four can meet the complement since nonempty intersections have even size. One lies in the 16-set, whose remainder is also an octad.

Even intersections follow immediately from divisibility of word sizes by four. Thus two flips suffice at the initial position, then one change of position. The [short check](check_triality.py) verifies the bound for every starting position in a concrete code.

Fix the images of one ordinary reference vector in the two rotated lines by equality of their invariant squared lengths with the original. Both signs in each choice are possible. The four lifts differ by characters of the label plane, so the two reference signs are independent. The formulas above now determine the images of all 49,152 vectors under both turns. Path independence follows from the lift. Assigning a separate sign on every line would not justify preservation of products.

## One consequence for generation

The span of products $A_2 A_2$ equals $U_2$. For the oscillator part the squares $v_x\cdot v_x$ are nonzero multiples of $x(-1)^2\mathbf1$, since the two derivative terms cancel. At fixed $k$ averaging with the pair characters isolates the 276 off-diagonal entries. The characters are nontrivial and distinct because the code is self-dual (integrality and dimension 12) and has minimum distance eight. The unweighted averages as $k$ varies have diagonal patterns of ones with a nine at $k$. The matrix is $8I+J$, with $J$ the all-ones matrix, hence invertible.

The remaining basis lines in $U_2$ have momenta of squared length four in $L$. In half-root coordinates these are either two signed roots, or eight signed half-roots on an octad with an even number of minus signs. These are the only partitions of eight into squares compatible with code distance eight. The parity condition is the integrality of pairing with $h$. The first type is obtained by changing $k$. Every sign pair is available since the code projects onto any two positions. For the second type, the code restricts to all even words on the octad. Indeed the dual of that restriction consists of dual words supported there, precisely zero and the octad itself. Flip the octad with $k$ outside it. In either case the product of the two ordinary states gives the desired line by the same double-pole argument.

So the ordinary set of 49,152 lines generates the inherited weight-two algebra. Add just one of their rotated nonzero representatives in $B_2$. By the [Ising calculation](ThreePieces.md), transported by triality, multiplication by that representative maps $A_2$ onto $C_2$. Multiplication by one ordinary representative maps $C_2$ onto $B_2$. This gives the whole weight-two algebra.

All these statements concern the constructed Moonshine algebra. What would force the same structure in a hypothetical competing theory is open. [Reuse terms](../../LICENSING.md).
