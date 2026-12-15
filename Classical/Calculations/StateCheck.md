# Same energy counts and different numbers of accessible states

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

**Research proposal for review, 15 December 2026.**

**At charge 24, see §7 for a positive test independent of the examples.** Split the weight-two primaries in two. Compare the weight-three outputs from pairs in different parts to the outputs from pairs in the same part. Zero intersection forces one of the two signs to respect multiplication. A small intersection suffices for a nearby dimension under the earlier quantitative estimates. It remains open whether the required split exists.

The sharp question here is whether one can read the rank of the first interaction from all the energy counts, even after adding the first two traces of its Gram matrix. For unitary holomorphic theories with no currents, in general one cannot. **The examples have central charge 40.** They do not contradict the special equality at 24.

I get two inversion orbifolds with the following counts. The full graded dimensions agree at every weight, including the separate dimensions of the original and added sectors. Write $B=V_2$ and use real orthonormal bases. Set
$$
w(a,b)=a_{(0)}b-\tfrac12 D(a_{(1)}b),\qquad
R=w^*w\quad\text{on }\bigwedge^2 B
$$
with determinant metric and $D=L_{-1}$.

| Quantity | Code FF | Code 3F9 |
|---|---:|---:|
| Weight one | 0 | 0 |
| Weight two | 20,620 | 20,620 |
| Weight three | 86,666,240 | 86,666,240 |
| Dimension reached by $a_{(0)}b$ | 19,551,232 | 19,627,008 |
| Rank of $R$ | 19,530,612 | 19,606,388 |
| $\operatorname{tr} R$ | 41,220,360 | 41,220,360 |
| $\operatorname{tr} R^2$ | 164,866,896 | 164,866,896 |
| $\operatorname{tr} R^3$ | 1,364,556,576 | 1,364,458,272 |

The mechanism is explicit. The two codes have the same counts of pairs and triples of eight-element words by intersection pattern. The sums of pairs of these words occupy **74 more** twelve-element supports in the second code. Each extra support accounts for 1,024 independent output lines. Only the lopsided distribution of multiplicities distinguishes the two ranks.

There is a stronger proposal in §§4–5. Their full formal vacuum functions through genus three agree. Genus four distinguishes them using weight two alone. This deserves a separate check, especially the reduction with six twisted inputs. **The table and the state-count obstruction in §§1–3 do not need that proposal.**

Run [state_check.py](state_check.py) with `python3 -B state_check.py` here. It uses only the standard library. It checks the binary data, counts, matrix arithmetic and the two modular ranks used below. It does not verify the VOA steps.

## 1. The two theories

Use two blocks of 20 bits numbered from zero in each block. Let $C_0$ have binary basis $(e_j,\operatorname{rot}_j(\mathtt{98f}))$, where the second entry is the indicated hexadecimal word in 20 bits cyclically shifted towards higher bits by $j$. The rows have weight eight and are orthogonal over the binary field. Thus $C_0$ is doubly even and self-dual. For $x$ equal to hexadecimal FF or 3F9 in the **first** block, put
$$
C=(C_0\cap x^\perp)+\langle x\rangle.
$$
In both cases $x$ has weight eight and lies outside $C_0$. The same two properties follow for $C$. Here are the enumerated weight counts.

| Weight | 0 | 8 | 12 | 16 | 20 | 24 | 28 | 32 | 40 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Both | 1 | 285 | 21,280 | 239,970 | 525,504 | 239,970 | 21,280 | 285 | 1 |

Take orthogonal $b_i$ of squared length two. The following is the rank-40 version of the [code neighbor construction](../Notes/InversionSigns.md#checks-and-controls), with one parity change.
$$
N=\{\tfrac12\textstyle\sum t_i b_i:t\in\mathbb Z^{40},\ t\bmod 2\in C\},\quad
K=\{v(t)\in N:\textstyle\sum t_i=0\bmod 4\},\quad
h=\tfrac14\textstyle\sum b_i,\quad L=K\cup(h+b_1+K).
$$
Here $v(t)$ denotes the displayed vector in $N$. Double evenness gives even norms in $N$ and self-duality gives covolume one. For $v(t)\in N$ the sum of the $t_i$ is even, so $K$ has index two. We have $(h,v)=\sum t_i/4$, $2(h+b_1)\in K$ since the all-one word belongs to $C$, and $(h+b_1)^2=8$. These facts give even unimodularity of $L$. The added coset has all odd quarter coordinates and squared lengths at least five. The only roots of $N$ are $\pm b_i$, all excluded from $K$. Thus $L$ has no roots.

Both lattices have identical ordinary theta series. Indeed the one-word weight counts determine the coordinate counts in each coset, including the restriction on the total sum modulo four. Equivalently use $z_i$ in units $b_i/4$, with $z=2t$ or $z=1+2t$ and sums of $t$ congruent to zero or two, respectively. The shift by $b_1$ distinguishes no coordinate in this description.

Use the **whole** inversion orbifold $V=U\oplus T$, where $U=V_L^+$ and $T$ is the integral part of the inversion twist. The construction and hypotheses are those of [the project comparison](../WeightTwo/free-points/Coincidence.md) and [the unitary extension argument](../Notes/TwistedGroundCount.md#3-an-example-in-which-the-extra-sector-is-coupled). In particular the inversion twist has bottom $40/16=5/2$, multiplicity $2^{20}$ and half-integer oscillators. This is type zero and all nonidentity sectors are positive. The standard cyclic theorem gives a strongly rational holomorphic bosonic extension. The ordinary lattice and twisted modules have the unitary Fock forms. The integral simple current of the fixed theory gives a unitary extension by the same unitarity result used in the linked example. We use those literature inputs here, without a new verification. The full weight-one space vanishes. The trace of inversion on the lattice theory receives only zero-momentum oscillators, and the twisted dimensions depend only on rank, proving the character claims.

## 2. Which channels are occupied?

Write "norm" for squared length. The norm-four vectors are precisely the following.

* The 3,120 signed coordinate pairs $\pm b_i\pm b_j$.
* For each of the 285 octads $O$ of $C$, the 128 signed half-octads $\frac12\sum_{i\in O}\pm b_i$ with an even number of minuses.

This follows by solving $\sum t_i^2=8$ in $K$. Hence $B=U_2$ consists of 820 oscillator quadratics and 19,800 even momentum lines. At weight three the old contributions are $40^2$ oscillators, $40\cdot19800$ one-oscillator excitations on shortest lines and one invariant line per opposite pair of norm six. In $K$, norm six means a signed half-octad with one outside signed unit, or a signed half-dodecad. Three signed units violate the sum condition. The two types give $285\cdot32\cdot128$ and $21280\cdot1024$ lines. In the other coset, one odd quarter coordinate has magnitude three and all others magnitude one. Each choice of that coordinate and word of $C$ determines all signs by the residues modulo four. Switching that coordinate from its minimal absolute value changes the sum of $t$ by two modulo four, as required. This gives $40\cdot2^{19}$ further lines. The twisted contribution is $40\cdot2^{20}$. Adding gives the weight-three count above.

Use the [lattice product calculation](../Notes/WeightThree.md#what-two-weight-two-inputs-produce). Quadratic zero modes on quadratics give all oscillator outputs. Acting on a shortest momentum line produces all 40 directions there. An output of norm six can occur exactly when the vector is the sum of two shortest vectors. Necessity follows by momentum conservation, and sufficiency by the nonzero simple pole at inner product $-1$. The opposite cross terms are regular. The twist is absent from all these outputs.

Every signed half-octad with outside unit is reachable. Use a signed coordinate pair matching the outside unit and one sign inside the octad. The remaining half-octad has the required even parity. A signed half-dodecad with support $D_0$ is reachable exactly when $D_0=O\mathbin{\triangle} O'$ for octads meeting in two positions. Necessity follows from the residues of $t$ modulo two. For sufficiency fix the signs on the twelve exclusive positions and use opposite signs on the two shared positions. The two parity conditions agree, so there are exactly two choices for each unordered pair of supports. No line in $L\setminus K$ is reachable.

Let $\mu(D_0)$ count those unordered pairs. The code check gives the following multiplicities.

| $\mu$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| FF | 4,102 | 9,362 | 5,828 | 1,644 | 310 | 34 |
| 3F9 | 4,028 | 9,606 | 5,552 | 1,748 | 324 | 22 |

Thus the dimension reached is
$$
40^2+40\cdot19800+285\cdot32\cdot128+1024\cdot\#\{D_0:\mu(D_0)>0\}.
$$
By skew symmetry $w(a,b)=(a_{(0)}b-b_{(0)}a)/2$. The complementary symmetric part spans $DB$, since $\omega_{(1)}=2$ on $B$. It is perpendicular to the alternating image by the $L_1$ commutator. Subtracting $\dim B$ gives the claimed rank.

## 3. A second-moment control and the first distinguishing contraction

Here is a separate way to check the amplitudes. It gives every nonzero eigenvalue of $ww^*$ in small blocks. Write $q(A)=\frac12\sum A_{ij}u_i(-1)u_j(-1)\mathbf1$ with $u_i=b_i/\sqrt2$, $A$ symmetric, norm squared $\operatorname{tr}(A^2)/2$. Normalize each invariant exponential to length one. Signs of individual momentum-line basis vectors will drop out.

**Zero momentum.** The outputs from two quadratics have oscillator coefficient matrix $[A,B]/2$ on the modes $(-2,-1)$. This follows by subtracting the derivative part from the matrix $AB$. The skew coordinate $ij$ of unit norm has coefficient $[A,B]_{ij}$. In an orthonormal symmetric basis the two diagonal and off-diagonal input pairs contribute two each to its squared row norm and each other coordinate contributes one. The different rows have disjoint supports. This gives eigenvalue 42 on 780 lines.

**Norm four.** Fix $\gamma=v(t)$ of norm four. On its 39 transverse oscillators let $P=I-tt^t/8$. The block is
$$
4P+\tfrac18\sum_{s:\ v(s)^2=4,\ (v(s),\gamma)=2} (Ps)(Ps)^t.\tag{1}
$$
Indeed the mixed map is $A\mapsto P A\gamma$ in Euclidean coordinates, with row square four by rotating $\gamma$ to $2u_1$. For two exponentials with signed momenta $\alpha+\beta=\gamma$, their leading double pole has magnitude $1/\sqrt2$ on the normalized invariant line. After subtracting the derivative, the next coefficient is $\pm(\alpha-\gamma/2)/\sqrt2$ on its odd oscillator partner. Thus each unordered pair contributes $(Ps)(Ps)^t/4$, counting $s$ in $b_i/2$ units. Summing ordered choices accounts for the extra factor two. Each such input pair has a pole in at most one momentum channel.

* For $\gamma=\pm b_i\pm b_j$, the coordinate pair contributions in (1) give eigenvalue $4+38=42$ on the transverse direction in this two-plane, and $4+2=6$ outside it. For every octad through $i,j$, the remaining six signs run over 32 choices of fixed parity. Their mixed row sums vanish. Hence direction $k$ outside the pair gets eigenvalue $6+4n_{ijk}$, where $n_{ijk}$ counts octads through those three positions. Each triple occurs six times across the lines.
* For $\gamma$ on an octad $O$, change signs inside $O$ to make its entries positive. The coordinate pairs inside it and the half-octads on the same support differing in two signs each contribute $3I$ on the seven-dimensional transverse part there. Indeed each uses the 28 two-element indicators times two, up to projection and sign. Their unscaled outer products sum to $6I+J$ with $J$ the all-ones matrix. Each other octad $O'$ meeting $O$ in four places gives eight sign choices on its remaining four places. These have zero mixed sums there. The inside block is
$$
10I+\sum_{O':\,|O\cap O'|=4} v_{O'}v_{O'}^t,\qquad
v_{O'}=\mathbf1_{O\cap O'}-\mathbf1_O/2
$$
on the perpendicular to constants in $O$. Outside, direction $k$ has eigenvalue $4+d_{Ok}$ where $d_{Ok}$ counts these $O'$ containing $k$. Each block occurs on 64 lines per support.

**Norm six.** A pair contributing to one such line gives squared coefficient $1/2$ by its simple pole. The line over a dodecad therefore has eigenvalue $\mu(D_0)$. For a half-octad with outside unit at $k$, there are eight decompositions of coordinate pair plus half-octad. There are $d_{Ok}/2$ further pairs of octad supports. Indeed $O'$ and $O\mathbin{\triangle}O'$ form such a pair, sharing four positions including $k$. For each pair the sign at $k$ is fixed on both, the three other shared positions require opposite signs and one parity condition, giving four decompositions. This gives eigenvalue $4+d_{Ok}$ on 128 lines. Unreached channels have eigenvalue zero. Now summing powers through three gives the first table.

**Why this is a genus-four distinction.** The [general Gram formula](../WeightTwo/double-top/WeightFiveReferee.md) gives
$$
(R(a\wedge b),c\wedge d)=(ac,bd)-(ad,bc),\qquad ac=a_{(1)}c.
$$
Expand $\operatorname{tr} R^3$ in an orthonormal basis, dividing by $2^3$ if using ordered pairs. Each term joins six symmetric weight-two cubic tensors. Each of the three factors supplies two vertices and their connecting edge. Consecutive pairs of vertices are matched by two edges. These are the prism and $K_{3,3}$ according to the parity of the switches. Each graph has a Hamiltonian path. Cut the other four edges. The resulting matrix element is $(u_0,L_{u_1}\cdots L_{u_6}u_7)$, with eight slots matched in four pairs, where $L_x y=xy$. It is a vacuum word with outer modes $3,-1$ and six middle modes $1$. Locality allows this order by [the formal reordering argument](../Notes/HairBlindPartition.md#2-which-contractions-the-formal-series-supply). Thus equality of the four-handle coefficient with all eight slots of weight two would imply equality of the traces, contrary to their difference of **98,304**.

## 4. Stronger check on the lattice data

The two lattices have identical counts of ordered triples of lattice vectors by **entire Gram matrix**, with no restriction on lengths. Here is the argument behind the last part of the script.

For binary ordered pairs $x,y$ record the weights $a,b,c$ of $x,y,x+y$. For triples append $d,e,f,g$ for $z,x+z,y+z,x+y+z$. These weights determine the numbers of coordinates of every bit pattern. For example $|x\cap y|=(a+b-c)/2$ and
$$
|x\cap y\cap z|=(a+b-c+d-e-f+g)/4.
$$
Thus equality of the ordered distributions implies equality of the lattice counts. In each coordinate the residues of the integer vectors $t$ used in §1 are prescribed by the three bits. Both the three sum restrictions modulo four and the desired Gram matrix are preserved under simultaneous coordinate permutation. This works for each of the eight choices of lattice cosets.

Here are finite linear systems proving equality of those ordered distributions. The unknowns are the differences of the two counts, which are constant under invertible binary changes of the input words and under adding the all-one word to any input. Enumerate the feasible weight patterns using the nine weights above and nonnegative bit counts. Independent coordinate projections onto at most seven bits are uniform in either code, since a proper image would produce a nonzero dual word of weight at most seven.

* **Pairs.** There are 28 unknowns up to the indicated operations. For fixed $x$ of weight $a$, let $k=|x\cap y|$. Sum $\binom{k}{i}\binom{b-k}{j}$ over $y$ for $i+j\le6$. The answer is $2^{20-i-j}\binom ai\binom{40-a}j$ by uniformity. Sum over $x$ of that weight and subtract the two codes. The differences with an input of weight zero are known to vanish. The pattern $(8,8,8)$ is also known because the count of unordered octad pairs meeting in four is 2,280 on both sides. The resulting homogeneous system has rank 28 modulo 101.
* **Triples.** If a nonempty sum has weight zero or 40, an invertible change and complement reduce the count to the preceding pair problem. For the remaining 232 unknowns take fixed pair weight pattern $u=(a,b,c)$ and partition the positions by $xy=11,10,01,00$. Let $n_i$ be those four sizes and $s_i$ the number of ones of $z$ in cell $i$. The products $\prod_i\binom{s_i}{j_i}$ for $\sum j_i\le7$ give homogeneous difference equations by the same uniformity argument. The rank is 215. Enumerating the $\binom{285}3$ unordered triples of distinct octads in each code gives identical counts in all 18 patterns of sorted pairwise intersections and triple intersection. Sorting loses no ordered information since permuting three objects induces all permutations of their three pairs. Repetitions are already covered. Adding these equations gives rank 222.
* **Duality.** For fixed $u$ let $N_u(s)$ count the ordered triples with these four cell counts. By self-duality,
$$
2^{20}N_u(j)=\sum_s N_u(s)\prod_i K_{j_i}(s_i;n_i),\qquad
K_a(b;n)=\sum_r(-1)^r\binom br\binom{n-b}{a-r}.
$$
Indeed sum $(-1)^{z\cdot v}$ over codewords $z$ and all binary $v$ with cell profile $j$. The sum over $z$ is $2^{20}$ on the code and zero elsewhere. The other order gives the displayed products. Subtract, omitting the already known zeros. This raises the rank to **232 modulo 101**. Full column rank over this field proves full column rank over the rationals by a nonzero minor.

## 5. Why the formal vacuum functions should agree through genus three

This part uses the [paired vacuum convention](../Notes/HairBlindPartition.md) and the standard ordinary and [twisted lattice fields](../Notes/WeightThree.md#why-the-pieces-are-intrinsic). It concerns the formal coefficients at all energies. No moduli-space identification or path integral is required.

Use a real orthonormal basis for the normalized invariant form on the compact real form. Each pair of external slots is summed over $U$ or $T$ separately, since the sectors are orthogonal. Reordering by locality is valid even on each restricted sum. For each fixed tuple of grades there are only finitely many fields. Thus it suffices to compare each coefficient after choosing a convenient order. All intermediate weights in a fixed word of modes are fixed, so inserted resolutions of the identity are finite.

Here are the two rules for handling momentum and phases.

1. Use a bimultiplicative sign cocycle with diagonal $(-1)^{\alpha^2/2}$, and linear inversion $\iota$ sending oscillators to their negatives and $e^\alpha$ to $e^{-\alpha}$. PCT on the lattice algebra is inversion followed by coefficient conjugation, as in the [lattice conventions](../Notes/HairDirectionReview.md). Thus on $U$ take real even oscillators at zero and normalized inversion averages of real oscillator monomials on one representative of each nonzero momentum line. Oscillator contractions are orthogonally covariant. After summing orthonormal oscillator bases, their scalar values depend only on the Gram matrix of the momenta and the specified grades and modes. An orthogonal map taking one tuple to another carries all the Fock operations along with it. The map need not preserve the lattice.
2. On $T$, a mode of an old state on momentum line $\alpha$, between fixed integral grades, is an oscillator matrix tensored with one finite lift $\gamma_\alpha$ of that momentum on the $2^{20}$-dimensional twisted ground space. The oscillator matrix uses only the inner product and $\alpha$. This follows from the twisted exponential formula, including its scalar power of two, and the oscillator factors for excited lattice states. Equivalently the excited states follow by acting with the Heisenberg fields in the twisted module identity, whose half-integer oscillators commute with all finite lifts. Inversion-related terms give the same compression between integral grades, by covariance of inversion acting as a scalar there. The projection to integral grades restricts only oscillator parity. The lifts are unitary with commutator $(-1)^{(\alpha,\beta)}$ and square $(-1)^{\alpha^2/2}I$. Two lifts for the same class modulo $2L$ differ by a sign. A lift of a nonzero class has trace zero, by anticommutation with some other lift using unimodularity. These are the [extraspecial-group rules](../Notes/InversionSigns.md#the-ingredients).

**No twisted pair.** In a word with $g\le3$ pairs the old momentum lines are $\alpha_1,\ldots,\alpha_g$. Expand each insertion in its signed components. The total momentum must be zero. Move the finite cocycle factors to place the two copies of each line together. The exchange signs depend only on pairings. The factors in one pair multiply to a sign determined by the norm times the lift of zero or of $\pm2\alpha_i$. Cocycle values between twice-lattice vectors are one. Thus the scalar for each tuple is a function of the Gram matrix after summing oscillators. The lattice count of §4 suffices. Signed representatives can be counted with a factor $1/2$ per nonzero line throughout, since the paired basis sum is independent of representative.

**One twisted pair.** Place its members at the outside of the word. Creation on the right and invariant adjunction to the vacuum on the left contribute only Virasoro operations on $T$. They act on the oscillator factor. The remaining paired old modes act by rule 2. Summing the twisted pair takes a finite trace. The lifts in it occur twice each and reduce to a scalar by their commutators and squares. At most two old momenta are used.

**Two or three twisted pairs.** For clarity, write the six slots in order from the left vacuum to the right vacuum. A letter appearing twice denotes an independently summed pair. Use $A B C C B A$ with $A,C$ twisted and $B$ old in the two-pair case. For just four slots insert a dummy pair $B$ of vacuum states acting by identity. With three twisted pairs all letters are twisted.

Insert orthonormal bases on the three internal edges of the four trilinear tensors remaining after absorbing the two vacuum ends. At each vertex there is exactly one old edge and two twisted edges, as follows directly by sector parity. A trilinear tensor in any orientation can be written as a sum of matrix entries of an **old** mode between the two twisted states. To see this, use invariant adjunction to move the existing field across the pairing, and skew symmetry to interchange the two inputs. These transpositions generate all orders. The accompanying $L_1$ powers and translations are finite at fixed grades and act by oscillator operations only. Explicitly on real homogeneous $a$ of weight $r$ the transpose of $a_{(m)}$ is
$$
(-1)^r\sum_{j\ge0}(L_1^j a)_{(2r-m-j-2)}/j!.
$$
In particular one can orient the twisted edges cyclically. Summing real orthonormal bases around each cycle is then the ordinary trace of the corresponding product of maps. This trace may be evaluated on the complex Fock tensor product, with no choice of a real basis of lifts required.

* With two twisted pairs, the intermediate sectors between the four vertices are $T,U,T$. The twisted edges form one cycle. The old edges are the paired $B$ and the middle internal edge. Each finite lift occurs twice around the cycle, so again its trace uses only norms and pairings.
* With three twisted pairs, the intermediate sectors are $U,T,U$. The twisted edges form **two** cycles of length two. Each cycle sees the old internal labels $\alpha,\beta$ once each. Their two finite traces multiply to
$$
\operatorname{tr}(\gamma_\alpha\gamma_\beta)^2
=2^{40}\,\mathbf1_{\alpha-\beta\in2L}.
$$
Indeed distinct classes give zero and equal classes give equal lifts up to sign, so the scalar sign disappears on squaring. Any reversal of an old mode can be handled by the transpose formula above before taking the trace. The extra congruence test is still determined by lattice pair counts. With signed representatives write $\beta=\alpha+2\lambda$ for a uniquely determined $\lambda\in L$. The required Gram matrix of $\alpha,\beta$ is a function of that of $\alpha,\lambda$. Only finitely many such pairs can occur at the specified grades.

This accounts for every sector choice. Together with §3 this predicts that these two theories first separate in genus four.

## 6. Which inference survives at charge 24?

At 24 with the stated gap and unitarity, the [weight-five saturation](../WeightTwo/double-top/WeightFiveReferee.md) already gives $ww^*=282I$ on primary weight three. There the two traces and the dimension force equality in
$$
(\operatorname{tr}R)^2\le \operatorname{rank} R\,\operatorname{tr}(R^2)
\le \dim Q_3\,\operatorname{tr}(R^2).
$$
Here $Q_3$ is the kernel of $L_1$ at weight three. Both inequalities are strict for the rank-40 controls. A count of states plus the total interaction strength and its second moment can miss a large change in rank away from saturation. It is precisely the equality case that needs to be used in a physical argument specific to 24. It would be incorrect to treat either control as a second table satisfying the four charge-24 laws, or as evidence against a first perpendicular pair. Both examples already contain such pairs from their shortest lines.

A sharper question at 24 is whether an analogous equality is forced for a **restricted** space of pairs selected from the table itself. In the [retained-subspace calculation](../AxisMoments/WeightThreeCount.md), the compression to $W\wedge W^\perp$ can lose equality because of its cross block to $\bigwedge^2W^\perp$. For any orthogonal projector $P$ in pair space, $R^2=282R$ gives the exact defect
$$
282\operatorname{tr}(PRP)-\operatorname{tr}((PRP)^2)
=\|(I-P)RP\|_{\rm HS}^2.
$$
Controlling that block for a specified $W$ would use information about the relative position of two subspaces. The unrestricted count and this identity do not select $W$.

## 7. A positive test at 24 using only two counts of output spaces

**New proposal independent of the examples.** Use only the [four primary trace laws](../AxisMoments/RankIdentity.md). Let $E$ be the primary input space of dimension $d=196883$. Write $f$ for its unscaled cubic and $F_x$ for the slice at $x$, with $A=13858/3$. The operator $R$ of §3 now acts on $\bigwedge^2 E$ and $R^2=282R$. For the abstract table one may define $w$ by any Gram factorization $w^*w=R$. The VOA gives the actual state map above. In either case it has output dimension $r=21296876$ after restricting to its span.

Take **any** orthogonal splitting $E=W\oplus N$. Form
$$
Y_1=\operatorname{span}w(W,N),\qquad
Y_0=\operatorname{span}\{w(W,W),w(N,N)\},\qquad
k=\dim Y_0+\dim Y_1-r .
$$
Thus $k$ counts their intersection. The two parts in the definition of $Y_0$ must be spanned together. There is no assumption on the product of any two inputs within $W$ or on any mean square.

* **Exact criterion.** The two spaces have zero intersection if and only if one of the two sign choices on $W\oplus N$ preserves the cubic. In fact zero intersection already implies orthogonality.
* **Tolerance.** Take dimensions 98,579 and 98,304. If $k\le12$, [FirstOrbit](../Notes/FirstOrbit.md) gives an exact sign of negative dimension 98,304, potentially on a different splitting, using also the [upper bound on negative dimension](../Notes/SignRank.md) to exclude the other orientation. If $k\le3732$, [ApproximateSign](../AxisMoments/ApproximateSign.md) with its unit slice bound gives an exact sign of negative dimension between 97,704 and 99,179. For the actual VOA the earlier lifting and two-involution analysis would select the 98,304 case in this interval. These tolerance implications use those separate proposals. The analytic inequality below is independent of them.

**Step 1. Count principal angles.** Put $P=\operatorname{pr}_{W\wedge N}$, $Q=R/282$. On the range of $Q$ consider $QPQ$. Its rank is $\dim Y_1$, and the rank of $I-QPQ$ on that space is $\dim Y_0$, by the isometry between the range of $Q$ and the output of $w/\sqrt{282}$. Thus $k$ counts precisely the eigenvalues strictly between zero and one, with multiplicity. Write
$$
D_0=\|(I-P)RP\|_{\rm HS}^2=282^2\sum_i\lambda_i(1-\lambda_i)
\le 282^2 k/4 .
$$
The equality follows from §6 by cycling the traces. For $s=I_W\oplus(-I_N)$ the action on exterior pairs is $I-2P$. Consequently
$$
\|R- (\wedge^2s) R(\wedge^2s)^t\|_{\rm HS}^2=8D_0 .
$$

**Step 2. Recover the slice space.** On all matrices let the rearrangement of $R$ be
$$
\mathcal T(H)_{ij}=\sum_{k,l} R_{ik,jl} H_{kl},\qquad
R_{ik,jl}=(R(e_i\wedge e_k),e_j\wedge e_l).
$$
On symmetric matrices this is exactly the [gap operator $G$](GapOperator.md), by the four-vector formula in §3. Its isolated eigenspace at 3720 is $\mathcal F=\{F_x:x\in E\}$ and the other eigenvalues are $61008,-52,2$. On skew matrices it is $R$, identifying $e_i\wedge e_j$ with $(e_i e_j^t-e_j e_i^t)/\sqrt2$. Indeed $R_{ik,jl}-R_{il,jk}=R_{ij,kl}$ follows from the product formula. The squared norm of the full rearrangement is four times that of the exterior operator since each exterior index was ordered twice. Therefore the squared norm on the symmetric block is **three** times that on the exterior block. The same calculation applies to differences of rearrangements.

Write $U(H)=sHs^t$ on symmetric matrices, $J$ for the projector on $\mathcal F$, and
$$
\delta=\|(I-J)UJ\|_{\rm HS}^2 .
$$
The gap from 3720 to the other eigenvalues is 3718. In an eigenbasis of $G$ the two off-diagonal blocks in the commutator each cost at least $3718^2\delta$. Equivariance of the index rearrangement gives
$$
2\cdot3718^2\delta\ \le\ \|GU-UG\|_{\rm HS}^2
=24D_0\ \le\ 6\cdot282^2 k .\tag{2}
$$

**Step 3. Recover the orientation up to a global sign.** Put $b=s^{\otimes3} f$ with slices $B_i$ and set
$$
M_{ij}=\langle B_i,F_j\rangle/A,\qquad
a=\operatorname{tr}(M)/d=\langle b,f\rangle/(dA),\qquad M_0=M-aI.
$$
Since $B_i=U(F_{s e_i})$, $\delta=d-\|M\|_{\rm HS}^2$. For any matrix $X$ put $T(X)_{ijk}=\sum_p X_{ip}f_{pjk}$. It has squared norm $A\|X\|^2$. Denote complete symmetrization by $S$. Exchanging the first slot with either of the other two gives
$$
\|S T(X)\|^2=\frac{A\|X\|^2+2\langle X,K(X^t)\rangle}{3},\qquad K(H)=\sum_i F_i H F_i.
$$
For instance the cross term is $\sum_i\operatorname{tr}(XF_iXF_i)$. On matrices orthogonal to the identity the largest eigenvalue of $X\mapsto K(X^t)$ is 899. On symmetric matrices use [the spectral calculation](../AxisMoments/RankIdentity.md#recovering-the-two-traces). On skew matrices the two possibilities are $1/3$ and $-845/3$. Thus on that complement $\|ST(X)\|^2\le A q\|X\|^2$ with
$$
q=\frac{A+1798}{3A}=\frac{9626}{20787}<1 .
$$
Now $b-af$ is symmetric, has squared norm $Ad(1-a^2)$ and pairs with $ST(M_0)$ to give $A\|M_0\|^2$. Cauchy–Schwarz gives $\|M_0\|^2\le qd(1-a^2)$. Substituting into $\delta$ yields
$$
\boxed{(1-q)d(1-a^2)\le \delta\le\frac{3\cdot282^2}{3718^2}k.}\tag{3}
$$
In particular $k=0$ implies $b=\pm f$. Replace $s$ by $-s$ on the primary space if needed, always fixing the stress direction on the full table. Conversely, if either choice preserves $f$, then $\wedge^2s$ preserves $R$ and $D_0=0$, giving $k=0$.

The same proof for any orthogonal $s$, with $U(H)=sHs^t$, $B_i=U(F_{s^t e_i})$ and an invariant $R$ implying $GU=UG$, identifies the orthogonal stabilizer of $R$ with $\{\pm I\}\operatorname{Aut}(f)$. In fact identical $R$ on the same space for two trace-law cubics implies they agree up to sign. Both have the same isolated slice space, so $\delta=0$ in Step 3 without specifying an $s$.

**Numerical finish.** Choose the better orientation. The score of ApproximateSign is $m=d(1-|a|)$ and the ordered odd square sum is $Am/2$. By (3), $m<m_*$ whenever
$$
k<\frac{3718^2(1-q)}{3\cdot282^2}m_*(2-m_*/d),
$$
since $m(2-m/d)$ increases on $[0,d]$. For $m_*=2(62868/131)/A$ the right side lies between 12 and 13. For $m_*=60$ it lies between 3,732 and 3,733. The script checks both inequalities exactly. One can use the sharper quantity $4\sum\lambda_i(1-\lambda_i)$ throughout in place of $k$.

**Unresolved question.** Can the trace laws force a primary splitting of those dimensions with at most 3,732 shared output dimensions, or with the corresponding small sum over principal angles? The new criterion tests a candidate without first checking closure or marking any axis. It gives no such candidate.
