# A ternary action from a point and a line

*AI-generated research calculation for independent review · 15 December 2026*

**Construction.** Begin with the cyclic plane of order three and a marked incident point and line. Deleting these two objects leaves 24 coordinates. Incidence supplies a binary Golay code on those coordinates and a particularly simple signed action on twelve binary variables. A rotation of the plane then determines three linear maps, of dimensions 24, 4,096 and 98,280. Together they give one matrix $U$ on a ternary space of dimension

$$
\binom{25}{2}+98\,280+4\,096\cdot24=196\,884.
$$

The second matrix $X$ uses triple cycles and a Fourier transform on the even subsets of eight positions. The two matrices generate a **finite group** without any group existence hypothesis. On one explicitly marked vector, eleven words already give periods divisible between them by fifteen primes.

**What goes into the construction?** It reworks [Norton's points and stars](https://mmgroup.readthedocs.io/en/latest/api.html#mmgroup.bimm.Norton_generators) in a basis attached to the flag. Norton's *Transforming the Monster presentation* appears in the appendix to [Adeel Farooq's thesis](https://qmro.qmul.ac.uk/xmlui/bitstream/handle/123456789/8484/Farooq_A_PhD_final.pdf), especially printed p. 80. The short labels and triality come from [Seysen, §§5–8](https://arxiv.org/pdf/2002.10921#page=14), following Conway. These are substantial design choices. The calculation uses no precomputed Monster word, group table, group-order oracle, Golay code file or lattice isometry. Its executable dependencies are Python and NumPy.

[Where the Y appears](YDiagram.md) · [How two commuting lines restrict the second move](LineRigidity.md)

## 1. Delete the flag

Write $D=\{0,1,3,9\}$. Point $P_i$ lies on line $L_j$ when $i+j\in D$ modulo 13. Mark $O=P_0$ and $\ell=L_0$. Let $I=\ell\setminus\{O\}$ be the three other points at infinity, and call the nine points outside $\ell$ affine. We use the remaining twelve points followed by the remaining twelve lines as the coordinate set $\mathcal A$. Order each half by its labels $1,\ldots,12$.

For each remaining point $i$ choose an eight-element set $B_i$.

* For $i\in I$, take the other two points of $I$ and all six lines other than $\ell$ through $i$ or $O$.
* For affine $i$, take $i$, the three points of $I$ and the four lines through $i$.

Every two of these sets intersect in four places. Two affine sets have the three infinity points and their joining line in common. The mixed case has two points and two lines. Two infinity sets share one point and three lines. The nine affine rows are independent on their own nine point coordinates. The remaining three are independent on the three pencils of lines parallel to their respective directions. Thus their binary span $C$ has dimension twelve and is self-dual. Adding the nine affine rows gives the all-ones word $\Omega$.

For a word $d$ write $|d|$ for its weight, and $d_i$ for its bit at coordinate $i\in\mathcal A$. We use the same letter for its coefficient vector in the basis $B$. Counting the 4,096 sums gives

$$
1+759z^8+2576z^{12}+759z^{16}+z^{24}.
$$

This is the extended binary Golay code in flag coordinates. The calculations below use this explicit span, so they require no uniqueness theorem for codes.

## 2. A signed action on twelve bits

Use the 4,096 symbols $e_f$, one for each binary coefficient vector $f$. For a point index $i=1,\ldots,12$ let $T_i$ flip bit $i$ and let $Z_i$ multiply by $-1$ when that bit is set. Write $T_a$ and $Z_b$ for products on the indicated subsets. The order of factors matters. With actions on the right,

$$
e_f T_a Z_b=(-1)^{(f+a)\cdot b}e_{f+a},\qquad
(T_a Z_b)(T_c Z_d)=(-1)^{b\cdot c}T_{a+c}Z_{b+d}.
$$

Denote the signed group by $Q$. Its centre is $\{\pm1\}$. These rules work over the rationals or over $\mathbb F_3$.

The three non-infinity lines through $O$ partition the nine affine points into triples. Use only that partition and the three distinguished indices $I$ to define the following operators.

| Index | Point pair $p_i$ | Star $s_i$ |
|---|---|---|
| $i\in I$ | $T_i$ | $Z_i$ |
| $i$ in an affine triple $\{i,j,k\}$ | $Z_i$ | $T_i Z_j Z_k$ |
| $0$ | $1$ | $\prod_{i=1}^{12}s_i$ |

Here $p_i$ is the label for the pair $P_0P_i$. Locally each family consists of commuting involutions. For $i\ne0$, $p_i$ anticommutes with precisely the stars $s_i$ and $s_0$. Thus $p_i,s_i$ for $i>0$ are twelve pairs of independent binary translation and phase operators. They generate $Q$. The definition of $s_0$ enforces $\prod_{i=0}^{12}s_i=1$. Multiplying the three affine stars on one triple gives minus the product of its three translations, one sign for each of the three unordered pairs. It follows that

$$
s_0=-T_\Omega\prod_{i\in I} Z_i,\qquad \prod_{i\in D}s_i=-T_\Omega .
$$

This fixes a sign needed again in triality. In Norton's array, a column is either an infinity point and its three remaining lines or a line through $O$ and its three remaining points. Each of these six sets pairs modulo two with the $B_i$ as the indicator of $I$. Likewise the singleton at an affine point pairs as its own unit vector. These observations turn the array prescription into the table above.

The Singer step is $P_i\mapsto P_{i-1}, L_j\mapsto L_{j+1}$. On $Q$ use

$$
\phi(p_i)=p_{12}p_{i-1},\qquad \phi(s_i)=s_{i-1}\quad(i>0).
$$

The same commutations and squares hold after this substitution, including the central minus sign. The product rule for $s_0$ shifts that index too. Iteration gives $\phi^{13}=1$, so this is an automorphism. The program uses point pairs and star pairs $s_i s_0$ to do the same calculation by binary elimination. These star pairs generate the stars since $\prod_{i>0}(s_i s_0)=s_0$ when the product is taken over twelve pairs.

## 3. The short labels

For $E\subseteq\mathcal A$ set $[E]_i=|E\cap B_i|\bmod 2$. The following quadratic map is especially simple because every $B_i$ has weight eight and every distinct pair meets in four places. For $d=\sum a_i B_i$ let

$$
\theta(d)=\sum_{i<j}a_i a_j[B_i\cap B_j],\qquad
q(d,E)=T_d Z_{\theta(d)+[E]}.
$$

Indeed $\theta(d+c)+\theta(d)+\theta(c)=[d\cap c]$ since $[B_i]=0$. The identity $d\cdot\theta(d)=P(d)=|d|/4\bmod2$ follows by expanding the weight of a binary sum by inclusion-exclusion. The single and pair terms vanish after division by four and reduction modulo two. Each triple contributes once on the weight side and three times on the left. The program also checks $\theta(\Omega)=0$, hence $\theta(d+\Omega)=\theta(d)$.

Use the following **positive** representatives in $Q$. Each label supplies a basis vector in a 98,280-dimensional space and an unoriented Euclidean line represented by a vector of squared norm 32. Use unit coordinate vectors $u_i$ and omit the common scale $1/\sqrt8$.

| Label | Representative in $Q$ | Euclidean vector |
|---|---|---|
| $B_{ij},\,C_{ij}$ for each unordered pair | $q(0,\{i,j\}),\,q(\Omega,\{i,j\})$ | $4(u_i-u_j),\,4(u_i+u_j)$ |
| $D_{d,E}$ for an octad $d$ | $q(d+k\Omega,E)$, $k=\lvert E\rvert/2\bmod2$ | $2\sum_{i\in d}(-1)^{1_{i\in E}}u_i$ |
| $W_{d,i}$ | $q(d+(P(d)+d_i)\Omega,\{i\})$ | $\sum_j(-1)^{d_j}(1-4\,1_{j=i})u_j$ |

In the octad row take even subsets $E$ of $d$ modulo complement in $d$. In the last row take $d$ modulo $\Omega$, using the smaller binary basis index. There are $552+759\cdot64+2048\cdot24=98\,280$ labels. They are the three shapes of minimal lines in the Leech model of [Seysen, Theorem 6.1 and §6.2](https://arxiv.org/pdf/2002.10921#page=14). The program checks directly that the labels are distinct involutions, and that applying $\phi$ permutes them up to central sign. **Retain the sign** on the corresponding basis vector. This gives the signed permutation $L$ of order dividing 13. The spatial orientation of a Euclidean line is a separate matter.


## 4. Two lifts of the same rotation

**The 24-dimensional matrix.** The vectors for $W_{0,i}$ form the rows of $A=J-4I_{24}$, where $J$ consists entirely of ones. Distinct rows have inner product 16. Take their image lines under the preceding permutation. Orient the first arbitrarily and the rest to have positive inner product with it. The program checks that the resulting matrix $A'$ has the same row Gram matrix as $A$. Consequently the unique map carrying those rows to their assigned images is orthogonal, up to the simultaneous choice of signs. Its formula is

$$
R=A^{-1}A',\qquad 4R=JA'/20-A'.
$$

The calculation checks that $4R$ has integer entries, selects the sign giving $R^{13}=1$, and verifies the prescribed image up to orientation on **all 98,280 vectors**. The trace is $-2$. Reduction modulo three simply uses $4R$.

**The 4,096-dimensional matrix.** Determine $S$ by

$$
gS=S\phi(g)\quad(g\in Q),\qquad S^{13}=1.
$$

There is an elementary construction. The images $\phi(Z_b)$ form a commuting group $H$ of size 4,096. Choose an index $t$ on which every diagonal element of $H$ acts positively. Form a vector $w$ by taking the orbit of $e_t$ with its signs under $H$, adding each distinct image once. The script checks that such a $t$ exists and that there are 64 different coordinate indices in this orbit. Since the stabilizer of the index acts positively, each index has one sign. Thus $w$ is $H$-fixed and $w\cdot w=64$.

Set $e_d S=w\phi(T_d)/8$. Translation covariance is immediate. For the phases move $\phi(Z_b)$ past $\phi(T_d)$ to obtain the eigenvalue $(-1)^{d\cdot b}$. These eigencharacters distinguish all 4,096 rows, so they are orthogonal. This proves the intertwining formula and invertibility. Since $\phi^{13}=1$, the map $S^{13}$ commutes with all phases and translations. It is diagonal by the phases and scalar by the translations. Orthogonality gives the two possibilities $\pm1$. Choose the sign of $S$ giving $+1$ by testing the first vector. The sign test can be made modulo three since $+1$ and $-1$ remain distinct.

The resulting action uses 64 blocks of size 64 with entries $\pm1/8$ after row and column permutations. The program checks their Gram matrices. This avoids searching for a lift in any preexisting group.

**Assemble $U$.** Use the symmetric square of $R$, the signed permutation $L$ and $S\otimes R$ in that order. The first block acts by $A_0\mapsto R^\mathsf{T}A_0R$ on symmetric matrices. Write $A_{ij}$ for its symmetric elementary basis, with both off-diagonal entries equal to 1 if $i\ne j$. For the last block take $d$ modulo $\Omega$ as before and use

$$
M_{d,i}=(e_d+e_{d+\Omega})\otimes u_i,\qquad
N_{d,i}=(e_d-e_{d+\Omega})\otimes u_i .
$$

This order of signs reflects the lift $-T_\Omega$ in §2. The basis change is invertible in characteristic three. Both $R$ and $S$ are defined over $\mathbb Z[1/2]$ so this reduction is legitimate.

## 5. Triality at the flag

The following is [Seysen's dictionary, (8.1.1)–(8.1.4)](https://arxiv.org/pdf/2002.10921#page=20), written in the positive representatives of §3. A cyclic list means that $X$ takes each displayed vector to the next, including the last to the first.

* Fix the diagonal vectors $A_{ii}$.
* For $i<j$ cycle $A_{ij},\,B_{ij}+C_{ij},\,B_{ij}-C_{ij}$.
* For $d$ modulo $\Omega$ and each $i$, cycle $W_{d,i},\,(-1)^{P(d)}M_{d,i},\,(-1)^{d_i}N_{d,i}$.
* For the remaining coordinates use the same transform on each octad,

$$
D_{d,E}X=\frac{(-1)^{|E|/2}}{8}
\sum_{F}(-1)^{|E\cap F|}D_{d,F}.
$$

To track the change of conventions, every extra occurrence of the lifted $\Omega$ contributes a minus. Relative to the positive representatives the dictionary's second pair label is $-C_{ij}$, its odd singleton label is $(-1)^{P(d)+d_i}W_{d,i}$, and its octad label is $(-1)^{|E|/2}D_{d,E}$. The latter change moves the modulation of the Fourier matrix from the target to the source.

For a direct check on the octad put $q(E)=|E|/2\bmod2$ on the 64 even subsets modulo complement. Its polar form is $b(E,F)=|E\cap F|\bmod2$, which is nondegenerate on this quotient. Let $H$ have entries $(-1)^{b(E,F)}/8$ and $J_q$ be diagonal with entries $(-1)^{q(E)}$. The Gauss sum is $1-28+35=8$, by the weights 0, 2 and 4 modulo complement. Shifting the variable in that sum gives $HJ_qH=J_qHJ_q$. Hence $(J_qH)^3=1$. All four rules therefore define an invertible operator with $X^3=1$ over $\mathbb F_3$.

The [conditional uniqueness argument](Forced.md) explains why the Fourier transform is required if the singleton cycles are specified and the conjugated bit flips must act compatibly on the three spaces. It also gives two counterexamples to weaker conditions.

## 6. A check and its logical scope

Place one unit on $A_{P_1,L_{12}}$, meaning the off-diagonal pair indexed by $P_1$ and $L_{12}$ among the 24 remaining objects. All other coordinates are zero. The first returns under $X,U,UX,UXU^2XU^3X^{-1}$ are respectively $3,13,70,59$. For $UXU^rXU^sX$ the following periods suffice.

| $(r,s)$ | 0,0 | 0,1 | 0,2 | 0,5 | 0,8 | 0,10 | 2,3 | 2,4 | 4,12 | 6,11 | 12,10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Period | 13 | 119 | 66 | 95 | 94 | 41 | 29 | 92 | 59 | 71 | 62 |

Because both operators are invertible over a finite field, $\langle U,X\rangle$ is finite. Each measured period divides the corresponding matrix order and hence the group order. In particular **all fifteen primes**

$$
2,3,5,7,11,13,17,19,23,29,31,41,47,59,71
$$

divide this order. This argument alone gives neither an upper bound excluding further primes nor simplicity nor identification with the Monster. Identification can be made separately by intertwining with an established action and using theorems about that group. The first conceptual gap in a purely geometric derivation is the choice of the point and star action and the triality dictionary. Their formulas use the flag, but we have not deduced their necessity from incidence.

Run the files [fromflag.py](fromflag.py) and [witnesses.py](witnesses.py) together with Python 3.10 or later and NumPy. Keep assertions enabled.

~~~sh
python3 -B fromflag.py
python3 -B witnesses.py
python3 -B witnesses.py --all
~~~

The last command computes all 169 periods at first exponent one. The period search stops and reports failure if a return has not occurred by step 119. The listed targets are regression checks on observed first returns. For the ternary operations NumPy uses single precision for small integer matrix products, with integer reduction after each move. Every intermediate integer sum has absolute value below $2^{24}$. In the spin block the crude bound before final reduction is $2\cdot24\cdot3\cdot64\cdot4=36\,864$, and the other blocks have smaller bounds. The lattice and Gram tests use integer arithmetic.


## 7. How much of the signed action is forced?

**Fix the code, short labels and triality of §§1, 3 and 5.** Require all $p_i,s_i$ to belong to $Q$. Suppose each $p_i$ acts on bit $i$ alone as a noncentral involution, and the $p_i,s_i$ have the commutations and involution properties of §2 with $p_0=1$ and $\prod s_i=1$. Require the table to be equivariant for the permutations of the twelve bit positions induced by collineations preserving the flag. The locality assumption concerns only the point operators.

Then requiring one unsigned image to be short and five local identities on one vector recovers §2 up to simultaneous conjugacy. Run `python3 -B shears.py` using [shears.py](shears.py).

**The candidates.** Modulo the central sign each $p_i$ must be $T_i$ or $Z_i$, since $T_i Z_i$ squares to $-1$. There are two orbits of indices, giving four choices. Write $r_i$ for the unused one-bit operator. Modulo sign the prescribed commutators force

$$
s_i = r_i\prod_{j=1}^{12}p_j^{K_{ij}}\qquad(i>0).
$$

The squares force $K_{ii}=0$ and star commutation forces $K$ symmetric. There are four orbits of unordered pairs. In order of bit values $1,2,4,8$ they are two infinity points, a mixed pair, two affine points in the same triple, and two affine points in different triples. In affine coordinates the stabilizer contains translations and the invertible triangular linear maps preserving the direction of $O$. On differences they are transitive separately on nonzero vectors in that direction and on vectors outside it. They are transitive on the three other directions. This gives $4\cdot16=64$ unsigned candidates.

**One short line.** Write an element modulo signs in the $p_i,r_i$ coordinates $(u,v)$. Change to the $p_i,s_i$ coordinates by $u\gets u+Kv$. Apply the Singer rule from §2, which replaces $u$ by its right shift with the parity of the old $u$ inserted in bit 12. Replace $v$ by its right shift with the old first bit added to all twelve positions. Undo the change of basis. Testing whether the image of $B_{P_2,P_3}$ belongs to the 98,280 labels leaves exactly the point choice of §2 and masks $4$ and $11$. Both induce the same unsigned action on every basis vector. Indeed the difference of the two $K$ matrices is the all-off-diagonal matrix, the Gram matrix for the binary even-subset basis $\{0,i\}$ of the thirteen points. It is its own inverse and intertwines the star and point actions.

**Signs and the two masks.** Allow each point orbit and each star orbit its own sign, giving sixteen sign choices for each surviving mask. In the full representation let $Q$ act trivially on symmetric matrices, by conjugation on the short labels and by its signed bit action on the first tensor factor of the last block. Test the following equalities only on the vector $M_{0,P_1}$.

$$
(p_2X)^2=1,\qquad
(p_a X p_b p_c)^3=s_i
\quad\text{for }i\in D,\ \{a,b,c\}=D\setminus\{i\},\ a<b<c.
$$

These are the nonincident square and the four local star formulas. Each side acts by a signed permutation of the $W,M,N$ families. Only mask $4$ survives. The affine points and all stars have the signs of §2. The common sign on the three infinity points is free.

Finally $h=\prod_{i\in I}Z_i$ flips exactly those three point signs by conjugation and fixes the stars. It commutes with $X$. On $W_{d,j},M_{d,j},N_{d,j}$ it has the same sign because $\Omega$ has zero infinity coefficients. It acts trivially in the pair cycles and by a constant on each octad block. Conjugation by $h$ therefore identifies the two resulting pairs of matrices, since the odd-order lift is fixed by its unsigned lattice action and signed intertwining rule.

This test identifies the table **within the stated hypotheses**. It does not force locality, equivariance, the particular triality or the local star identities from incidence alone.
