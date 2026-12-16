# What the local equations already force

*Classical proof proposal · 15 December 2026 · AI-generated for independent review*

[Construction](FromFlag.md) · [Earlier test](FrameTest.md) · [Three combined tests](ThreeTests.md) · [Finite checks](row_signs.py) · [A failed counterexample strategy](ShortMixing.md)

The construction has 2,048 groups of 24 singleton symbols. The original question was whether the equations force a particular sign change on the whole space. **The point equations and three local commutations alone force the sign on 1,242 of the singleton spaces.** No line comparison, star product or assumption about the image of the sign is needed for this part.

We give a sufficient condition for the rest. It asks for invariance under the coordinate sign changes associated with **any eight of the nine points off the marked line**. We give a family of $2^{24}$ diagonal choices that pass this test and the local equations before we compare the lines. The comparison eliminates the ambiguity. Deriving the invariance itself remains open.

## 1. Setup and claims

Use right actions $g^h=h^{-1}gh$ on the ternary orthogonal space of [FromFlag](FromFlag.md). Write $E$ for the symmetric and short summands together, $T$ for the spin tensor summand, and $z$ for $+1$ on $E$ and $-1$ on $T$. The rotation $U$ preserves both. The values $p_i$ and $s_i$ are the **given** point pairs and signed stars. In particular $p_0=1$. Let $x$ be an unknown isometry. The local hypotheses are

$$
(p_i x)^3=1 \quad(i\in D=\{0,1,3,9\}),\qquad
(p_f x)^2=1 \quad(f\notin D),\qquad
[x,s_i]=1 \quad(i=1,3,9).
$$

Set $t=z^x$, $v=z^{x^{-1}}$ and $c=ztv$. Write $w=\widehat T_\Omega$ for the bit translation by the all-ones word, including the prescribed action of this bit operation on $E$.

* **Local result.** The three involutions $z,t,v$ commute. The dimension of $E\cap Ex$ is exactly 49,428. The product $c$ acts trivially on at least 1,872 of the 2,048 indexed blocks. On 1,242 of these blocks the even space consists of the singleton symbols alone, and $t$ negates all of them.
* **Conditional result.** Add the line comparisons in §5 and require that $t$ commute with the eight row sign changes defined in §3. Then $t=w$ and $v=zw$. In particular $t$ belongs to the bit group. This recovers the input of the [common basis argument](CycleFreedom.md), which also uses the fixed diagonal for the conclusion on the whole matrix.

The earlier [one-sign test](FrameTest.md) assumes membership in the bit group directly. Here the extra hypothesis is stated entirely in terms of subspaces and coordinate operations. We do not assume the star words calculated from $x$ equal the given $s_i$.

## 2. Count three signs at once

For $i=1,3,9$, conjugating $g=p_i x$ by $s_i$ gives $zg$, so $g^3=(zg)^3=1$. Expanding the latter cube gives $z z^{g^{-1}}z^g=1$, hence $v^{p_i}=zt$. This product is an involution, so $z$ commutes with $t$. Conjugating by $x$ gives the other two commutations. Since each $p_f$ off the marked line inverts $x$, we have

$$
(t^{p_i},v^{p_i})=(zv,zt),\qquad
(t^{p_f},v^{p_f})=(v,t).
$$

In particular $c$ commutes with the point pairs and with $x$.

Use the simultaneous eigenspaces of $s_1,s_3,s_9$ and the products $p_f p_g$ of two affine point pairs. These operations commute with $z$ and $x$. As in [the block calculation](FrameTest.md#2-dimensions-exclude-every-nonzero-phase-mask), their characters read a codeword index $d$ modulo $\Omega$. The block at $d$ contains the 24 singleton symbols $W_d$ and a tensor space $T_d$ of dimension 48. The latter has two spin indices $d,d+\Omega$, each with 24 coordinates. Additional even dimensions occur at zero and the 759 octad classes. The other 1,288 classes are called regular.

In each block $x$ cycles the three signs. The multiplicities therefore have the following form. The table suppresses the index $d$.

| Signs of $(z,t,v)$ | Multiplicity of each listed pattern |
|---|---:|
| $+++$ | $h$ |
| $+--,\ {-+-},\ {--+}$ | $k$ |
| $-++,\ {+-+},\ {++-}$ | $a$ |
| $---$ | $r$ |

An infinity point pair $p_i$ leaves the block index unchanged on $E$, and translates it by the coefficient bit $b_i$ on $T$. On the latter it exchanges the patterns $-++$ and $---$. Thus

$$
a_{d+b_i}=r_d,\qquad r_{d+b_i}=a_d.
$$

Summing gives $\sum a_d=\sum r_d$. Since $T_d$ has dimension 48, $2k+a+r=48$. It follows that the dimension of the negative space of $t$ on $E$ is $\sum(k_d+a_d)=49\,152$. The positive space there is $E\cap Ex$, of dimension $98\,580-49\,152=49\,428$.

**Why a cube helps.** The three coefficient flips partition the indices into 256 cubes. Along every edge $a$ and $r$ exchange places. At a regular vertex the even dimension is 24, so

$$
h+k+2a=24,\qquad 2k+a+r=48,\qquad r=2h+3a\ge 3a.
$$

If both parities in the cube contain a regular vertex, we also obtain $a\ge 3r$. Both numbers vanish on the entire cube. Thus $c=1$ there and $k=24$. At every regular vertex of that cube, $t$ negates $W_d$.

The [count](row_signs.py) uses only the binary code. The parities refer to the three infinity bits of the representative below 2,048.

| Regular vertices of even parity | Regular vertices of odd parity | Cubes |
|---:|---:|---:|
| 0 | 1 | 10 |
| 0 | 3 | 12 |
| 2 | 1 | 36 |
| 2 | 3 | 108 |
| 4 | 1 | 18 |
| 4 | 3 | 72 |

This proves the local result on $234\cdot8=1\,872$ blocks and 1,242 singleton spaces. The inequality alone leaves 22 cubes. Even on a cube with $c=1$, counting need not identify which 24 dimensions are negative when extra symbols occur.

## 3. A geometric condition that suffices

Here is where we add a hypothesis. Choose any eight of the nine affine points. For each of their code rows $e$, use the coordinate sign change $Y_e$ defined by the [explicit signed lift](SignLift.md). Its definition requires only the code and chosen coordinates. For the proof, the following parts of the formula suffice.

* On the singleton spaces it takes $W_d$ onto $W_{d+e}$.
* Write $M_d,N_d$ for the sum and difference of the two spin coordinates of $T_d$, tensored with the full 24-space. On $M_d$ the map is $E_e$ up to an overall sign, where $E_e$ has diagonal entries $(-1)^{e_i}$. On $N_d$ it takes the space to $N_{d+e}$ by $E_e$ up to an overall sign.

Require $[t,Y_e]=1$ for each of these eight rows. Equivalently the two spaces $E\cap Ex$ and $T\cap Tx$ are invariant under these coordinate changes. Indeed $Y_e$ preserves $E,T$ and is an isometry. Since $z,t$ commute, the two omitted intersections are the respective orthogonal complements inside $E,T$.

The nine affine coefficients express $\Omega$ as their sum, so adding the selected eight rows reaches every affine offset modulo $\Omega$. We need one starting space from §2 for each pattern on the three infinity bits. Examples are the eight indices

$$
11,\ 15,\ 22,\ 26,\ 267,\ 278,\ 287,\ 290.
$$

These are regular vertices in the covered cubes, one for each infinity pattern. Applying the selected operations shows that $t$ is negative on every $W_d$. This accounts for all 49,152 negative dimensions on $E$. Thus $t=w$ on $E$, and it fixes the remaining even symbols.

We also get $c=1$ everywhere. On $E$ the action just obtained commutes with $p_i$. Since $t^{p_i}=zv$ we have $t=v$ there, excluding both patterns with positive $z$ and $c=-1$. Hence every $a_d$ vanishes, and so does every $r_d$.

## 4. One matrix of size 24 remains

The operator $t$ preserves $T_d$ and commutes with $Y_e$. Inside $T_d$ the subspace whose image under $Y_e$ still belongs to $T_d$ is exactly $M_d$, since $e$ is nonzero modulo $\Omega$. Therefore $t$ preserves $M_d$ and its orthogonal complement $N_d$. Each affine point pair interchanges them by a scalar on the 24 positions. The identity $t^{p_f}=zt$ now gives the two actions $D_d,-D_d$ respectively.

On $M_d$, commutation with the row signs means $D_d$ commutes with the eight $E_e$. On $N_d$ it then gives $D_{d+e}=D_d$. The three infinity point pairs commute with $t$ since $c=1$. They translate the remaining three bits on $M_d$ without changing the 24 positions. Hence $D_d$ is a single orthogonal involution $D_*$, allowing the identity.

The selected rows distinguish every pair of coordinates except the three points at infinity, which have the same pattern. Indeed the omitted affine row gives no more information, since the nine row signs multiply to $-I$. Reading the nine rows of the flag table gives one position for each affine point, the twelve different line restrictions to the affine plane, and the three identical columns of ones. Thus $D_*$ is diagonal on 21 positions and can mix the remaining three. In spin coordinates this says

$$
t|_T=T_\Omega\otimes D_* .
$$

**Why the line equations matter.** Already the diagonal choices give $2^{24}$ possibilities, and every one occurs so far. Conjugate the reference $X$ by the identity on $E$ and on the spin indices below 2,048, acting by $D_*$ at the complementary indices. This change of basis commutes with $z$, the point pairs and the three infinity stars. It gives precisely the displayed $t$ and preserves the fixed diagonal. The resulting $t$ commutes with each $Y_e$ by the preceding formulas. A nonscalar choice cannot be a bit operation, since the bit group acts trivially on the 24-coordinate factor of $T$.

## 5. A vector cannot occupy two different blocks

For $1\le j\le12$ put $y=x^{U^j}$ and $p=p_{-j}$. Assume the line equations

$$
x^{-1}p y=y^{-1}p x.
$$

Set $r=t^{U^j}$, reusing the letter now for an operator. Write $H,J$ for the positive and negative spaces of $t$ on $T$, with subscripts for their blocks. Write $W=\bigoplus W_d$, and $C=E\ominus W$. Since $v=zt$, the signs give

$$
W_d\xrightarrow{x}H_d\xrightarrow{x}J_d\xrightarrow{x}W_d,\qquad Cx=C.
$$

Use primes for the same spaces rotated by $U^j$. The rotation acts by signed permutation on short symbols and preserves the symmetric summand. Hence $t$ preserves $C'$ on the even side.

There are bits $b,k$ with $t^p=z^b t$ and $r^p=z^k r$, by §2 and the rotation rule on point pairs. Conjugating $z$ by the two equal words above gives

$$
r^{1+b}t^y=t^{1+k}r^x .
$$

On $T$, $r$ is the rotated spin operation tensored with $R^{-j}D_*R^j$, where $R$ is the 24-dimensional rotation. Its spin operation takes $T_d$ onto $T_{d+u_j}$ for a **nonzero** shift $u_j$ modulo $\Omega$. This is the translation part of the rotated all-ones operation, computed for all twelve turns in [the check](row_signs.py).

Apply the equality to a vector of $W_d$ and inspect its tensor component.

* On the right, the initial power of $t$ acts by a scalar. The vector passes through $J_d$ under $x^{-1}$, then through $T_{d+u_j}$ under $r$. Only its $H_{d+u_j}$ part returns to the tensor under $x$. Thus the tensor output lies in $J_{d+u_j}$.
* On the left, the initial power of $r$ keeps the input in $E=C'\oplus W'$. The $C'$ part stays there under $y^{-1}ty$. The $W'$ part passes through $J'$ under $y^{-1}$, and its tensor output under the remaining two operations belongs to $J'$.

But $J'$ is the negative eigenspace of $r$ on $T$. It contains no nonzero vector supported on one block, because $r$ moves that block to a different one. The tensor output is zero. As $W_d x^{-1}=J_d$, this proves $r$ takes $J_d$ into $J_{d+u_j}$. Orthogonality then gives $[t,r]=1$ on $T$.

## 6. Why thirteen removes the coordinate choices

The spin translations $T_\Omega$ and its rotated copies commute. This follows from their expressions as products of stars and $z$, or from the binary check. Cancelling the spin factors above gives

$$
[D_*, R^{-j}D_*R^j]=1
$$

for every turn. Conjugating gives pairwise commutation of all thirteen conjugates. Their joint eigenspaces are permuted by $R$. Any orbit of length thirteen would give a nonzero fixed vector. Take any nonzero vector in one space and add its thirteen images. They belong to different summands, so the sum cannot vanish.

Yet $I+R+\cdots+R^{12}=0$ over the ternary field, as verified from the 24 by 24 matrix. Since 13 is nonzero in that field, there is no such fixed vector. Primality of 13 now implies every joint eigenspace is invariant. Thus $D_*$ commutes with $R$. On the 21 individually distinguished positions, the entries of $D_*$ must agree wherever $R_{ij}\ne0$. The graph using just these 21 positions is connected, so their sign is a single scalar $\lambda$.

What about the three points at infinity? In the coordinate order of [the construction](FromFlag.md), the submatrix of $R$ with rows $P_2,P_4,P_{10}$ and columns $P_1,P_3,P_9$ is

$$
B=\begin{pmatrix}1&-1&-1\\-1&1&-1\\-1&-1&1\end{pmatrix}.
$$

Its determinant is $-4$, nonzero modulo three. Commutation gives $\lambda B=B D_*|_{\{1,3,9\}}$. This forces the last three positions to have the same scalar action. Hence $D_*=\pm I$.

This leaves $t=w$ or $zw$. The [two-trace argument](FrameTest.md#3-two-traces-exclude-the-opposite-orientation) excludes $zw$ using $j=1$ and the two different traces $8,-8$ modulo three. The proof is complete under the row invariance hypothesis.

## What to try to break

The first open implication is the one in §3. Do the original line equations and the product of the thirteen **calculated** star words imply that the two common subspaces are invariant under the eight row signs? The product identity for the given bit operators is a different statement. Using the formula $Y_e=X^{-1}\widehat T_e X$ for the known solution in place of a formula for the unknown $x$ would assume exactly the compatibility we need to explain.

A narrower target is to prove the invariance just on $T$, or to prove directly that one forced singleton space can be transported to all the others. Neither follows from the counts in §2 alone.

To reproduce the finite inputs with Python and NumPy, run these commands in this directory.

~~~sh
python3 -B row_signs.py
python3 -B frame_test.py
~~~

The scripts verify the binary and matrix facts used in the argument. The deductions involving an arbitrary $x$ are a paper proof for review.
