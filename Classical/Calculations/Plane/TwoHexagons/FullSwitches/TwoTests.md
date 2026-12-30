# Two returns determine the turn up to one half-turn

[Overview](README.md) · [How to build the operators](ExactPaths.md) · [Small certificate](TwoTests.py) · [Output](TwoTests.txt)

**Proposed theorem for review.** Fix the signed switches and tensor construction below. There are two specified return paths. If each preserves the old pairs of marks and changes an even number of signs on every mixed triangle, the third-turn is determined up to conjugation by an available half-turn. Both answers generate the same group with the prescribed operations.

The number two counts **paths**. Each test ranges over many marks and triangles. The proof uses one cycle of length 23. It assumes a particular action on the two new spaces. It does not derive that action from the old distances or check the presentation of the Monster.

## The picture behind the proof

Every old ray has two marks. The midpoint tells us which ray we are on. Their difference tells us which mark is which. For a return that fixes all midpoints, all even differences, and all pairs, only the signs on odd differences remain to be determined.

![A triangle has two odd sides and an even base. If the base is fixed, both other sides must change together.](TwoTests.svg)

Take two odd shortest rows with dot product 16, so that their difference is an even shortest row. The sign rule on this triangle says the two odd signs agree. This equality propagates to every odd ray.

Indeed the odd rows, up to overall sign, are

$$
r_j(d)=(-1)^d(\mathbf1-4e_j),
$$

where the sign change is coordinatewise and $d$ runs through the extended binary Golay code modulo complement. At fixed $d$ any distinct $i,j$ give dot product 16. To pass from $d$ to $d+O$ for a codeword $O$ of weight eight, choose any $j$ outside $O$. Then $r_j(d)$ and $r_j(d+O)$ have dot product $32-2\cdot8=16$. These octads generate the code. This proves connectivity and gives a sufficient list of triangles to test.

An alternative [using only angle comparisons](Angles.md) gives the same scalar conclusion without requiring preservation of old pairs in advance.

The remaining question is why agreement up to one sign on the old drawing should determine a map on two entire new spaces.

## Specify the experiment

The old span consists of the 49,428-dimensional common part $U$ and the 49,152 odd differences $W_0$. The two new spaces $W_1,W_2$ each have dimension 49,152. Work in [the tensor construction](SpinSwitch.md), ordered here with the coordinate factor first. In [the explicit basis](ExactPaths.md), $W_1$ has raw basis $|j,0,d\rangle$, $W_2$ has $|j,1,d\rangle$, and $d$ ranges through the 2,048 codewords avoiding position 1. Denote this 11-dimensional code by $D$. We choose the representative avoiding 1 whenever a permutation acts modulo complement.

Use the displayed half-turn $z$ which fixes the old span and negates both new spaces. Write $X_a$ for the lifted switch of label $a$, $m=8e_1$, and $P=X_{\mathbf1-4e_1}$. The known turn $\tau$ cycles $W_0,W_1,W_2$, conjugates $z$ to $X_m$, and satisfies $P\tau P=\tau^{-1}$. The candidate $T$ must have cube one, agree on $U$, cycle the same three subspaces in the indicated order, and satisfy $PTP=T^{-1}$.

Use the two [code permutations](HalfTurn.md#the-small-permutation-certificate)

    π = (1 6 21 14 4 13 7 3 22 16 18 2 9 8 20 17 11 15 5 23 19 12 24)
    σ = (1 2)(3 4)(5 6)(7 8)(9 10)(11 12)(21 22)(23 24).

Use exactly the [signed permutation lifts](Slots.md#lifting-a-permutation-so-it-commutes-with-the-turn) $G_\pi,G_\sigma$ commuting with $\tau$. For an octad $a$ write $X(a)=X_{2\mathbf1_a}$ and let $Y(a)$ be the signed coordinate reversal given by the [explicit formula](ExactPaths.md#putting-the-third-turn-in-the-same-coordinates), so $Y(a)=\tau X(a)\tau^{-1}$. Take

    t = 3 5 7 8 11 16 18 22
    e = 3 4 5 7  9 11 14 15.

Products act on column vectors, rightmost first. The letters $t,e$ here label the two octads for these tests, independently of the worked example in the earlier note. The two tests use

$$
g_1=G_\pi,\qquad g_2=X(t)Y(e)G_\sigma.
$$

For each $g$ apply the return

$$
\Delta_g=T^{-1}gT\,R_g^{-1}.
$$

Here $p=\mathbf1-4e_1$ and the fixed comparison operators are

$$
R_{g_1}=G_\pi,\quad
R_{g_2}=(zX_m)^{b(p,2\mathbf1_t)}P Y(t) P\,X(e)G_\sigma.
$$

These are comparisons with **fixed operators**. The reference turn need not be a generator. The formulas for $Y$ and $G$ use only coordinate moves with signed lifts and correcting switches. They give $R_g=\tau^{-1}g\tau$. For the first factor of $g_2$, move the mirror through the turn, use $PX(t)P=z^{b(p,2\mathbf1_t)}X(t)$, and note $\tau^{-1}z\tau=zX_m$. The bit in this example is zero. Changing the signed lifts independently while keeping the same coordinate permutations could change the test.

Both returns fix $U$ pointwise, including every midpoint. Require that each send the original marks to original marks, and that on each triangle of two odd rays and their even difference the product of the three sign changes be positive. By the picture above each return is scalar on $W_0$.

## Why two paths suffice

Set $B=(T\tau^{-1})|_{W_1}$. All the operations $g_i$ preserve $W_1$. Transport the two scalar conclusions along $\tau$. They give

$$
B^{-1}g_i B=\pm g_i\quad\text{on }W_1.
$$

It follows that $B$ commutes **exactly** with $g_2^2$, all its conjugates by words in $g_1,g_2$, and all products of those conjugates. Denote the resulting subgroup on $W_1$ by $N$.

### 1. Separate a change of codeword from a change of signs

Suppress the zero in the raw basis. The elements of $N$ have the form

$$
|j,d\rangle\longmapsto
(-1)^{v_j+Q_v(d)+\ell(d)}|j,d+u\rangle,
\qquad Q_v(d)=|v\cap d|/2\pmod 2,
$$

where $u,v\in D$ and $\ell$ is an affine bit function independent of $j$. Keep just the pair $(u,v)$. Products add these pairs.

Here are details verifying the bookkeeping. The polar form of $Q_v$ on $d,f$ is $|v\cap d\cap f|$ modulo two, so translating its input adds an affine function. Also $Q_{v+w}+Q_v+Q_w$ is linear. Complementing $v$ or $d$ does not change $Q_v(d)$ since code weights are divisible by four. Complementing $v$ changes $v_j$ by a constant. On this basis $X(t)$ translates $d$ by $t$ with a linear sign, since the bilinear form vanishes with an edge label on the right. The action of $Y(e)$ has bit $e_j+Q_e(d)$ up to a constant. A pure lift $G_\rho$ permutes $j,d$ and adds a quadratic bit on $d$ alone. Its conjugation of a translation therefore adds only an affine bit to the transported rule. Consequently conjugation by either $g_i$ just permutes the two recorded labels. Since $G_\sigma^2=1$, the initial pair for $g_2^2$ is

$$
(t+\sigma t,\ e+\sigma e).
$$

Here is the whole calculation with sets. Write $a=g_2^2$ and call its pair $(u,v)$. Addition of sets means symmetric difference.

    u  = 3 4  5  6 11 12 21 22
    v  = 5 6  7  8  9 10 11 12
    πu = 13 14 15 16 21 22 23 24
    πv = 3 8 10 15 20 21 23 24

Two features matter. First $u,v$ meet in four places. Second $\sigma$ fixes $\pi u$ as a set but moves $\pi v$.

### 2. Read the codeword in four places

Square $a$ once more. The translation cancels. The two copies of $v_j$ cancel. The affine remainder adds only a constant, leaving $Q_v(d+u)+Q_v(d)$ up to that constant. Thus $g_2^4$ reads the sign

$$
(-1)^{d_5+d_6+d_{11}+d_{12}+c}
$$

for some constant bit $c$. The four-place reading is nonzero on $D$. Otherwise the four-set would be perpendicular to the full code, since it also meets the all-ones word evenly. By self-duality it would be a codeword of weight four, impossible.

**Why the cycle suffices.** The action of $\pi$ on $D$ has no nonzero fixed word. A fixed class modulo complement is actually fixed since 23 is odd. A word constant on the 23 places is either trivial modulo complement or has weight one or 23, both impossible for a nontrivial class. The same absence of fixed vectors holds on the dual since $1+\pi$ is invertible. Every nonzero invariant subspace of either space therefore has its nonzero vectors in orbits of size 23. If its dimension is $k$, then $23$ divides $2^k-1$. The order of 2 modulo 23 is 11, since $2^{11}-1=23\cdot89$ and 11 is prime. As $D$ has dimension 11, that subspace must be the entire space.

Consequently the cyclic translates of this one reading separate all 2,048 codewords. Their signs are diagonal and $B$ commutes with them. So $B$ cannot mix different $d$.

### 3. Read the position in eight places

Put $b_0=g_1 a g_1^{-1}$. Its pair is $(\pi u,\pi v)$. Compare $b_0$ with its conjugate by $g_2$. Their quotient is in $N$ and has pair

$$
(0,w),\qquad w=\pi v+\sigma\pi v=\{3,4,7,8,9,10,21,22\}.
$$

On a fixed codeword this gives the sign $(-1)^{w_j}$ up to a common factor. The cyclic translates of $w$ span $D$ by the same counting argument. Codewords separate any two positions, since otherwise the pair would be perpendicular to the full code. Thus $B$ is diagonal.

The translates of $u$ span $D$ as well. Commuting with conjugates of $a$ makes the diagonal entries independent of $d$. Each of $\pi,\sigma$ fixes some position, so neither projective commutation can have a minus sign. Together the permutations are transitive. All diagonal entries are equal.

The optional [replay](TwoTests.txt) checks both separating families, verifies the signs on all 49,152 positions of the first new space (the fourth-power constant is one), and independently finds rank 22 for the orbit of $(u,v)$. The proof above uses no rank computation.

Thus $T$ agrees with $\tau$ or $-\tau$ on $W_0$. The relation $T^{-1}=PTP$ determines the arrow $W_2\to W_0$ with the same sign. The cube determines the last arrow. Exactly two possibilities remain,

$$
T=\tau\quad\text{or}\quad T=z\tau z.
$$

Both pass the comparisons on the whole space, since $z$ commutes with both $g_i$ and both $R_{g_i}$. The groups coincide because $z$ is present.

## Why one such test cannot suffice

Take any single comparison of this form with $g$ preserving the three spaces and the common part. Choose a nonscalar orthogonal matrix $B$ on $W_1$ commuting with $g|_{W_1}$. Use that restriction itself if it is nonscalar, and any reflection otherwise. Define $C$ to be the identity on the original marks, $B$ on $W_1$, and $PBP^{-1}$ on $W_2$. Then $C$ commutes with the mirror. The turn $C\tau C^{-1}$ satisfies the required reversal and cube, and its one return is the identity on every old point because $B$ commutes with the tested operation there after transport to $W_1$. Its first arrow differs by more than a common sign.

Thus two is sharp for this particular format of testing the old points, with these starting conditions. This lower bound would not apply to testing an entire matrix on the new spaces.

## What is still being assumed?

This is a uniqueness argument inside a specified construction, with an explicit example for existence. The signed row operators, the tensor action, the mirror, and the tests on mixed triangles are inputs. In particular, merely knowing the signs on coordinate octads gives no comparison between odd rays. [A two-position change](Strong.md) passes an extensive weaker test and has infinite order in the resulting group. Deriving the two tests from a more elementary geometry, or replacing the prescribed tensor action, would go further.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
