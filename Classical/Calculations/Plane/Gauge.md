# The rotation fixes the common basis up to signs

*AI-generated classical proof proposal for independent review · [Finite checker](gauge.py) · [First half of the argument](CycleFreedom.md)*

The [common-basis calculation](CycleFreedom.md) leaves one orthogonal matrix $B$ on 24 coordinates. Each of the 2,048 maps $F_d$ is $B$ multiplied on the left by a diagonal sign matrix. We prove that **one may choose $B$ to commute with the coordinate rotation $R$**. No singleton image is assumed.

Here is the idea. Each nontrivial power of the rotation has a dense square of 16 rows and 16 columns. Symmetry of a product of two lines determines this square up to row and column signs. The squares for different powers overlap in twelve places. Checking the zeros of the products makes their signs consistent. Every one of the 576 matrix entries can then be read from two of the squares.

![The first two coordinate rotations with the twelve shared rows aligned. Navy entries are one, gold entries are minus one and white entries are zero.](../../Papers/figures/rotation-squares.svg)

The [diagram](rotation_picture.py) reorders the rows and columns separately for each power. It shows the actual entries modulo three.

## What changes under a basis change

Keep the hypotheses and right actions of [CycleFreedom](CycleFreedom.md), using either the four exact star identities or the [alternative hypotheses](FrameTest.md). Change coordinates by $B^{-1}$ on the 24-dimensional factor of the tensor space and leave the other summands alone. Thus each $F_d$ becomes diagonal with entries $\pm1$. The rotation on this factor becomes $B R B^{-1}$, with all other parts of $U$ unchanged. We work over $\mathbb F_3$. Put

$$
 A_j=R^j,\qquad C_j=B R^j B^{-1},\qquad j\in\mathbb Z/13.
$$

In particular $C_{-j}=C_j^{\mathsf T}$. Our goal is $C_1=L R L$ for a diagonal sign matrix $L$. Then $LB$ commutes with $R$, and replacing $B$ by $LB$ in the original decomposition only changes the row signs.

For $j\ne0$, let $D_j$ be the sixteen indices of the rows of $A_j$ with sixteen nonzero entries. All these rows have support $D_{-j}$. This is a finite check on the [given rotation](FromFlag.md#4-two-lifts-of-the-same-rotation). The notation $D_j$ in this note refers to sets of positions.

## Reading an entry twice

For the moment fix $j$. Put $p=p_{-j}$ and $y=x^{U^j}$ in the changed basis. The line equation says that $T=x^{-1}p y$ is its own inverse. As an isometry it is self-adjoint. Test this on the orthonormal basis $M_{d,i}$.

Call $(d,i)$ active if $W_{d,i}$ is a signed singleton $W_{e,k}U^j$ in the rotated frame. Write $(d,i)\mapsto(e,k)$ for this correspondence. The assignment is independent of $B$ because it uses only the short labels. The projection of $M_{d,i}T$ onto the tensor space is

* zero at an inactive index,
* $\pm M_{e,k}U^j$ at an active index.

Indeed $x^{-1}$ takes $M_{d,i}$ to a signed $W_{d,i}$, and $p$ acts diagonally there. Only a rotated singleton can enter the tensor space under $y$ from the short symbols. The signs are allowed to depend on the active index.

Let $g_{et}$ be the overlap of the spin part of $M_e U^j$ with that of $M_t$. The checker uses the dot product of the unnormalized spin vectors, which differs from the overlap coefficient by a common factor of two. Its zero pattern is known since the change of basis affected only the coordinate factor. For $(d,i)\mapsto(e,k)$, the coefficient against $M_{t,l}$ is therefore

$$
 \epsilon_{di}\,g_{et}\, C_j[k,l].
$$

If $(t,l)$ is inactive, symmetry makes this coefficient zero. Otherwise, with $(t,l)\mapsto(u,r)$, symmetry gives

$$
 \epsilon_{di}\,g_{et}\,C_j[k,l]
 =
 \epsilon_{tl}\,g_{ud}\,C_j[r,i].
 \tag{1}
$$

Here and below $\epsilon$ may also depend on $j$. This is why only the zero pattern of the overlaps and a comparison with the reference solution are needed.

## One row of tests controls a square

For $j=1,\ldots,6$ the checker first verifies that for each $k\in D_j$ and $l\notin D_{-j}$ one can choose an active first test and an inactive second test with $g_{et}\ne0$. Hence $C_j[k,l]=0$. Orthogonality gives the other off-block zeros, since the sixteen rows now form a basis on the sixteen permitted columns. Transpose gives the other six powers.

The next observation makes the comparison short. Fix one code row $d$ and let $i$ run through $D_{-j}$. In the rows below all sixteen pairs are active. **All sixteen images have the same coordinate $k$.** Their spin indices $e$ vary, but the set of 32 indices $t$ with $g_{et}\ne0$ is also the same for all of them.

| Power $j$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Code row $d$, starting at 0 | 1 | 0 | 1 | 0 | 0 | 0 |
| Coordinate $k$, starting at 1 | 2 | 2 | 4 | 4 | 5 | 6 |

Choose any of those $t$ and any $l\in D_{-j}$. The reverse test is active, with $(t,l)\mapsto(u,r)$ and $g_{ud}\ne0$. As $t,l$ vary, $r$ runs through all of $D_j$. These are finite checks on the given rotation and short labels.

For fixed $t,l$, the right side of (1) reads an entire row as $i$ varies. The left side uses just one matrix entry $C_j[k,l]$. That entry cannot vanish since the whole reverse row would vanish. All entries of the square are therefore nonzero.

Divide (1) by the identical comparison for the reference move $X$ with rotation $R$. The spin factors cancel. With $\eta$ denoting the ratio of the two choices of $\epsilon$, the result is

$$
 \frac{C_j[r,i]}{A_j[r,i]}
 =\eta_{di}\left(\eta_{tl}\frac{C_j[k,l]}{A_j[k,l]}\right).
$$

The factor outside the parentheses depends only on $i$. For each $r$ choose one pair $t,l$ giving that row. The parenthesis then depends only on $r$. Thus every large square agrees with the reference up to row and column signs.

Write $u_{j,i}$ for the row signs on $D_j$. By transposition the column signs for $j$ are row signs for $-j$. Coordinate 1 lies in all twelve sets. Normalize its row sign to $+1$ in each power, keeping an overall sign $\sigma_j=\sigma_{-j}$ on the square. Then

$$
 C_j[s,t]=\sigma_j u_{j,s} A_j[s,t] u_{-j,t}.
$$
## Twelve overlapping squares

Take distinct nonzero $j,k$. The intersection $I=D_j\cap D_k$ has twelve positions. In the product $C_{-j}C_k=C_{k-j}$ choose $s\in D_{-j}$ and $t\in D_{-k}$. The entire computation uses the two large squares. If exactly one of $s\in D_{k-j}$ and $t\in D_{j-k}$ holds, the result must be zero. Cancelling the outer signs gives

$$
 \sum_{i\in I} A_{-j}[s,i] A_k[i,t]\,u_{j,i}u_{k,i}=0
 \quad\text{in }\mathbb F_3.
$$

For each of the 66 pairs test the $2^{11}$ patterns for the twelve products $v_{jk,i}=u_{j,i}u_{k,i}$ with the first sign positive. Four patterns pass.

**A third power distinguishes the four choices.** On each triple intersection we must have

$$
 v_{jk,i}=v_{jh,i}v_{hk,i}.
$$

For every third power $h$ compare the candidate on the left with the sixteen possible products on the right, restricting all three patterns to the shared positions. For each pair, only the all-positive candidate passes every third-power test. The checker uses the original lists of four throughout. No selection for one pair depends on an earlier selection for another pair.

Consequently $u_{j,i}=L_i$ is independent of the power whenever position $i$ occurs. Conjugate the $C_j$ by $L=\operatorname{diag}(L_i)$. Each large square is now just $\sigma_j$ times its reference square.

The same product gives $\sigma_j\sigma_k=\sigma_{k-j}$ by choosing $s\in D_{-j}\cap D_{k-j}$ and $t\in D_{-k}\cap D_{j-k}$. The reference entry there is nonzero. Setting $\sigma_0=1$ and using $\sigma_{-j}=\sigma_j$ gives a homomorphism from the cyclic group of order thirteen to the two signs. All signs are therefore positive.

Finally every ordered pair of positions $(s,t)$ has some $1\le j\le11$ with $s\in D_{-j}$ and $t\in D_{-j-1}$. The product $C_{-j} C_{j+1}$ computes entry $(s,t)$ of the first power from two large squares. Thus after conjugation the entire first power is $R$. In the original coordinates this proves $C_1=L R L$.

The [sign argument](CycleFreedom.md) now applies. With the extra condition on the fixed diagonal units, the [two-line argument](LineRigidity.md) treats the remaining blocks. This proves a conditional uniqueness statement about the second move up to simultaneous change of basis. The bit representation, rotation and local hypotheses remain substantial inputs.

## Verification

Run `python3 -B gauge.py` from this directory with NumPy. The program generates the reference coordinate rotation, the permutation of short labels and the spin transformation from [fromflag.py](fromflag.py). It checks the stated supports, the four candidate patterns and the triple comparisons by exact arithmetic. The finite tests are part of the proposed proof and are open to independent replication.
