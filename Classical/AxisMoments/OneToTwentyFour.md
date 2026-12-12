# How one direction can force 23 more

[Research plan and controls](FirstCoordinate.md) · [Mode calculations](FlatModes.md) · [Exact checks](one_to_twenty_four.py) · [From matrices to Ising vectors](MatrixAxes.md)

**Classical proof proposal · 12 December 2026.** AI-generated for expert review. The existence of the starting state remains open. The result below gives a different proof of part of the [earlier charge-one argument](../Notes/Reason-geometry.md).

In a theory with total central charge 24, suppose we can isolate one unit of energy and detect a particular fluctuation of it at weight four. How much of the other 23 units can we recover?

The proposed answer is **all of them**. Three traces count 23 directions. Each requires at least one unit of the remaining central charge. With no room left, positivity forces the squares of those directions to satisfy the equations for separate energy contributions. Their mutual products then give the geometry of real symmetric matrices of order 24. This explains the origin of the coordinates conditional on the first one.

## Statement and a test using only multiplication

Let $V$ be a strongly rational holomorphic VOA of CFT type with central charge 24, $V_1=0$ and a compact real form with positive invariant form. Normalize the vacuum to have norm one. Write $B$ for real weight two, $xy=x_1y$ for its commutative product in ordinary VOA modes, and $\omega$ for the total stress. Assume

$$
e^2=2e,\qquad (e,e)=1/2 .
$$

Put $f=\omega-e$, $L_n=e_{n+1}$, $D=L_{-1}$, $H=L_0$, $E=\ker(H-I)$ in $B$. The two commuting Virasoro actions have charges 1 and 23 and nonnegative energies. Write $P$ for the space in ambient weight four of $e$-primaries of complementary energy zero. In particular $H=4$ there. All spaces and choices in the proof are real.

**Claim.** If $P\ne0$, the multiplication table on $B$ contains the symmetric matrices of order 24 with product $AB+BA$ and form $\operatorname{tr}(AB)/2$, with $e$ as a diagonal unit. Consequently there are two perpendicular Ising vectors by the [matrix argument](MatrixAxes.md). The [theorem of Abe, Lam and Yamada](https://arxiv.org/pdf/1705.09022#page=10) identifies $V$ with Moonshine, and [Höhn and Seysen, Theorem 5.7](https://arxiv.org/pdf/2508.01037#page=25) identify its full automorphism group with the Monster.

**A sufficient input entirely in weight two** is a unit $x$ satisfying

$$
ex=x,\qquad e(x^2)=4e,\qquad \|x^2\|^2>8/3 .
$$

Indeed the [mixed norm formula](FlatModes.md#squares-in-different-directions) on $x,x$ gives

$$
\|x^2\|^2=8/3+2\|\operatorname{proj}_P x_{-1}x\|^2 .
$$

In that calculation $x^2-2e$ must have $H$-energy zero, which is precisely the middle equation. The proof works on this one vector. No maximality, motion or condition on the remaining vectors of $E$ is needed. The [earlier four-point calculation](../Notes/Reason-geometry.md#1-a-norm-identity-from-four-equal-insertions) also allows an energy-one part in the square. The [quartic calculation](CoordinateQuartic.md) gives a direct mode proof of that more general test. In the known example $e$ is a coordinate projector and $x$ is an off-diagonal matrix unit involving that coordinate. Its square has squared norm four.

## 1. Choose a weight-four state

For $J,K\in P$ put

$$
J\circ K=-\operatorname{proj}_P(J_3K)/60,\qquad Y_J=J_3 .
$$

This product has symmetric trilinear form. The fields are ambient primaries of weight four. Adjunction gives symmetry in the last two entries, and translation terms in skew symmetry pair to zero with a primary. Maximize $(J\circ J,J)$ on $\|J\|^2=54$. Then

$$
J\circ J=\mu J,\qquad \mu\ge0,\qquad
(J\circ K,K)\le(\mu/2)\|K\|^2\quad(K\perp J).
$$

These are the first and second variations of the cubic. Put $Y=Y_J$. Since $J$ has zero complementary energy, its modes commute with the complementary Virasoro action. The symmetric operator $Y$ preserves $H$-energies on $B$ and kills $e$.

Here are the inputs from [the weight-four calculation](FlatModes.md#two-identities-on-weight-two). On the energy $h$ subspace of $B'=B\cap e^\perp$ write

$$
A=4h^2-h,\qquad B_*=\frac{-908h^2+515h-27}{70},\qquad
S=(h-1)(h-1/16)(h-9/16).
$$

The two operator identities become

$$
Y^2=-AB_* I+(A+B_*)\mu Y,\qquad S(\mu Y-AI)=0 . \tag{1}
$$

We also use the [trace calculation](FlatModes.md#one-primary-and-three-traces)

$$
\operatorname{tr}_{B'} H^kY=0\quad(0\le k\le2),\qquad
(\operatorname{tr}_{B'}H^k)_{k=0}^4=(196883,16405,3577,1450,1499/2).
$$

**Scope of those inputs.** The older argument assumes a local maximum. The two identities use only the pure weight-four product, Virasoro descendants and the fact that every vector of $B'$ is an $e$-primary, by $V_1=0$ and orthogonality. Their polynomial derivation allows $h>1$. The moment calculation uses [two commuting energies](MixedMaximum.md#a-degree-seven-test) before any restriction on the transverse spectrum. The vanishing traces use the one-point functions of $J,L_{-2}J,L_{-2}^2J$ and work for every $J\in P$. We do not import the dimension bound or the claim that $P$ is a line.

## 2. A restriction on three products

For $x,y,z\in E$ let their $Y$-eigenvalues be $a,b,c$. We claim

$$
(a+b+c)(z,xy)=0 . \tag{2}
$$

This controls what happens when the spectrum of $H$ takes only a few values.

First, for $x$ as above,

$$
J_2x=2aDx,\qquad J_1x=a(-4L_{-2}+7D^2)x/3 .
$$

Use $[L_n,J_j]=(3(n+1)-j)J_{n+j}$ because the translation of $J$ is $DJ$. Apply $L_1$ to $J_2x$ and $L_1,L_2$ to $J_1x$. For the latter the coefficients $u,v$ of $aL_{-2}x,aD^2x$ satisfy $3u+6v=10$ and $9u/2+6v=8$.

To check for missing primary terms, subtract the proposed descendants in order. Each residual is killed by $L_1,L_2$ and by the complementary positive modes, since these commute with the modes of $J$ and annihilate $x$. Thus it is a joint highest vector. Pairing it with $J_j x$ is the same up to sign as pairing it with $x_j J$, since all translation terms in skew symmetry vanish by adjunction. The [energy-one null relation](FlatModes.md#conventions-and-selection-rules) allows only primary energies $1,4,9$ for the latter product with input energy four. The residuals have energies two and three. Orthogonality to the descendants now makes each residual zero, also when $a=0$.

Take the matrix coefficient from $y$ to $z$ of

$$
[J_3,x_1]-[J_2,x_2]=(J_1x)_3+2(J_2x)_2+(J_3x)_1 .
$$

Writing $C=(z,xy)$, the right side gives $(2-4+1)aC=-aC$ by the primary recursion. In particular the insertions $L_{-2}x,D^2x,Dx$ give $2C,2C,-C$. The left side gives $(c-b)C+2bC$, since $x_2y=0$ and $(z,x_2Dy)=C$ by the energy commutator. This proves (2).

## 3. Why the coefficient is exactly one

If some energy has $AS\ne0$, (1) gives $\mu Y=AI$ and $Y^2=A^2I$ there. Thus $\mu=1$.

There is a genuine exception to check. If $AS=0$ throughout $B'$, the moments force the following multiplicities by interpolation.

| Energy | $0$ | $1/16$ | $1/4$ | $9/16$ | $1$ |
|---|---:|---:|---:|---:|---:|
| Multiplicity | 33,166 | 141,312 | 16,192 | 6,144 | 69 |

We first show that some triple in $E$ has nonzero cubic pairing in this case. Otherwise $EE\perp E$. For $x\in E$ put $c_x=x^2-2\|x\|^2e$. By selection $Hc_x=0$. The [simultaneous diagonalization and mixed norm formula](FlatModes.md#diagonalizing-the-pure-operators) give an orthonormal basis $x_i$ of $E$ for which the $c_{x_i}$ are pairwise perpendicular. Here the only use of maximality in that calculation was to obtain $EE\perp E$, which we are assuming for contradiction.

Every unit $x\in E$ now has $(x^2,x)=0$. The [sharp slope bound](Slope.md#the-sharp-bound) gives $\|x^2\|^2\le8$. Equality would give $(x^2)^2=8x^2$ by the two perpendicular maximizing directions in that proof. This is impossible. Pairing with $e$ gives $4$ on the left and $8$ on the right, since $e(x^2)=4e$. Thus $\|c_x\|^2<6$. But $(f,c_x)=1$, so Bessel's inequality gives

$$
23/2=\|f\|^2\ge\sum_{i=1}^{69}\|c_{x_i}\|^{-2}>69/6 .
$$

This contradiction proves the assertion about the cubic.

Choose an eigenbasis of $Y$ on $E$. At $h=1$ the polynomial in (1) is $Y^2+3\mu Y-18I=0$. Its roots have opposite signs. By (2) three of the roots with repetition have sum zero. With $\mu\ge0$ and product $-18$ the roots must be $3,-6$. Thus $\mu=1$ in this case as well.

## 4. Select 23 directions and rule out extra components

With $\mu=1$, (1) forces $Y=A$ away from the three roots of $S$. At those roots its eigenvalues are $A$ or $B_*$. The three traces give a Vandermonde system for the multiplicities $n_h$ of $B_*$,

$$
\sum_{S(h)=0} h^k(B_*-A)n_h
 =\operatorname{tr}_{B'}(H^{k+1}-4H^{k+2})\quad(0\le k\le2).
$$

In the order $1,1/16,9/16$ this gives $23,94208,4096$. In particular

$$
U=\{x\in E:Yx=-6x\},\qquad \dim U=23 .
$$

Two inputs in $U$ cannot couple to any vector of $E$, by (2) since $12$ is absent. Thus $UU\perp E$.

There could be more than one pure primary at weight four. To control all of them, compress the first identity of [the general mode calculation](FlatModes.md#two-identities-on-weight-two) to $E$ before making the stationary choice. For arbitrary $K\in P$ homogeneity gives

$$
Y_K^2=18\,\frac{\|K\|^2}{54} I-3Y_{K\circ K}\quad\text{on }E .
$$

Polarize in $J,K$ with $K\perp J$. Between $x,y\in U$ this gives

$$
-12(y,Y_K x)=-6(y,Y_{J\circ K}x).
$$

The symmetric map $K\mapsto J\circ K$ preserves $J^\perp$ and has every eigenvalue there at most $1/2$ by the second variation. In particular it has no eigenvalue two. The last display therefore forces $(y,Y_Kx)=0$ on $J^\perp$. By adjunction and skew symmetry,

$$
m(x,y)=\operatorname{proj}_P x_{-1}y=-(x,y)J/9\quad(x,y\in U).
$$

Now apply the [mixed formula](FlatModes.md#squares-in-different-directions) on $U$. For clarity, its use on a subspace requires that the three products $x^2,xy,y^2$ have zero projection on the **whole** of $E$. This is exactly what (2) gave. After removing the stress line all three products have energy zero. The mode calculation uses those vectors and the full orthogonal projections to primary spaces. It requires no closure of $U$ under other modes. We obtain

$$
(c_x,c_y)=\tfrac23(x,y)^2+2\|m(x,y)\|^2=2(x,y)^2 . \tag{3}
$$

## 5. Why the squares must be stresses

This is the step where the number 23 has geometric force. Choose any orthonormal basis $x_1,\ldots,x_{23}$ of $U$. Put $c_i=c_{x_i}$. These perpendicular vectors have squared norm two and $(f,c_i)=1$. They account for the entire squared norm of $f$, so

$$
\sum_i c_i=2f.
$$

For $Q(v)=(v^2,v)$ and any $i$, [Norton's inequality](PottsSquare.md#what-the-remainder-measures) gives

$$
8+Q(c_i)=Q(x_i^2)\ge\|x_i(x_i^2)\|^2\ge\|x_i^2\|^4=16.
$$

In the other direction, every term in the following sum is nonnegative since $(c_j,c_i^2)=(x_j^2,c_i^2)\ge\|x_j c_i\|^2$ by $ec_i=0$. Hence

$$
8=(2f,c_i^2)=\sum_j(c_j,c_i^2)\ge Q(c_i).
$$

Equality holds throughout. This gives $x_i(x_i^2)=4x_i$. The positive semidefinite form $(x_i^2,b^2)-\|x_i b\|^2$ vanishes at $b=x_i^2$. Differentiating there gives $(x_i^2)^2=4x_i^2$, so $c_i^2=4c_i$ and $c_i x_i=2x_i$.

Any unit vector of $U$ can be included in the basis. Thus for **every** such $x$, the vector $f_x=c_x/2$ is a charge-one stress perpendicular to $e$, with $f_x x=x$. The formula

$$
e\cos^2 t+f_x\sin^2 t+x\sin t\cos t
$$

gives the rotation of one coordinate into another. It does not assert a continuous group of automorphisms.

For a direct check of the matrix products, extend $f_x=c_x/2$ to all of $U$ and write $F(x,y)=xy/2-(x,y)e$ for its symmetric bilinear form. By (3), $(f_x,f_y)=(x,y)^2/2$. When $x\perp y$, the nonnegative operator of multiplication by $f_x$ kills both $y$ and $f_y$, as their quadratic forms against it vanish. Differentiating $f_x^2=2\|x\|^2 f_x$ toward $z\perp x$ gives $f_x F(x,z)=\|x\|^2 F(x,z)$. Decompose $y$ along $x$ and its perpendicular complement to get

$$
f_x y=(x,y)x,\qquad f_x f_y=2(x,y)F(x,y).
$$

These formulas give all products by bilinearity. In the block decomposition $\mathbb R\oplus U$, map the first diagonal unit to $e$, the symmetric off-diagonal block with column $x$ to $x$, and the lower block $xx^t$ to $f_x$. The lower blocks span the symmetric matrices on $U$ and the inner products just computed give an isometric linear extension. Thus the 24 diagonal units and 276 off-diagonal units have the claimed table.

**Which 23 directions?** The [quartic calculation](CoordinateQuartic.md) identifies them from the original multiplication. In one exceptional situation it gives three separate choices.

## What to check first

* In §2, test the primary projection for the two descendants against joint highest vectors. The complementary translation in skew symmetry matters.
* In §4, check the compression to $U$ when $\dim P>1$. The single eigenvalue of $Y$ on $U$ alone would not determine the entire projection $m$.
* In §5, the nonnegativity of each cross term needs the representation $c_j=x_j^2-2e$. Orthogonality alone gives no such inequality.

Run the [exact check](one_to_twenty_four.py) along with [the earlier Gram and trace calculation](flat_directions.py). These check arithmetic and finite identities. They do not check the full proof. The open question is how to produce the input from the initial VOA hypotheses.

[Licenses and reuse](../../LICENSING.md)
