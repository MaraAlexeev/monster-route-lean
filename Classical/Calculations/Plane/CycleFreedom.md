# One common basis for all 49,152 singleton triples

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

[Construction](FromFlag.md) · [Star conventions](Signs.md) · [Earlier line argument](LineRigidity.md) · [Finite check](cycle_freedom.py)

There are 49,152 short symbols $W_{d,i}$ indexed by a binary codeword $d$ modulo the all-ones word and a coordinate $i$ among 24. In the original construction the second move cycles each symbol with two tensor coordinates. How many such cycles do we need to specify?

**Proposed result under exact star identities.** No singleton image needs to be specified to determine the shape of the cycles. There is one orthogonal matrix $B$ of size 24 such that each $W_{d,i}$ maps to the $i$th row of $B$ in $M_d$, up to sign. The second and third maps follow from these same data. The [rotation argument](Gauge.md) proves that this common basis can be chosen compatibly with the given rotation. Thus we recover the cycles up to a simultaneous change of coordinates.

The key observation is that the two rotated tensor bases have large overlaps. Comparing two kinds of overlap cancels the rotation on 24 coordinates. One equality on a single 24-dimensional space can then imply equalities on 32 spaces in the same basis.

## What is assumed

Use the right actions, ternary orthogonal space, fixed rotation $U$, point operators $p_i$ and star operators $s_i$ of [FromFlag.md](FromFlag.md). Write $g^h=h^{-1}gh$, $D=\{0,1,3,9\}$ and $z$ for the sign negating the tensor space. The $M,N$ coordinates are orthonormal in the form of [LineRigidity.md](LineRigidity.md). Let $x$ be an isometry subject to the following conditions.

* $x^3=1$. The product $p_i x$ has cube one on the marked line and square one off the line.
* **Exact stars.** For $i\in D$, let $a<b<c$ be the other three points of $D$. Require $(p_a x p_b p_c)^3=s_i$. These are the given signed matrices. In particular their transports give the thirteen stars with product one. This is stronger than imposing the product condition by itself.
* For $1\le j\le12$ put $y=x^{U^j}$ and $p=p_{-j}$. Require $x^{-1}p y=y^{-1}p x$.

**Shorter alternative.** Instead of the four exact stars, one can assume $x$ commutes with $s_1,s_3,s_9$ and $z^x\in\widehat Q$. The [one-sign test](FrameTest.md) proves both conjugation identities below from these assumptions. Skip to the last paragraph of §1 and use the given commutations there. No later step uses the star words.

For the conclusion on the **entire** action, also keep the 24 fixed diagonal units from the earlier line argument. That assumption is unused in the singleton calculation. We use the explicit reference matrix $X$ satisfying these equations, as checked in [Signs.md](Signs.md) and [LineRigidity.md, §2](LineRigidity.md).

## 1. The star identities determine the three spaces

Put $w=\widehat T_\Omega$. From the signed bit table we have

$$
 [s_0,p_1]=z,\qquad s_0s_1s_3s_9=zw.
$$

We first show $z^x=w$ and $z^{x^{-1}}=zw$. This step requires no prescribed image of any vector.

Here is why we can use the affine $D_4$ diagram without assuming a matrix for a single point. Start with the abstract group on $x$ and the three commuting involutions $p_i$, $i=1,3,9$, imposing only $x^3=(p_i x)^3=1$. There is an automorphism fixing the $p_i$ and inverting $x$, since $p_i x^{-1}$ is conjugate to $(p_i x)^{-1}$. Adjoin an involution $P_0$ inducing this automorphism. Put $P_i=P_0p_i$ and $L=P_0x$. These five involutions satisfy the affine diagram, with four mutually commuting leaves $P_i$ and center $L$. Every even word belongs to the original abstract group and can be evaluated on the given matrices. We will use only equalities between even words.

Use the [affine Weyl group presentation](https://gauss.math.yale.edu/~il282/AffiWey.pdf#page=2) in Euclidean four-space. The three finite leaves have normals $e_1-e_2,e_3-e_4,e_3+e_4$, in order $1,3,9$. The center has normal $e_2-e_3$. These four mirrors pass through the origin. The affine leaf $P_0$ reflects in $\theta\cdot u=1$ for $\theta=e_1+e_2$. These are the walls of the fundamental alcove. The presentation ensures that an identity in this realization holds in every group satisfying the diagram.

The word $(P_a L P_b P_c)^3$ inverts about the intersection of those four mirrors. This follows by multiplying the four reflections and cubing. Its formula is $u\mapsto 2\omega_i-u$, where

$$
 \omega_0=0,\quad\omega_1=e_1,\quad
 \omega_3=(e_1+e_2+e_3-e_4)/2,\quad
 \omega_9=(e_1+e_2+e_3+e_4)/2.
$$

The commutators with the inversion at zero give translations by $\pm4\omega_i$. They vanish in our matrices because the prescribed stars commute. The commutator $[s_0,p_1]$ comes from translation by $\pm2\theta$, so translation by $4\theta$ vanishes too. We may therefore calculate translation vectors modulo $4P$, where $P$ is the weight lattice spanned by $\omega_1,\theta,\omega_3,\omega_9$. This lattice consists of the integer vectors and the vectors with four half-integer entries.

Conjugating a translation by $x=P_0L$ sends its vector through the linear parts of the two reflections in that order. The three images of $\theta$ are

$$
 \theta,\quad -e_1-e_3,\quad -e_2+e_3.
$$

Their sum vanishes, so $z z^x z^{x^{-1}}=1$. The first two doubled vectors add to $2(e_2-e_3)$, congruent modulo $4P$ to $2(e_1+e_4)$, the translation for $s_0s_1s_3s_9$. Hence $z z^x=zw$, as required.

The signs of $(z,w)$ on $W,M,N$ are $(+,-),(-,+),(-,-)$ respectively. On the remaining coordinates they are $(+,+)$. The two conjugation identities therefore force the cyclic order $W\to M\to N\to W$. For any two affine points their product $p_i p_k$ commutes with $x$ because each inverts $x$. The three infinity stars commute with $x$ by their four-mirror description. These eleven independent signs read the affine coefficients of $d$ up to simultaneous complementation and its three infinity coefficients exactly, on each of $W,M,N$. Thus each individual triple of **24-dimensional spaces** indexed by $d$ is preserved.

## 2. Just one orthogonal matrix per codeword

Let $E_t$ be the 24 by 24 diagonal matrix with entries $(-1)^{t_i}$ on the positions of a codeword $t$. Its overall sign depends on the choice of representative modulo $\Omega$, but commutation with it is unambiguous. Choose the smaller binary index as in the construction. Put $D_d=(-1)^{P(d)}E_d$ where $P(d)=|d|/4\bmod2$.

Write $F_d$ for the matrix from the row space $W_d$ to $M_d$ under $x$. It is orthogonal. An affine point acts on $W_d$ by $D_d$ up to an overall sign and interchanges $M_d,N_d$ with that same overall sign. It inverts $x$. Hence $x^{-1}$ sends $W_d$ to $N_d$ by $D_d F_d$. Taking the transpose and using $x^3=1$ gives all three maps,

$$
 W_d\xrightarrow{F_d} M_d
 \xrightarrow{K_d} N_d
 \xrightarrow{F_d^{\mathsf T}D_d} W_d,\qquad
 K_d=F_d^{\mathsf T}D_d F_d.
$$

For $X$, the corresponding matrices are $F_d^0=(-1)^{P(d)}I$ and $K_d^0=D_d$.

An infinity point $i$ translates both tensor indices by the coefficient bit $h=B_i$ and acts on $W_d$ by a diagonal sign $Q$. The bits at 1, 3 and 9 preserve the representatives below 2,048, so the translation on $N$ needs no change of sign. Applying $(p_i x)^3$ on $W_d$ gives $QF_d K_{d+h} F_d^{\mathsf T}D_d=I$. For $X$ this gives $QD_d=D_{d+h}$. Consequently

$$
 K_{d+h}=F_d^{\mathsf T}D_{d+h} F_d \qquad(h=0,B_1,B_3,B_9).
 \tag{1}
$$

All additions of indices hereafter are modulo $\Omega$.

## 3. One overlap transmits a sign constraint

Fix $j$ as in the line relation. Use primes for the rotated basis, so $N'_e=N_e U^j$. Write $r=w^{U^j}$ and $q=w^{U^{-j}}$. All three frame operators $w,r,q$ commute because each is $z$ times a product of stars. Let $a,b$ be the translation indices of $r,q$ respectively. Thus $q$ sends both $M_e$ and $N_e$ to their copies at $e+b$, with signs constant across the 24 positions of each copy. On $W_d$ the diagonal sign of $r$ is $E_a$ up to an overall sign by the Pauli formula in [FromFlag.md, §3](FromFlag.md). Indeed its phase pairs with $d$ independently of the position because it annihilates $\Omega$.

Let $w^p=z^c w$ and $r^p=z^k r$ with $c,k\in\{0,1\}$. Conjugating $z$ by both sides of the line relation and using §1 gives

$$
 r^{1+c}w^y=w^{1+k}r^x.
$$

Let $u\in M_d$ and take $v$ successively in $M'_e$ and $N'_f$. Since $w$ fixes $u$, the operator $r$ has sign $+1$ on $M'_e$ and $-1$ on $N'_f$, and $r$ commutes with $w^y$, we have

$$
 (u r^x,v)=\epsilon(v)(u,v w^y),
 \quad
 \epsilon(v)=\begin{cases}1 & v\in M'_e,\\
 (-1)^{1+c} & v\in N'_f .
 \end{cases}
$$

Here we used self-adjointness of orthogonal involutions. Put $A_{d,t}=F_d^{\mathsf T}E_t F_d$. The three relevant maps are simple.

* On $M_d$, $r^x$ acts by $A_{d,a}$ up to a fixed sign. Pass to $W_d$ by $x^{-1}$, apply $r$, and return.
* On $M'_e$, $w^y$ acts by $A_{e,b}$ up to a fixed sign, by the same calculation in the primed basis.
* On $N'_f$, $w^y$ maps to $N'_{f+b}$ by $K_f K_{f+b}$ up to a fixed sign. In the primed basis the steps are $N_f\to M_f$ by $x^{-1}$, then $q$ to $M_{f+b}$, then $x$. Each $K_f$ is symmetric.

Call two spaces overlapping when their spin vectors have nonzero inner product. Suppose $M_d$ overlaps both $M'_e$ and $N'_f$. It then also overlaps $N'_{f+b}$ since $w$ fixes $M_d$ and takes $N'_f$ to $N'_{f+b}$ up to sign. Each matrix of inner products between these unprimed and primed spaces is a nonzero scalar times the same invertible matrix $C=(R^j)^{\mathsf T}$. The two coefficient comparisons above therefore give

$$
 A_{d,a} C=\alpha C A_{e,b}^{\mathsf T}
          =\beta C (K_f K_{f+b})^{\mathsf T}
$$

for some nonzero scalars independent of $x$. Cancel $C$ and compare with the reference $X$. The result is

$$
 A_{e,b}=\chi K_f K_{f+b},
 \qquad E_b=\chi D_f D_{f+b}.
 \tag{2}
$$

The second equality specifies the sign $\chi$. **Equation (2) compares two matrices in one and the same coordinate basis.** The rotation on 24 coordinates has disappeared.

## 4. From one choice of basis to all codewords

Choose $B=F_0$. This is a definition, with no assumption on $F_0$. For a matrix $T$ put $[T]_B=B^{\mathsf T}TB$. Our target is $A_{e,t}=[E_t]_B$ for every $e,t$. It says $F_e B^{\mathsf T}$ commutes with every coordinate sign. Such a matrix must be diagonal since the code separates all positions.

For each $j$, group the indices $d$ with identical sets of overlaps. There are 64 groups of 32 elements each. Each group has a set $E$ of 32 neighbors in the $M'$ basis and a set $F$ of 32 neighbors in the $N'$ basis. The two partitions of the $d$ indices agree. Thus (2) holds for every $e\in E$, $f\in F$. For nine of the twelve rotations $E=F$ in every group. Choosing $e=f$ in (2) and substituting $K_e=F_e^{\mathsf T}D_e F_e$ gives

$$
 K_{e+b}=F_e^{\mathsf T}D_{e+b}F_e.
$$

Thus we obtain nine more allowed offsets $h=b$ in (1). The check uses all twelve rotations in (2).

For each $d$ record the unordered pairs of positions where we have yet to prove that both off-diagonal entries of $F_d B^{\mathsf T}$ vanish. Initially all 276 pairs are undetermined at every $d$ except zero. At zero the matrix is the identity. Call $t$ **known at $d$** if $A_{d,t}=[E_t]_B$, and call $K_e$ known if $K_e=[D_e]_B$.

* A mask $t$ is known at $d$ whenever it distinguishes none of the remaining pairs there. Conversely, once $t$ is known at $d$, cross off every pair it distinguishes there. This is entrywise commutation of $F_d B^{\mathsf T}$ with $E_t$.
* By (1), for each of the thirteen allowed offsets $h$, $K_e$ is known exactly when $e$ is known at $e+h$.
* In a pair of neighbor sets $E,F$, use (2) if $b$ is known at any $e\in E$, or both $K_f,K_{f+b}$ are known for some $f\in F$. Either condition proves $b$ known at every $e\in E$ and determines every product $K_f K_{f+b}=[D_f D_{f+b}]_B$ with $f\in F$. A known endpoint then determines its partner.

The [finite check](cycle_freedom.py) obtains the 768 pairs of neighbor sets directly from the spin matrix. It uses neither a supplied cycle nor the entries of the triality matrix. With Python 3.10 or later and NumPy run

~~~sh
python3 -B cycle_freedom.py
~~~

After the first pass 227,627 pairs remain undetermined and 158 of the $K$ matrices are known. After the second 5,912 pairs remain and all 2,048 of the $K$ matrices are known. After the third no pair remains. Consequently

$$
 F_d=\Delta_d B,\qquad K_d=B^{\mathsf T}D_d B
$$

for diagonal signs $\Delta_d$. This proves the common basis assertion. A [second implementation](cycle_independent.py) computes overlaps by matching characters of the binary group. It reproduces all 768 pairs of sets and the three counts without forming the spin matrix. Both checks use the same binary action from `fromflag.py`.

## 5. Aligning the remaining signs

By the [rotation argument](Gauge.md) a common basis $B$ can be taken to commute with $R$, the 24-dimensional rotation. Multiplying $B$ on the left by a diagonal sign changes only the factors $\Delta_d$. As a simpler special case, prescribing just the lines $W_{d,i}x\in\langle M_{d,i}\rangle$ at **one** $d$ makes $F_d$ diagonal, so $B$ can then be taken to be the identity.

Conjugate by $I\otimes B^{\mathsf T}$ on the tensor and the identity elsewhere. This commutes with the given Pauli operators and rotation. Now all $F_d$ are diagonal and $K_d=D_d$.

Write $F_d=(-1)^{P(d)}\operatorname{diag}(\lambda_{d,i})$. Take the tensor-to-tensor block of $x^{-1}p y$ and subtract its counterpart for $X$. Denote the difference by $J$. The line equation makes $x^{-1}p y$ equal to its inverse. Hence $J$ is self-adjoint.

On $N$, the two computations agree in the tensor projection. Indeed $x^{-1}$ takes $N$ to $M$ by the known $K$ matrices. After $p$, only the $M'$ component can reach the tensor through $y$, again by the known $K$ matrices. Thus $J$ annihilates $N$, and self-adjointness puts its image in $M$.

Start instead with a basis vector of $M$. It goes to a signed $W$ symbol under $x^{-1}$. The intermediate $p$ is a diagonal sign on that symbol. There is a tensor output under $y$ precisely when that short symbol is also a singleton in the primed frame. In that case the difference is a multiple of one $M'_{e,i}$ basis vector. But no such vector lies in $M$. The operator $w$ fixes $M$ and takes this vector to a different one up to sign, since the shift $b$ is nonzero for every $j$ by the frame check.

Thus $J=0$. For each common singleton the two factors $\lambda$ multiply to one. As $j$ varies, this says exactly that the signs agree for all singletons on each rotation orbit of short symbols. Assign this sign to every short symbol on that orbit. Use $+1$ on the remaining orbits, the tensor and the symmetric space. This isometry commutes with $U$ and all Pauli operations. Conjugation by it makes all singleton cycles equal to those of $X$.

If the diagonal units are fixed, we now have all the hypotheses of the [earlier line argument](LineRigidity.md), which treats the remaining blocks up to simultaneous conjugacy.

## Scope

The argument uses the full bit action, the chosen short symbols, the spin lift and either the four exact star identities or the [one-sign hypothesis](FrameTest.md) with three commutations. The [later argument](EvenStars.md) replaces the four exact stars by the ordered product of thirteen transported stars together with the three given infinity commutations. [Star recovery](StarRecovery.md) gives an alternative sufficient condition using membership in the bit group and three commutations. The finite propagation check addresses §4. The [rotation proof](Gauge.md) and §5 complete the change of basis.
