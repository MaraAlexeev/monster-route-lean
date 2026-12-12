# Two dimension bounds force the third and fourth trace identities

[Overview](README.md) · [Why positivity alone fails](StrictNorton.md) · [Exact coefficient check](rank_identity.py)

**Classical argument for human review · 12 December 2026.** Consider a strongly rational holomorphic vertex operator algebra of CFT type, central charge 24, with no weight-one states and a positive compact real form. We ask how much of its weight-two multiplication can be explained by the number of available states in the next two weights.

Take pairs of weight-two primary states. Alternating pairs give states at weight three. Symmetric pairs whose products sum to zero give states at weight four. We can estimate how many independent outputs the two operations require, without knowing a single symmetry. **The available dimensions are exactly sufficient.** Each operation fills its entire target, with equal nonzero singular values within that operation.

The calculation has a consequence for abstract real algebras. Given the unit, dimension, positive invariant metric and the first two mixed trace identities, **the two rank bounds are equivalent to the third and fourth mixed trace identities**. There are only finitely many such tables up to isometry. The [counterexample without the rank bounds](StrictNorton.md) can have trivial symmetry. The argument below leaves open whether the rank bounds force any nonidentity automorphism.

## The two spaces of pairs

Let $P$ be a Euclidean space of dimension $d=196883$. A real symmetric cubic tensor $f$ gives symmetric matrices $F_x$ by $(F_x y,z)=f(x,y,z)$. Adjoin a unit vector $u$ perpendicular to $P$, and set

$$
 \lambda=1/\sqrt3,\qquad L_u=\lambda I,\qquad
 xy=F_x y+\lambda(x,y)u,\qquad \omega=\sqrt{12}u.
$$

Here $L$ denotes multiplication and $x,y\in P$. In particular $\omega/2$ is the algebra unit. The only trace assumptions are

$$
 \operatorname{tr}F_x=0,\qquad \operatorname{tr} F_x F_y=A(x,y),\qquad A=13858/3.
$$

These are the first two [Norton–Matsuo identities](https://arxiv.org/pdf/math/0007169#page=16) in primary coordinates. In a VOA take $P=\omega^\perp\cap V_2$ on the real form, and $xy=x_1y$ in the full algebra.

Identify $P\otimes P$ with real matrices using the full tensor inner product. The self-adjoint operator

$$
 K(H)=\sum_i F_i H F_i
$$

uses an orthonormal basis and $F_i=F_{e_i}$. It commutes with transpose. Define

$$
 \begin{aligned}
 \mathcal F&=\{F_x:x\in P\},\qquad
 T=(\mathbb R I_P\oplus\mathcal F)^\perp\ \text{inside }\operatorname{Sym}^2P,\\
 R&=K|_{\wedge^2P}+\tfrac13 I,\qquad
 G=\operatorname{pr}_T K|_T+\tfrac73 I.
 \end{aligned}
$$

We use a compression because invariance of $T$ has yet to be proved. The space $T$ is exactly the kernel of the full multiplication map on symmetric pairs. Its two constraints remove the scalar and primary components of the product.

The proposed upper bounds are

$$
 \operatorname{rank} R\le r_3=21296876,\qquad
 \operatorname{rank} G\le r_4=842609326. \tag{1}
$$

### Why a VOA gives these bounds

The [character](../Notes/Orbifold-next.md#classical-inputs) $j-744$ gives dimensions $196884,21493760,864299970$ at weights two through four. Removing descendants gives

$$
 \dim P_3=21493760-1-d=r_3,\qquad
 \dim P_4=864299970-2-2d-r_3=r_4.
$$

Here $P_j$ denotes the weight-$j$ primary space. The vacuum contributes one and two descendants respectively. Each weight-two primary contributes one and two, and each weight-three primary contributes one at weight four. See [the low-weight decomposition](../Notes/Orbifold-next.md#the-span-through-weight-four).

We use only the mode calculations from that argument. In particular we do not use the trace identities there to compute ranks.

* On alternating pairs use $a\wedge b\mapsto a_0b-\partial(ab)/2$, where $\partial$ is translation and $a\wedge b$ has the usual exterior product norm. These states are primary. The [mode commutator](BabySquare.md#the-square-rule) gives the pairing $(ac,bd)-(ad,bc)$ against the state for $c\wedge d$. With $a\wedge b$ represented by $(a\otimes b-b\otimes a)/\sqrt2$, this Gram matrix is $R$. The scalar component of the product gives the shift $1/3$.
* For $\sum a\otimes b\in T$ use $\sum a_{-1}b$. These states are primary by symmetry and $\sum ab=0$. The [weight-four commutator](../Notes/Orbifold-next.md#weight-four) gives

$$
 (a_{-1}b,c_{-1}d)=(ab,cd)-(ad,bc)+2(ac,bd)+(a,c)(b,d)+(a,d)(b,c).
$$

On $T$ the first term vanishes. The next two give the compression of $K+I/3$, and the last two add $2I$. This gives $G$. Both ranks are bounded by the dimensions of the respective target spaces, proving (1) without any spanning assumption.

## A sum of squares

One variable measures how the unknown third trace enters the two counts. Write $B$ for the compression of $K$ to $\mathcal F$, $D=\operatorname{pr}_T K|_{\mathcal F}$, $E=B-899I$ and $\delta=\operatorname{tr}E$. Since $K(I_P)=A I_P$, these are all the unknown blocks outside the two pair spaces, apart from transposes.

For a symmetric operator $H$ write $\Pi_H$ for projection onto its image. The identity is

$$
\begin{aligned}
 &\tfrac{45}{169}\|R-282\Pi_R\|^2+\|G-54\Pi_G\|^2
     +\|E\|^2+2\|D\|^2\\
 &=\tfrac{45}{169}282^2(\operatorname{rank}R-r_3)
     +54^2(\operatorname{rank}G-r_4).
\end{aligned} \tag{2}
$$

All norms are Hilbert–Schmidt. The left side is nonnegative for any real tensor satisfying the two trace assumptions. Under (1) the right side is nonpositive. Thus every square vanishes and both ranks attain their bounds. Even the single inequality
$11045\operatorname{rank}R+1521\operatorname{rank}G\le11045 r_3+1521 r_4$
suffices, since the vanishing squares fix the traces and then the ranks. For example, one can impose only $\operatorname{rank}R\le r_3$ and $\operatorname{rank}R+\operatorname{rank}G\le r_3+r_4$. Weighting these by 9524 and 1521 respectively gives the required inequality.

### Derivation

Write $\tau$ for transpose. Four elementary traces on the entire tensor square give

$$
 \operatorname{tr}K=0,\quad \operatorname{tr}(\tau K)=dA,\quad
 \operatorname{tr}K^2=dA^2,\quad
 \operatorname{tr}(\tau K^2)=A(899d+\delta).
$$

The first three follow from $\operatorname{tr}(S\otimes T)=\operatorname{tr}S\operatorname{tr}T$ and $\operatorname{tr}(\tau(S\otimes T))=\operatorname{tr}(ST)$. For the last, sum $\operatorname{tr} F_i F_j F_i F_j$ over both indices. This is $\sum_j(F_j,K F_j)$, and $F_j/\sqrt A$ form an orthonormal basis of $\mathcal F$.

Taking half the difference of the corresponding traces and shifting by $1/3$ gives

$$
 \operatorname{tr} R=282r_3,\qquad
 \operatorname{tr} R^2=282^2 r_3-\tfrac A2\delta .
$$

On the symmetric side take half the sum. To get the trace of the compression to $T$ subtract $A+899d+\delta$. For its squared norm subtract

$$
 A^2+\|B\|^2+2\|D\|^2
 =A^2+899^2 d+1798\delta+\|E\|^2+2\|D\|^2.
$$

Shifting by $7/3$ on the remaining $d(d+1)/2-d-1$ dimensions gives

$$
 \operatorname{tr}G=54r_4-\delta,\qquad
 \operatorname{tr}G^2=54^2 r_4+507\delta-\|E\|^2-2\|D\|^2.
$$

Now $\|H-c\Pi_H\|^2=\operatorname{tr}H^2-2c\operatorname{tr}H+c^2\operatorname{rank}H$. In the two squares the coefficients of $\delta$ are $-A/2$ and $507+108=615$. Weighting the first by $45/169$ cancels them. This proves (2). The [script](rank_identity.py) checks every scalar coefficient using rational arithmetic.

## Recovering the two traces

First $E=D=0$ gives $K(F_z)=899F_z$. Taking its $(x,y)$ entry gives $\operatorname{tr}(F_x F_y F_z)=899 f(x,y,z)$.

Next put $M(H)=\sum_i F_i\operatorname{tr}(F_i H)$ and $J(H)=\operatorname{tr}(H)I_P$. The remaining squares in (2) give

$$
 K^2=(\tfrac{496}3 I-116\tau)K+\tfrac{965}9 I+\tfrac{40}3\tau
       +\tfrac{496}3 M+\tfrac{965}9 J.
$$

Indeed on alternating tensors the eigenvalues of $K$ are $-1/3,845/3$, and on $T$ they are $-7/3,155/3$. On $\mathcal F$ and $\mathbb R I_P$ the values are $899,A$, respectively. These four blocks verify the formula. Between $x_1\otimes x_4$ and $x_2\otimes x_3$ the left side is $\operatorname{tr}(F_{x_1}F_{x_2}F_{x_3}F_{x_4})$. This is precisely [the fourth identity in primary coordinates](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space).

Conversely those third and fourth identities give the same operators on the four blocks. The first traces of $R,G$ then fix their ranks at $r_3,r_4$. In a VOA their Gram ranks show the pair constructions span both primary spaces.

## Finitely many tables, still no guaranteed symmetry

For completeness, apply the [real infinitesimal rigidity argument](../Notes/Local-algebra-next.md#remove-the-rotations) using these two traces. If $h$ is a variation of the cubic, with slices $H_x$, differentiating the second trace makes $(Dx,y)=\operatorname{tr} H_x F_y$ skew in $x,y$. Here $D$ denotes a new operator on $P$. A rotation with skew generator $L$ contributes $(2K-AI)L$ to $D$. This map is invertible on alternating tensors by the spectrum above, so subtract a rotation and take $D=0$.

The first trace now places each slice of $h$ in $T$. Differentiating the third trace yields

$$
 (K_{12}+K_{13}+K_{23})h=899h,
$$

where each subscript specifies the pair of slots acted on. The largest eigenvalue of $K$ on $T$ is $155/3$. Taking the inner product with $h$ bounds the left side by $155\|h\|^2$, so $h=0$.

On a linear slice perpendicular to the rotation orbit the derivative of the trace equations is therefore injective. The inverse function theorem applied to independent rows isolates the point on that slice. Every nearby orbit meets the slice locally by the same theorem applied to rotations and slice directions. Finally the solution set is closed and bounded since $\|f\|^2=dA$. Compactness leaves only finitely many orbits. The rotation calculation also makes each stabilizer finite.

This explains why dimension matters. The two ranks rule out continuous changes to the multiplication table except for changes of coordinates. A finite stabilizer could still be trivial. The outstanding question is how the equality cases in (2) could force even one genuine symmetry.

[Licenses and reuse](../../LICENSING.md)
