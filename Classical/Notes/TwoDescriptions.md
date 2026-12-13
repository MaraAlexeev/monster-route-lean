# How a lattice phase becomes an extra symmetry

[Overview](../CircleAndMonster.md) · [Which circles lead to Moonshine?](WindingGap.md) · [The classical triality approach](ThreePieces.md)

**AI-generated classical argument for review · 12 December 2026.** The two constructions and the groups attached to them are known. We combine them to follow one vector and give a short simplicity argument. We give references for the substantial input. We make no claim of priority.

## What has to be explained

In the inversion construction of Moonshine $W$, write $z$ for the symmetry that is positive on the states inherited from the Leech lattice and negative on those added in the twisted sector. At weight two these spaces have dimensions 98,580 and 98,304. See [Paquette, Persson and Volpato, equations (6.10)–(6.11)](https://arxiv.org/pdf/1601.05412#page=44). The symmetries preserving this division form the centralizer $C=C_{\operatorname{Aut}(W)}(z)$.

A single exchange of the two circle charges transports the distinguished symmetry to the one on the other side. A round trip that preserves the marking still preserves $z$. To find a transformation outside $C$, use a second construction of the same theory.

Here is what we will show.

* A lattice phase in the order-three construction produces a rotation by $120^\circ$ between an inherited vector and an added vector in the inversion construction.
* Two such phases have lifts $x,y$ with $[[z,x],[z,y]]$ a nonidentity element of order three in $C$. This relation gives a short proof of finiteness and simplicity given the known structure of $C$.
* Classical recognition identifies the group. With the known local order-three normalizer, any one nontrivial character lift together with $C$ suffices.

## Why the two constructions agree

Choose a fixed-point-free isometry $f$ of order three on the Leech lattice $\Lambda$. Its existence is a fact about the lattice, independent of the Monster. See [Abe, Lam and Yamada, introduction and §4](https://arxiv.org/pdf/1705.09022). Lift $-f$ to $t$ of order six. Then $g=t^4$ lifts $f$ and $\theta=t^3$ lifts inversion. The three twisted ground weights are

$$
h_\theta=\frac32,\qquad h_g=\frac43,\qquad h_t=\frac56.
$$

Indeed all the eigenangles of $t$ are $1/6$ or $5/6$, twelve of each. The [oscillator formula](WindingGap.md#the-short-argument) gives the last number. Every nonidentity power has positive twisted weight and all three twists are type zero. In the shifted circle for $t$, winding one and momentum label $-1$ give a branch with energy $|r-1/(6r)|/\sqrt2$. The gap closes at $r=1/\sqrt6$. This order-six construction has Leech at both ends. The two Moonshine theories are **intermediate extensions**.

For the mechanism, consider the 36 sectors $W_{a,b}$ of $V_\Lambda^t$. In the auxiliary chiral circle of [the reflection proof](../../PaperProof.md#4-the-mirror-interchanges-both-labels), charge two adds weight $1/6$ to a state in $W_{1,-1}$, producing a current. The opposite current and the circle current complete an $\mathfrak{sl}_2$. Its Weyl reflection exchanges the circle charges $1,-1$ on a common module and hence exchanges the labels $(1,0)$ and $(0,1)$. Fusion then exchanges the two indices everywhere. This uses the construction of [Paquette, Persson and Volpato, §7](https://arxiv.org/pdf/1701.05169#page=15). See also [Volpato, Theorem 2](https://arxiv.org/pdf/2609.03043#page=10).

The two relevant sets of labels modulo six are

$$
H_3=\{(3i,2j)\},\qquad H_2=\{(2j,3i)\}.
$$

Here $i$ runs modulo two and $j$ modulo three. Their sums of sectors give the inversion and order-three orbifolds, respectively, by [the intermediate extension argument](../../PaperProof.md#3-subdivide-only-for-the-detour-question). Reflection transports the products as well as the labels by uniqueness of the simple current extension. On $H_3$ the sign is $(-1)^i$. On $H_2$ it therefore acts by $(-1)^b$ on $W_{a,b}$.

This last statement has a direct published check. [Abe, Lam and Yamada, Theorems 4.3–4.4, equations (4.3)–(4.6) and Remark 4.5](https://arxiv.org/pdf/1705.09022#page=9) give precisely this identification of the two summands. The construction below needs only the following consequences.

* On $V_\Lambda^g=W_{0,0}\oplus W_{0,3}$, the transported sign is lattice inversion $\theta$.
* The transported sign commutes with the order-three quantum symmetry $q$, which multiplies the $g^k$ row by $\exp(2\pi i k/3)$.

## A rotation on two explicit states

Let $D=\Lambda/(1-f)\Lambda$. The determinant of $1-f$ is $3^{12}$ and $(1-f)^2=-3f$, so $D$ is a 12-dimensional space over $\mathbb F_3$. Each character $\chi$ of $D$ multiplies a momentum state of charge $\lambda$ by $\chi(\lambda)$ and fixes the oscillators. It commutes with $g$.

These characters lift to automorphisms of the order-three orbifold that preserve each row. The kernel of restriction is $\langle q\rangle$. See [Chen, Lam and Shimakura, Theorem 2.1](https://arxiv.org/pdf/1606.05961#page=9) and [equations (3-2)–(3-3)](https://arxiv.org/pdf/1606.05961#page=14). In particular the action on twisted states is compatible with multiplication. The individual lifts need not commute.

Take any nontrivial character and a lift $x$. There is a vector $\lambda$ of norm squared four with $\chi(\lambda)=\zeta=\exp(2\pi i/3)$. Indeed the [vectors $\sqrt2(e_i\pm e_j)$ in the usual coordinates](https://arxiv.org/pdf/2102.08163#page=2) span $\sqrt2 D_{24}$ of index $2^{13}$ in $\Lambda$. The index is prime to three, so this set detects every nontrivial character. Negate the vector if necessary.

Form $u=e^\lambda+g e^\lambda+g^2 e^\lambda$ in $V_\Lambda^g$. The three charges are distinct. The charges of $zu$ are their negatives and are disjoint from them. Thus $u,zu$ are independent. The two eigenvalues of $x$ on this pair are $\zeta,\zeta^{-1}$. Write $s=u+zu$ and $t'=i(u-zu)$. Then

$$
zs=s,\qquad zt'=-t',\qquad
xs=-\tfrac12s+\tfrac{\sqrt3}{2}t',\qquad
xt'=-\tfrac{\sqrt3}{2}s-\tfrac12 t'.
$$

So the image of a state inherited from the lattice has a nonzero component in the added sector. The numerical coefficients follow from the two cube roots of unity. The reason they are allowed is that this rotation is the restriction of an automorphism of the **whole** second construction.

## Why commuting characters have noncommuting lifts

Here is a check of the relevant part of the extraspecial group calculation in [Chen, Lam and Shimakura, Proposition 3.3](https://arxiv.org/pdf/1606.05961#page=14). For $a,b\in\Lambda$ set

$$
\beta(a,b)=\exp\!\left(2\pi i\,\langle(1-f)^{-1}a,b\rangle\right).
$$

This descends in both variables to $D$. If $L=(1-f)^{-1}$ then $L+L^\ast=1$, so $\langle La,a\rangle=\|a\|^2/2$ is integral. Hence the pairing is alternating. Unimodularity says its radical consists of the zero class. In particular all characters occur as $\beta(a,-)$.

In the twisted lattice module the operators $U_a$ implement these characters. Their commutator is $\beta(a,b)$, up to inverting the convention for the twist. Indeed [Bakalov and Kac, equations (4.26)–(4.29)](https://arxiv.org/pdf/math/0402315#page=10) factor a lattice field into its oscillator part and $U_b$ with scalar powers. The fixed subspace is zero, so $U_a$ commutes with the oscillators, and [equation (4.44)](https://arxiv.org/pdf/math/0402315#page=13) gives the stated commutator. These operators preserve weight, hence preserve the integral part of the first twisted row. This part is a simple $V_\Lambda^g$-module. A lift of the same character acts there by a scalar times $U_a$ by Schur's lemma. Scalars have no effect on commutators.

Let $E$ denote the inverse image of the characters in the row-preserving lifts. The subgroup $\langle q\rangle$ is central in $E$ and $E/\langle q\rangle$ identifies with $D$ using the pairing. Nonorthogonal classes $a,b$ therefore give lifts $x,y$ with $[x,y]$ a nonidentity power of $q$. Here $[v,w]=vwv^{-1}w^{-1}$.

On the character quotient, conjugation by $z$ acts by negation. Consequently $[z,x]$ has class $-2a=a$ in characteristic three. The same holds for $y$. It follows that

$$
\boxed{1\ne [[z,x],[z,y]]\in\langle q\rangle\subset C.}
$$

No simultaneous choice of phases for the lifts is needed.

## A short simplicity argument

Write $G=\operatorname{Aut}(W)$ and $H=\langle C,x,y\rangle$. We use the established local calculation for the **actual inversion centralizer**. It has an extraspecial normal 2-group $Q$ of order $2^{25}$, with $C_C(Q)=Z(Q)=\langle z\rangle$, quotient $\mathrm{Co}_1$ and normal subgroups precisely

$$
1,\quad \langle z\rangle,\quad Q,\quad C .
$$

See [Griess and Lam, §3, especially (3.8)–(3.10)](https://arxiv.org/pdf/1103.1414#page=16) and [Höhn and Seysen, Lemma 5.5](https://arxiv.org/pdf/2508.01037#page=25). The argument for the list uses the extraspecial group, simplicity of the quotient and its faithful irreducible action on $Q/Z(Q)$. In particular any nontrivial normal subgroup of $C$ contains $z$, and one containing an element of order three is all of $C$.

**Observation.** In any action of $H$ in which the image of $z$ is central, $C$ acts trivially. Indeed the boxed commutator is then trivial in the action. The kernel meets $C$ in a normal subgroup containing that element of order three.

**Finiteness.** One may use the known finiteness theorem or argue as follows. As $W$ is strongly rational it is finitely generated. Its automorphism group is a complex linear algebraic group by [Dong and Griess](https://arxiv.org/pdf/math/0106051#page=3). In its Lie algebra, the fixed subspace of $z$ is the Lie algebra of the finite centralizer and hence zero. The adjoint action of $z$ is therefore $-I$. This is central, so the observation makes it $I$ as well. The Lie algebra vanishes. An algebraic group of finite type of dimension zero is finite.

**Simplicity.** Take $J=H$ or $J=G$. For any normal subgroup $N$ of $J$ there are just two cases.

* If $N\cap C=1$, conjugation by $z$ has no nonidentity fixed point on $N$. The map $v\mapsto v^{-1}zvz^{-1}$ on $N$ is then injective, hence surjective by finiteness. Conjugation by $z$ inverts every element in its image. Inversion commutes with every automorphism of $N$. Apply the observation to the action on $N$ by conjugation. Now $z$ centralizes $N$, forcing $N=1$.
* Otherwise $N\cap C$ contains $z$. Apply the observation to the quotient $J/N$ to obtain $C\subseteq N$. Take a Sylow 2-subgroup $S$ of $C$. It contains $Q$ so $Z(S)=\langle z\rangle$. Therefore $N_J(S)\subseteq C$. If $S$ lay properly in a larger 2-subgroup it would have a larger 2-normalizer there, impossible. Thus $S$ is Sylow in $J$ and in $N$. The Frattini argument gives $J=N N_J(S)=N$.

This proves that both groups are finite nonabelian simple. A related Sylow argument occurs in [Tits, §5](https://www.numdam.org/article/SB_1983-1984__26__105_0.pdf#page=9).

**Recognition is separate.** In either group $z$ must have a distinct conjugate in $S$ by [Glauberman's $Z^\ast$ theorem](https://web.mat.bham.ac.uk/D.A.Craven/docs/theses/2004diss.pdf#page=67). Otherwise $z$ would be central modulo the largest normal odd-order subgroup, impossible by simplicity. Thus each group meets the Monster-type hypotheses stated by [Griess and Lam, introduction](https://arxiv.org/pdf/1103.1414#page=2), including fusion and the centralizer condition. The uniqueness theorem of Griess, Meierfrankenfeld and Segev identifies them with the Monster. Their equal finite orders give $H=G$. These group theorems are substantial external inputs.

## Why a single lift suffices

One further local calculation recovers $y$ from $C$ and $x$. Put $K=N_G(\langle q\rangle)$. By [Chen, Lam and Shimakura, (2-5), (3-2) and (3-3)](https://arxiv.org/pdf/1606.05961#page=14), the quotient $K/E$ is the lattice normalizer modulo $\langle f\rangle$, of shape $2.\mathrm{Suz}:2$. The image of $z$ is the central inversion. Conjugation by $z$ preserves each coset of $E$, which has odd size $3^{13}$. It fixes at least one representative in each coset. Hence $K\cap C$ induces the full quotient action on $E/\langle q\rangle$.

This 12-dimensional action over $\mathbb F_3$ is irreducible already on the quasisimple $2.\mathrm{Suz}$. A proper nonzero invariant subspace would yield a submodule or quotient of dimension at most six. The center acts by $-1$ there, so that representation would be faithful. But [the order of the Suzuki sporadic group](https://brauer.maths.qmul.ac.uk/Atlas/spor/Suz/) is divisible by 25, whereas the order of $\mathrm{GL}_6(3)$ contains only one factor of 5.

Thus the orbit of any nonzero character spans the quotient. By nondegeneracy some conjugate pairs nontrivially with it. We may take $y$ to be that conjugate of $x$ under $C$. This proves $\langle C,x\rangle=G$.

The circle reflection supplies the change of description. The additional generator is a lattice character transported through that change. The claim concerns automorphisms of the internal theory at the endpoint. It does not assert that the full Monster acts on every shifted circle at finite radius.
