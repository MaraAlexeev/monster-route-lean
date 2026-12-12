# A root in 783 dimensions gives an Ising involution

[The cubic and its contractions](PottsCubic.md) · [Triangle criterion](TriangleToMoonshine.md) · [Exact checks](potts_cubic.py)

**Classical research draft for review · 12 December 2026.** Work under the [hypotheses and conventions of the cubic calculation](PottsCubic.md#the-smaller-multiplication), including a local Potts maximum $p$. Let $g$ be its order-three rotation. In the closed real algebra

$$
 \mathcal A=(\mathbb C p+C+S+\bar S)_{\mathbb R}
$$

call an Ising vector **moving** if $g$ moves it. The subscript denotes the compact real form. We prove the equivalence of the following three tests.

1. The cubic on $S$ reaches $|T(x,x,x)|\ge3$ at some unit vector.
2. There is a root $r\in S$, meaning $\|r\|=3$ and $r\ast r=10r$.
3. There is a moving Ising vector in $\mathcal A$.

Thus the last ten percent of the possible range suffices. Once there is a root, the maximum is $10/3$. Roots correspond one-to-one to the moving Ising vectors in this subalgebra. The root formula for a symmetry of the cubic follows from the Ising sign on the whole vertex algebra.

We use the normalization of [Höhn, equations (2.2)–(2.3)](https://arxiv.org/pdf/2609.33331#page=13). The problem of finding even one root here remains open. The resulting triple consists of Ising vectors. The [triangle of charge-four-fifths vectors](TriangleToMoonshine.md#statement) used to recognize Moonshine is a separate target. No identification of the whole symmetry group follows here.

## From a complex vector to a real one

For a unit $x\in S$ put $c=x\bar x-5p/3\in C$ and $\lambda=\|c\|^2$. Choose the phase so that $u=T(x,x,x)\ge0$. The [mixed identity](PottsCubic.md#the-mixed-identity) gives

$$
 \lambda=\tfrac49+\tfrac13\|x\ast x\|^2\ge\tfrac49+\tfrac13u^2.
$$

Write $Q(v)=(v^2,v)$ for real states. Then $Q(c)\ge3\lambda^2/2$. Indeed the proof of the [translation estimate](PottsSquare.md#what-the-remainder-measures) works with the Hermitian norm on $x$. With $T_f=f_{(0)}$ the squared norms of $c_{(0)}x,T_f x$ are $Q(c),8/3$, and their inner product is $2\lambda$. Apply Cauchy–Schwarz.

Take $t=9/32$, $\beta^2=1/4-2a^2/5-2t^2$ with $\beta>0$, and put

$$
 q=ap+\beta c/\sqrt\lambda+t(x+\bar x).
$$

This vector has norm $1/2$. The support rules give

$$
 Q(2q)\ \ge\
 8\left(\tfrac45 a^3+4at^2+
 \left(\tfrac32\beta^2+6t^2\right)\beta\sqrt\lambda+
 \tfrac43 t^3 u\right). \tag{1}
$$

If $r=3x$ is a root, $u=10/3$ and $\lambda=112/27$. Take $a=5/32$. The right side is 4, the [absolute maximum allowed by unitarity](Slope.md#the-sharp-bound). Thus $2q$ maximizes the ambient cubic and $q$ is a moving Ising vector. Explicitly,

$$
 \boxed{\ e=\tfrac5{32}p+\tfrac9{64}c+\tfrac9{32}(x+\bar x)\ }. \tag{2}
$$

## How close is close enough?

Suppose only $u\ge3$. Equation (1) with $a=7/40$ and $\lambda\ge31/9$ gives $Q(2q)>147/40$. We show that an Ising vector found by maximizing in $\mathcal A$ can be required to move.

For any real Ising vector $e$, the operator $M_e v=ev$ has eigenvalue 2 on its line and eigenvalues $0,1/2,1/16$ off it. This follows from the Ising representations and $V_1=0$. For a unit $y\perp e$ put $d=(2e,y^2)\le1$. Test the ambient bound $Q\le4$ on $(2e)/3+(2\sqrt2/3)y$. It gives $Q(y)\le(13-3d)/(2\sqrt2)$. At $s=\sqrt{2/3}$ we therefore have

$$
 Q\big(s(2e)+y/\sqrt3\big)
 \le4s^3+sd+\frac{13-3d}{6\sqrt6}
 \le\frac{3\sqrt6}2<\frac{147}{40}.
$$

Maximize $Q$ on the unit sphere of $\mathcal A$ subject to $(v,2e)\le s$ for every fixed Ising vector $e$ in $\mathcal A$. The test vector $2q$ is feasible because its fixed projection has squared norm $1-8t^2=47/128$. The fixed Ising vectors form a compact set, so the boundary estimate makes the maximum an interior one. Closure under products makes this a critical point on the full sphere as well. Its value is greater than $\sqrt{80/7}$. The unitary list forces it to equal 4. The constraints exclude every fixed Ising direction.

## A moving Ising vector forces the endpoint

The [Miyamoto sign](https://arxiv.org/pdf/1311.2829#page=2) $\tau_e$ of an Ising vector is negative exactly on energy $1/16$ in weight two. We will need only the elementary overlap bound

$$
 0\le(e,k)\le1/12\qquad\text{for distinct real Ising vectors }e,k.
$$

Indeed $b=(e,k)$ satisfies $0\le2b=(k,M_e k)\le6b^2+1/8$ by separating the line of $e$. The other possible interval starts at $1/4$, excluded by distinctness.

Write a moving Ising vector as $e=ap+y+v$ with $y\in C$ and $0\ne v\in S+\bar S$ real. Set $M=M_e$ and $P=(1-\tau_e)/2$. From $Mp=2ap+2v/3$ and $(p,e^2)=2(p,e)$ we get

$$
 \|v\|^2=\tfrac65a(1-a),\qquad
 (e,ge)=\tfrac14-\tfrac95 a(1-a).
$$

Thus $0<a\le1/6$ by nonnegative overlap and $a\le\sqrt{5/8}$ from the norm of $e$. The first two moments of $M$ on $p$ are $4a/5$ and $8a/15+16a^2/15$. The squared projection of $p$ onto $e$ is $16a^2/25$. Removing this line, the polynomial $z/2-z^2$ vanishes except at $1/16$, where it is $7/256$. Hence

$$
 \|Pp\|^2=\tfrac{512}{525}a(32a-5),\qquad 5/32\le a\le1/6.
$$

Now take the sum $w=ge+g^2e=2e-3v$. Projecting $Mp$ gives

$$
 Pw=\tfrac92(2a-1/16)Pp,\qquad
 \|Pw\|^2\le\tfrac{169}{2100}<\tfrac1{12}.
$$

The upper bound is the value at $a=1/6$. Two different unordered pairs of distinct Ising vectors have sums whose squared distance is at least $1/3$. If they share a vector, cancel it and use the overlap bound. If they are disjoint, each sum has squared norm at least $1/2$ and the cross term in the squared distance costs at most $8/12$. Apply this to $w$ and $\tau_e w$. Their squared distance is $4\|Pw\|^2$, too small for different pairs.

It follows that $Pw=Pp=0$, so $a=5/32$. Consequently $M^2p=Mp/2+3e/4$ by the three remaining eigenvalues. Substitute $Mp=2ap+2v/3$ to obtain $Mv=9Mp/32+9e/8$. Its moving part is $21v/16$. As $e-v$ is fixed, the moving part of $v^2=2Mv-e^2+(e-v)^2$ is $5v/8$.

Write $v=(9/32)(x+\bar x)$ with $x$ a unit vector in $S$. The $\bar S$ component now gives $x^2=(20/9)\bar x$. Thus $r=3x$ is a root. Formula (2) recovers $e$ itself. Indeed the two axes have identical $p$ and moving projections. The remaining components each have squared norm $21/256$, so their overlap is at least $1/4-42/256=11/128>1/12$. This proves the bijection.

## Why the extra symmetry acts by the root formula

The sign $\tau_e$ fixes $p$. It therefore preserves the unique extra Potts primary line, acts on that line by a sign and conjugates $g$ to $g$ or $g^{-1}$ by the [Potts module list](https://arxiv.org/pdf/1311.2829#page=5). For clarity, changing the sign of the extra field exchanges the two modules at each of $2/3,1/15$. Each restricts irreducibly to Virasoro. An isomorphism with its sign twist would be scalar there, forcing the extra field to act as zero, which its vacuum product excludes. Thus both pairs exchange together.

The involution fixes $v$, the energy-$2/3$ component of $e$. In fact $i(x-\bar x)$ has Ising energy $1/16$. To see this, $(e-v)v=11v/16$ follows from the moving part of $e^2$. The same scalar applies on $i(x-\bar x)$ since $e-v$ is fixed. Multiplication by $v$ contributes $-5/8$ there by $x^2=(20/9)\bar x$. Thus $\tau_e$ exchanges $x$ and $\bar x$, and inverts $g$.

Identify the real moving part of $\mathcal A$ with $S$ by $z\mapsto z+\bar z$. The induced map of $\tau_e$ is an antiunitary involution. We claim it is precisely

$$
 \rho_r(z)=r\ast z-\langle r,z\rangle r .
$$

To check this on every coordinate, let $A_x z=x\ast z$. At a root the [equality case of the trace bound](PottsCubic.md#two-contractions-and-a-bound) gives $A_x^2=I/9+11xx^\dagger$. The mixed identity gives

$$
 M_c|_S=I/9+xx^\dagger/3+A_x^2/3
       =4I/27+4xx^\dagger .
$$

Indeed pair both sides with $z$ and use $(c,z\bar z)=(b_x,b_z)-10/9$ for unit $z$. Compress $M_e$ to the real moving part using (2). On the complex perpendicular space to $x$ the resulting real operator is $I/8+3A_x/16$. Here $3A_x$ is an antiunitary involution. On the real lines of $x$ and $ix$ the compression has eigenvalues $21/16$ and $1/16$ respectively. Thus its eigenspace at $1/16$ is exactly the negative space of $\rho_r$, of real dimension 783. The negative space of $\tau_e$ on this same real space has dimension 783 by antilinearity and lies in that eigenspace. The two signs coincide.

Since $\tau_e$ preserves the ambient product, this formula preserves the conjugate-linear product on $S$ and conjugates the scalar cubic. It explains how one root supplies a symmetry on all coordinates. **Existence is the unresolved part.** Even obtaining the first Potts maximum is an independent open step in this approach.

Run `python3 -B Classical/AxisMoments/potts_cubic.py` from the repository root. Independent AI checks covered the overlap argument, the endpoint and the action on the moving space. Human review is still needed.

[Licenses and reuse](../../LICENSING.md)
