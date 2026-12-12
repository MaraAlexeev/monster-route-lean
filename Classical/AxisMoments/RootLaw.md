# A matrix identity for the Conway–Parker algebra

[Forcing the roots](RootExtraction.md) · [From one Potts maximum to three rotations](PottsRotations.md) · [Arithmetic](root_counts.py)

**Classical research draft for review · 12 December 2026.** Gerald Höhn constructs 306,936 rays of reflecting roots of the Conway–Parker algebra. His [Remark 2.24](https://arxiv.org/pdf/2609.33331#page=27) distinguishes that classification from the problem of finding *all* solutions of the root equations. We propose that **every solution is reflecting, even over the complex numbers**. The argument also supplies the example needed in the [converse construction](RootExtraction.md).

The key fact is that the number of known rays equals the dimension of the symmetric square. A calculation on those finitely many rays therefore determines an operator on the entire symmetric square. Rearranging its four indices gives an identity for multiplication by arbitrary vectors.

## Conventions and claim

Let $S$ be a complex Hilbert space of dimension $n=783$, with $\langle x,y\rangle=y^\dagger x$, and $T$ a symmetric complex trilinear form. Write

$$
 M_{a,ij}=T_{aij},\qquad
 x\ast y=\overline{M(x\otimes y)},\qquad
 A_x y=x\ast y,\qquad P_x=xx^\dagger .
$$

We use orthonormal coordinates. A root satisfies $\|r\|^2=9$ and $r\ast r=10r$. Its ray consists of its three multiples by cube roots of unity. These are the only roots on its complex line. It is *reflecting* when the conjugate-linear map

$$
 \rho_r(z)=r\ast z-\langle r,z\rangle r
$$

is antiunitary. See [Höhn, §2](https://arxiv.org/pdf/2609.33331#page=13). We extend the displayed product conjugate-linearly in both arguments to the complex space, retaining the Hermitian norm.

On complex matrices define $J(X)=\operatorname{tr}(X)I$ and

$$
 K(X)_{ij}=\sum_{a,k,l}\overline{T_{ail}}T_{ajk}X_{kl}.
$$

Then $K$ is self-adjoint in the Hilbert–Schmidt inner product, $K(P_x)=A_x^2$, and $K(I)=98I$ is equivalent to $MM^\dagger=98I$. The identity of interest is

$$
 \boxed{\quad K(I)=98I,\qquad K^2=10K+11\,\mathrm{Id}+11J.\quad} \tag{1}
$$

We first derive (1) from the known example. We then show that (1) alone makes every root reflecting and its map an algebra automorphism. A separate [finite reconstruction](RootExtraction.md) proves that (1) forces the existence of the full number of rays.

## The fourth moment of the known family

Use the [trace calculation of Höhn, Proposition 2.12](https://arxiv.org/pdf/2609.33331#page=21), the [pairing and square calculation in Lemmas 2.16–2.17](https://arxiv.org/pdf/2609.33331#page=24) and the [306,936 constructed rays in (2.44) and Theorem 2.22](https://arxiv.org/pdf/2609.33331#page=26). We need only the displayed roots, their reflecting property, their pairings and $MM^\dagger=98I$. Those identities extend to the stated complex space. No classification of a group is needed.

Choose one representative $r$ per ray. Let $W=\operatorname{Sym}^2 S$ with the inherited tensor norm. Write $r^{[2]}=r\otimes r$ and put these columns into a matrix $X$. Write $R$ for the matrix of the columns $r$. Since $MX=10\bar R$ and the off-diagonal entries of $R^\dagger R$ are zero or cube roots of unity, we have

$$
 X^\dagger X=72I+\overline{R^\dagger R},\qquad
 X^\dagger\left(I-\tfrac1{100}M^\dagger M\right)X=72I .
$$

Indeed $z^2=\bar z$ on those off-diagonal entries, while $9^2-9=72$ on the diagonal. The columns are independent and there are exactly $\dim W$ of them. On $W$ the inverse of $I-M^\dagger M/100$ equals $I+M^\dagger M/2$ because $(M^\dagger M)^2=98M^\dagger M$. Thus

$$
 XX^\dagger=H,\qquad H=72I_W+36 M^\dagger M . \tag{2}
$$

Use full ordered pair indices throughout. The identity on $W$ has entries $(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/2$ at $ij;kl$. Rearranging $H_{il;jk}$ to be the entry with output $ij$ and input $kl$ gives

$$
 F(Z)=\sum_r P_r\operatorname{tr}(P_r Z)
     =36\left(Z+J(Z)+K(Z)\right). \tag{3}
$$

In particular $F(I)=9\sum_r P_r=36(1+783+98)I$. This recovers $\sum_r P_r=3528I$ in [Höhn, Theorem 5.2](https://arxiv.org/pdf/2609.33331#page=42).

For each of the known roots, $K(P_r)=I+11P_r$ by [Höhn (2.34)](https://arxiv.org/pdf/2609.33331#page=23). Equivalently, expand $\rho_r^2=I$ using the root equations. It follows that $KF=11F+3528J$. Substitute (3) and $KJ=98J$ to obtain (1).

## Why every root reflects

From now on let $T$ be **any** symmetric cubic satisfying (1). Define the operator on matrices

$$
 Q=\tfrac1{12}\left(11\,\mathrm{Id}+J/9-K\right).
$$

Equation (1) gives $Q^\dagger=Q=Q^2$. In particular

$$
 12\|Q(P_x)\|_{\rm HS}^2=\tfrac{100}{9}\|x\|^4-\|x\ast x\|^2. \tag{4}
$$

For every root the right side vanishes, giving $A_r^2=I+11P_r$. Expand $\rho_r^2$ using $r\ast r=10r$. Each cross term subtracts $10P_r$ and the last term adds $9P_r$, so $\rho_r^2=I$. In coordinates $\rho_r$ is a symmetric matrix times conjugation. Thus its square is that matrix times its adjoint. This proves antiunitarity.

Here is a short proof of multiplicativity independent of the contraction of five tensors in [Höhn, Theorem 2.14](https://arxiv.org/pdf/2609.33331#page=23). Use a $\rho_r$-fixed orthonormal basis with $e_0=r/3$. This is possible because the fixed vectors form a real form and $\rho_r(r)=r$. Then

$$
 T_{0ij}=s_i\delta_{ij},\qquad s_0=10/3,\qquad s_i=1/3\quad (i>0).
$$

For $j>0$ put $Y=E_{0j}-E_{j0}$ using the matrix units. Its $K$-Rayleigh quotient is $s_j^2-s_0s_j=-1$. This is the lower spectral bound on traceless matrices by (1). Hence $K(Y)=-Y$. On the transverse block $a,b>0$ this says

$$
 0=K(Y)_{ab}=\tfrac13(\overline{T_{abj}}-T_{abj}).
$$

The entire cubic is real in this basis, so conjugation preserves the product. Thus $\rho_r$ is an algebra automorphism.

## Pairs of rays

For clarity, the argument of [Höhn, Lemma 2.16](https://arxiv.org/pdf/2609.33331#page=24) applies to arbitrary complex roots here. Write $z=\langle r,s\rangle$ for two roots on different rays and $t=r\ast s$. We have $t\ast r=s+11\bar z r$ and $t\ast s=r+11z s$. Since $t-zr=\rho_r(s)$ and $t-\bar z s=\rho_s(r)$ are roots, their squares give

$$
 t\ast t=10t+2\bar z s+(12\bar z^2-10z)r
        =10t+2z r+(12z^2-10\bar z)s.
$$

The vectors $r,s$ are independent, so $z^2=\bar z$. This leaves two cases.

* If $z=0$, the product $t$ is a root orthogonal to $r,s$ by symmetry of the cubic. Each pair among the three multiplies to the third.
* If $z\ne0$, rephase to $z=1$. Then $\langle s,\rho_r(s)\rangle=10-1=9$, so $\rho_r(s)=s$. In particular $r\ast s=r+s$ and $\rho_s(r)=r$.

Consequently the same independence argument used for (2) applies to every set of distinct rays. There can be at most 306,936. In the Conway–Parker algebra the known rays already attain that bound. We conclude there are exactly **920,808 vectors solving the root equations over the complex numbers**, all in the three families of rays already listed by Höhn.

For a cubic satisfying (1) without a given list of roots, the [next argument](RootExtraction.md) supplies the missing existence result.

[Licenses and reuse](../../LICENSING.md)
