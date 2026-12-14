# Independent check of the transposition argument

**Verdict.** The all-weight isomorphism holds under the standard strong rationality and holomorphicity assumptions, with $c(V)=24$ and $V_1=0$. The abelian intertwining algebra suffices, so there is no need to assume a separate theorem on self-dual superalgebras. In VOA indices the Ramond zero mode is $G_{(1/2)}$. It gives an $\operatorname{Aut}(V)$-equivariant isomorphism
$$
(\bigwedge\nolimits^2 V)_n \longrightarrow V_{2n-3},\qquad n>2,
$$
where the wedge on the left has total weight $n$.

## The four components and the sign

Let $\sigma$ interchange the tensor factors. In the [Barron–Dong–Mason construction, §3 and Theorem 3.9](https://arxiv.org/pdf/math/9803118#page=13) the irreducible twisted module $M$ has underlying space $V$ and
$$
L_m^M=\tfrac12 L_{2m}+\tfrac32\delta_{m,0}I.
$$
The twist has type zero since $2^2(3/2)\equiv0\bmod 2$. Write
$$
U=W^{00}=(V\otimes V)^\sigma,\quad A=W^{01}=\bigwedge^2V,
\quad T=W^{10}=M_{\rm int},\quad S=W^{11}=M_{\rm half}.
$$
Here half excludes integral weights. The nontrivial components have positive bottom weights $2,3,3/2$ respectively. By [van Ekeren, Möller and Scheithauer, Theorem 5.16 and the type-zero remarks](https://arxiv.org/pdf/1507.08142#page=20), the fusion group is $\mathbb F_2^2$ and the quadratic form is $ij/2$ modulo one. Each component is self-contragredient. The four components together form an abelian intertwining algebra.

[Section 4 of the same paper](https://arxiv.org/pdf/1507.08142#page=9) gives the Jacobi identity and explains rescaling by a two-cochain. Choose
$$
F=1,\qquad \Omega((i,j),(k,l))=(-1)^{i l}.
$$
This is a normalized bicharacter with diagonal $(-1)^{ij}=\exp(-2\pi i\,ij/2)$, exactly the required abelian cohomology class. Take the rescaling normalized, preserving the $U$ actions. On $\{00,11\}$ the Jacobi identity specializes to the super Jacobi identity. In particular $\Omega(11,11)=-1$ although $b_\Omega(11,11)=0$. On both $A,T$ the shift $b_\Omega(11,\cdot)$ is $1/2$. This handles the two Ramond components in one gauge. The isotropic extension clause of Theorem 5.16 would not apply to $\{00,11\}$.

## The supercurrent

Take $G\ne0$ in the unique bottom line of $S$, represented by the vacuum of $V$. It is primary of weight $3/2$. Write $G_j=G_{(j)}$. The vacuum coefficient $G_2G$ is nonzero. Apply first skew symmetry, then contragredience, to the $U$-action on $S$, as in [Huang and Lepowsky II, Propositions 7.1 and 7.3, formula (7.13)](https://arxiv.org/pdf/hep-th/9309159#page=3). This gives an intertwiner of type $\binom{U'}{S\;S'}$. Pair the output with the vacuum and use the $r=0$ contragredient. The result on bottom states is $e^{3\pi i/2}z^{-3}\langle G',G\rangle$, since $L_1G=0$ and only the constant term of the translated $G$ pairs with $G'$. The bottom pairing is perfect and one-dimensional. Identify $S'\cong S$ and $U'\cong U$. Multiplicity one forces the abelian intertwining product to have nonzero vacuum coefficient as well.

Scale $G$ over $\mathbb C$ to give $G_2G=32\mathbf1$. Then $G_1G=0$ since $U_1=0$. For $x\in U_2$ write $x_1G=\lambda_x G$ and note $x_iG=0$ for $i\ge2$. In ordinary $U$ commutators subtract $[x_2,G_1]G=0$ from $[x_3,G_0]G$. The terms $(x_0G)_3G$ cancel, leaving
$$
x_3(G_0G)=\lambda_xG_2G.
$$
The space $U_2$ is the diagonal copy of $V_2$. For a diagonal weight-two primary, the first sheet in [Barron–Dong–Mason, just before (3.6)](https://arxiv.org/pdf/math/9803118#page=13) acts on the bottom as $\tfrac14 z^{-1}e^{\sqrt z L_{-1}}x_{\rm single}$, and the second sheet reverses the square root. Neither has a $z^{-2}$ term. Thus $\lambda_x=0$ for these primaries. For the total conformal vector $\omega$ one has $\lambda_\omega=3/2$ and $\omega_3\omega=24\mathbf1$. Nondegeneracy on $U_2$ forces $G_0G=2\omega$. Together these singular terms give the $N=1$ relations at central charge 48.

## The square and equivariance

Take the shifted commutator of the two $G_{1/2}$ modes on $A\oplus T$ from the abelian Jacobi identity. Since $F=1$ and the exchange factor is $-1$,
$$
2G_{1/2}^2=(G_0G)_1+\tfrac12(G_1G)_0-\tfrac18(G_2G)_{-1}=2L_0-4I.
$$
Consequently $G_{1/2}$ switches $A_n$ and $T_n$ with inverse $(n-2)^{-1}G_{1/2}$ for $n>2$. On $A_2$ it vanishes, since $T_2=V_1=0$. The square alone would only imply nilpotence at threshold.

The restriction of the actual twisted action $Y_M$ to $A\times S\to T$ is a nonzero ordinary $U$-intertwiner. Jacobi with a $U$ insertion follows from the twisted identity because that insertion is fixed. Nonvanishing follows by applying the difference of the two sheets of a nonzero primary of weight two to the bottom. Its $z^{-1/2}$ coefficient is proportional to the derivative of the primary. This channel therefore spans the one-dimensional fusion space. By abelian skew symmetry there is a **single** nonzero scalar $c_0$ such that, with the bottom identified with $\mathbf1$,
$$
G_{1/2}a=c_0[z^{-3/2}]\,e^{z L_{-2}/2}Y_M(a,e^{-\pi i}z)\mathbf1,\qquad a\in A.
$$
All normalizations, including the choice of bottom vector, are absorbed in $c_0$. The single-sheet fields commute with simultaneous transport by $g\otimes g$ and $g$ for $g\in\operatorname{Aut}(V)$ because the coordinate operator uses only Virasoro modes. This extends to all tensor states by generation from the two sheets. Thus the map intertwines the actual diagonal action. One-dimensionality alone would leave room for a character on the channel. The explicit twisted action removes it.

## A caution on descendants

For a primary $x$ of weight $h$, with $D=L_{-1}$, the formula becomes
$$
G_{1/2}(x\otimes\mathbf1-\mathbf1\otimes x)
= -i c_0\,2^{1-h}\sum_{0\le j\le (h-3)/2}
\frac{(-1)^j L_{-2}^j D^{h-3-2j}x}{2^j j!(h-3-2j)!}.
$$
The two sheets select powers $k$ with $k-h$ odd, and the required exponent demands $k=h-3-2j$. The skew continuation contributes $-i(-1)^j$. At weights $3,4,5$ the descendants after removing the prefactor are $x$, $Dx$ and $(D^2-L_{-2})x/2$.

For $v$ primary of weight three, differentiating the two-sheet difference $\frac14(z^{-3/2}v+\frac12 z^{-1/2}D^2 v+\cdots)$ before applying skew gives
$$
G_{1/2}(Dv\otimes\mathbf1-\mathbf1\otimes Dv)
=\frac{-ic_0}{16}(3L_{-2}-D^2)v.
$$
The projection to quasiprimary weight five is $-3ic_0 Rv/16$ with $R$ as in [the weight-five check](WeightFiveReferee.md). It is nonzero whenever $v\ne0$. Thus one cannot identify the whole vacuum wedge at total weight four with $DV_4$. The elementary Gram calculation stands independently.

## Consequences

For $T_g(\tau)=\operatorname{Tr}_V gq^{L_0-1}$ the equivariance gives
$$
T_g(\tau)^2-T_{g^2}(2\tau)=2\operatorname{Tr}_{V_2}g
+T_g(\tau/2)+T_g((\tau+1)/2).
$$
The constant is the exceptional weight-two contribution.

If a conformal subVOA $E\subset V$ sharing the stress tensor contains $V$ through weight four, the skew formula proves $E=V$. Both twisted sheets for inputs in $E$ preserve $E$, as does $L_{-2}$. Therefore the isomorphism sends $(\bigwedge^2 E)_n$ into $E_{2n-3}$. Induct on $h\ge5$, taking $n=(h+3)/2$ for odd $h$ and $n=(h+4)/2$ for even $h$. In both cases $n<h$. This gives $V_h\subset E$ for odd $h$ and $V_{h+1}\subset E$ for even $h$. In the latter case $L_1 V_{h+1}=V_h$ by injective translation and nondegenerate invariant pairing. The argument does not construct a nonidentity automorphism or supply an Ising vector.
