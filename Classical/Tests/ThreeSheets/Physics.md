# The ordered twist contrast survives

**Verdict.** The proposed local cancellation fails. For the choice “leave out $+$” minus “leave out $-$”, the odd coefficient at order $q$ is the cover state $-L_{-3}\mathbf1/2$. Its contravariant square is 12. Its value in the **difference of two global vacuum blocks** is undetermined by the local calculation.

## The two extra twists

Use a chiral block on three labelled copies with given paths and permutations, as in [Gui, Theorem A](https://arxiv.org/pdf/2111.04662#page=8). Fix a bare transposition twist and its dual with identity coefficient one in this order. The cover vacuum has base weight $c/16=3/2$ for seed charge $c=24$. For spectator $s$ and active copies $i,j$, take the separation $\delta$ to zero at fixed ordinary value $z$. Then

$$
N_s=\delta^3\sigma_{ij}(z+\delta/2)\sigma^\vee_{ij}(z-\delta/2)
 =1+\frac{\delta^2}{16}(T_i+T_j)(z)+O(\delta^4).
$$

Indeed, on either active sheet the two-point cover is uniformized by $w=((Z-z-\delta/2)/(Z-z+\delta/2))^{1/2}$. Its normalized stress one-point function is
$$
\frac c{12}\{w,Z\}=
\frac{c\delta^2}{32((Z-z)^2-\delta^2/4)^2}.
$$
Dividing the leading term by the stress two-point coefficient $c/2$ gives $1/16$, also [Chen–Zhang, (3.12)–(3.13)](https://arxiv.org/pdf/1309.5453#page=10). The spectator decouples. $V_1=0$ eliminates products of weight-one fields. Single-copy primaries have zero one-point function on the uniformizing sphere. At weight three the only other possibilities are derivatives of weight-two fields, and the centered stress formula has no cubic term. Indeed $L_1L_{-1}=4$ on $V_2$, and $\ker L_1$ in $V_3$ consists of primaries by $V_1=0$ and the Virasoro relations.

For $XY=q$, target $z+X+Y$, the branch values are $z\pm2\sqrt q$. Thus $\delta^2=16q$ and $[q]N_s=T_i+T_j$. The common target change in [Shepherd-Barron, Proposition 2.2](https://arxiv.org/pdf/1306.6253#page=4) drops out of the contrast. More explicitly, gluing an inner vacuum disk with $w=t+q/t$ contributes $-qT$ in the outer coordinate, since $\{w,t\}=-6q/t^4+O(q^2)$. Applied to all copies this changes $T_i+T_j$ to $-T_s$.

## Approach the old branch only now

Let the old twist interchange $+,-$, with cover coordinate $x=\pm\sqrt z$. The third sheet is unramified. By [Barron–Dong–Mason, (3.6) and Theorem 3.9](https://arxiv.org/pdf/math/9803118#page=14), on the twisted ground state the two fields act upstairs as
$$
T_\pm(z)\sigma(0)\ \longleftrightarrow\quad
\left(\frac{c}{32z^2}+\frac{T(\pm\sqrt z)}{4z}\right)\mathbf1 .
$$
Hence the contrast is
$$
[q](N_+-N_-)\sigma(0)=(T_- - T_+)(z)\sigma(0)
\ \longleftrightarrow\quad
-\frac{L_{-3}\mathbf1}{2\sqrt z}+O(\sqrt z).
$$
The coefficient for $\delta^2$ is $-L_{-3}\mathbf1/32$. Reversing labels reverses the sign. Averaging would discard this state.

**Independent matrix element.** Pair with the cover bra $\langle0|L_3$ at infinity, retaining the spectator vacuum. The ground amplitude is zero. The contrast is exactly $-24/\sqrt z$ since $L_3L_{-3}\mathbf1=2c\mathbf1$ and higher grades pair to zero. In fact $L_{-3}\mathbf1$ is a base Virasoro primary of weight 3. The active modes are $L_{2n}/2+(c/16)\delta_{n0}$, and $L_2L_{-3}\mathbf1=5L_{-1}\mathbf1=0$. Thus even base Virasoro descendants of the ground state miss this probe. This auxiliary excited bra tests a local identity only.

## What the vacuum comparison tests

In a compatible common frame let $\mathcal T(x)$ be the difference of unnormalized stress insertions upstairs. At a zero of the vacuum difference the scalar Schwarzian drops out. Use the Schiffer convention above so $Q=-\mathcal T(x)(dx)^2=2x h(x)(dx)^2$, with positive response $r_s$ for the spectator. Then the coefficient tested is
$$
-\tfrac12\Delta\langle L_{-3}\mathbf1\rangle
=-\tfrac12\partial_x\mathcal T(0)=h(0).
$$
Here $L_{-3}\mathbf1=L_{-1}\omega$. Moving the old branch tests $\mathcal T(0)=0$, leaving its slope free. The comparison uses the Ward identification and common normalization discussed in [Argument](Argument.md). See [Carpi–Codogni, (32)–(33)](https://arxiv.org/pdf/2605.26972#page=41) for the stress transformation and contour action.

**A global Ward check with an exact rank.** Write $A=f^*\mathcal O(1)$, $R=(df)_0$, and $a_p=h_p(0)$ at each simple branch. For every $b\in H^0(K_C+4A)$, contract $Q$ with the meromorphic vector field $b/(df)^2$. Its only poles as a vector field are at most double on $R$. In the local frames $df=2x\,dx\otimes\partial_z$, $b=b_p(x)dx\otimes\partial_z^2$, the contraction has residue $a_pb_p(0)/2$. Consequently
$$
\sum_{p\in R} a_pb_p(0)=0.
$$
These tests allow **exactly** the conormal possibilities. Evaluation of $b$ has kernel $H^0(2A)$ because $R\sim K_C+2A$. Its rank is $g+11-h^0(2A)$, leaving $2g+4-(g+11-h^0(2A))=h^0(K_C-2A)$ by Riemann–Roch. Evaluation of $u\in H^0(K_C-2A)$ on $R$ is injective. Thus these contour identities leave the entire expected space, of dimension $g-4$ in the setting of [Test](Test.md).

The missing step is a global relation on the excited vacuum blocks beyond these Ward identities. Local stress algebra and absence of weight one supply no cancellation. No nonzero example for the actual vacuum difference is established.
