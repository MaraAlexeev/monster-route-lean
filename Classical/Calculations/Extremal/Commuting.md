# A weight-four commutant test and the limit of the weight-five argument

*AI-generated note for independent review · 15 December 2026*. Use the hypotheses and normalizations of [PhysicalAction](../../Papers/PhysicalAction.md), including the positive compact form and unitarity. The last step at charge one uses the project's [OneToTwentyFour](../../AxisMoments/OneToTwentyFour.md), itself a classical proposal.

## A test using the multiplication

Write $B=V_2$, $j=\omega/2$, $P=j^\perp$, $L_x$ for multiplication on $B$, $F_x$ for its compression to $P$ when $x\in P$. Use the matrix spaces $G,\mathcal L$ of PhysicalAction, extended by zero on $j$. Orthogonal projections to them are $\Pi_4,\Pi_3$. Norms of matrices are Frobenius norms. For $e^2=2e$ of charge $c=2(e,e)$ write
$$
 A_e H=3\Pi_4(L_e H+H L_e)-(c/3) H,\qquad
 D_e(H)=6\operatorname{tr}(H^2L_e)-(c/3)\|H\|^2.
$$
Then $D_e(H)=(H,A_eH)$. Here is a sufficient test that does not require finding an energy-one tangent.

**For any $0<c\le1$, find $H\in G$ commuting with the full $L_e$ and satisfying**
$$
 18\operatorname{tr}(H^2L_e)>c\|H\|^2.
$$
**Then $c=1$ and there is a nonzero pure weight-four primary on the $e$ side.** The cited charge-one argument gives a matrix algebra of order 24 and perpendicular Ising vectors. This is conditional recognition. There is no existence proof for such an $e,H$ in an unknown theory.

At a global cubic maximum with charge at most one **every commuting $H$ has equality** in the test. Indeed the only possibility for strict inequality gives a cubic value of four somewhere, exceeding the charge-one value $\sqrt8$. A complementary-side primary can produce a commuting matrix, so finding a commutant alone is insufficient.

There is a quantitative physical obstruction even away from commuting. Put
$$
 J_e=\{H\in G: He=0,\ \Pi_3[L_e,H]=0\}.
$$
For $0<c<1$, write $c=1-6/(m(m+1))$. For every $H\in J_e$,
$$
 \boxed{27\|[L_e,H]\|^2\ \ge\ \frac{6}{m+1}D_e(H).} \tag{1}
$$
At $m=3,4$ one can replace $6/(m+1)$ by $7/2,5/2$ respectively. In particular at $m=3$ a commuting $H\in G$ places at least $5/9$ of its squared norm on the zero-energy space, since the first nonzero energy on $B$ is $1/16$ and the required mean is $1/36$. These statements constrain matrices of products, independently of any search over lists of spectra.

## Proof

Write $q=\Phi(H)/\sqrt{54}$ in PhysicalAction. Then $o(q)|_B=\sqrt{54}H$ by the pairing in its §3 and skew symmetry. Also $e_3q=\sqrt{54}He$ and $e_2q=\sqrt{564/54}\,\Pi_3[L_e,H]$ in the primary-three identification by its Lemma 4. Thus $J_e$ is exactly the joint primary space of the two Virasoro actions in grade four. The first two positive modes of each suffice by the Lie brackets. This space is preserved by $e_1$, whose matrix there is $A_e$. If $[L_e,H]=0$, the vectors $He$ and $H(\omega-e)=-He$ have respective energies two and zero, so both vanish.

On $J_e$ we have the identity
$$
 27\|[L_e,H]\|^2=4D_e(H)-\|A_eH\|^2. \tag{2}
$$
The computation below proves a stronger version from just the four mixed traces. Here is a direct physical check. For $q$ jointly primary with $e$-energy $s$, the vector $r=e_0q-(s/4) L_{-1}^{\rm amb}q$ is ambient primary of weight five. Its norm squared is $s(4-s)\|q\|^2/2$ by the two commuting Virasoro actions, and $o(r)=[e_1,o(q)]$. For any ambient primary $r$ of weight five, $\|o(r)|_B\|^2=4\|r\|^2$. Indeed the map $F$ of [WeightFiveReferee](../../WeightTwo/double-top/WeightFiveReferee.md) has $F^*F=8I+(8/7)w^*w$, is onto the quasiprimaries and sends $\operatorname{im}w^*$ into descendants. Thus $\|F^*r\|^2=8\|r\|^2$. Its exterior-pair entries are $-2(o(r)a,b)$ by adjunction and skew symmetry. The matrix counts each pair twice. This yields (2), with different $s$ mutually orthogonal also after applying the map $q\mapsto r$, since an $e$-lowering derivative is orthogonal to a complementary lowering derivative on joint primaries.

For $c<1$ the [Friedan–Qiu–Shenker unitarity theorem](https://www.physics.rutgers.edu/~friedan/papers/Commun_Math_Phys_107_535_1986.pdf) gives $s=(k^2-1)/(4m(m+1))$ where $k=|(m+1)p-mq|$ with $1\le p<m$ and $1\le q\le m$ (see also the [Kac table, equation 10.81](https://www.phys.ens.psl.eu/~jacobsen/AIMES/AIMES-complete-lecture-notes.pdf#page=151)). As $s\le4$, one has $k^2\le (4m+2)^2-3$, hence $k\le4m+1$. The value $4m$ would require $p=0$ modulo $m$. For $4m+1$ the only possibilities have $(p,q)=(1,-3)$ or $(m-1,m+4)$, both excluded. Hence $k\le4m-1$ and $s\le 4-6/(m+1)$. At $m=3,4$ the actual maxima are $1/2,3/2$. Summing $s(4-s)$ gives (1). This is where the surrounding theory supplies more than the sum of squares. No logical independence theorem for abstract tables is claimed.

For all $c$, (2) and positive energy show that $G\cap\operatorname{Cent}(L_e)$ is precisely the orthogonal sum of the two pure primary spaces. On this sum $A_e/4$ is the orthogonal projection onto the $e$ side and its squared projected norm is $D_e(H)/4$. This proves the test. A further physical check valid at any charge is that the two matrix spaces obtained by these projections must commute **with each other elementwise**, since their fields belong to the two commuting cosets. The same holds for either side against multiplication by every vector of the opposite endpoint.

## The spurious solution in the primary commutant

Removing the scalar row before solving the linear system creates a false positive at **every** proper stress. Set $t=c/12$, $x=e-tj$, $X=F_x$, $u=\|x\|^2=3t(2-t)$ and $a=2-2t$. Then $Xx=ax$. The projector of [FourthAction §3](../../Calculations/FourthAction.md) gives
$$
 H_* = \Pi_4(xx^t)=
 \frac{3X^2+7xx^t-(13865/196883)uI-(8112/13858)aX}{162}.
$$
Consequently $[X,H_*]=0$, yet $H_*x=\kappa x$ where
$$
 162\kappa=(3-8112/13858)a^2+(7-13865/196883)u>0.
$$
It leaks even at a global maximum. In the full commutator the scalar row and column give $\|[L_e,H_*]\|^2=2\kappa^2 u/3$ and $\Pi_3[L_e,H_*]=0$. By (3) below,
$$
 4 D_e(H_*)=\|A_e H_*\|^2+(1278/41)\kappa^2u>0.
$$
Thus it would even pass the strict weighted test if one used the compressed commutator.

At any positive local cubic maximum with $0<c\le1$ this is the **only extra line**. The other eigenvalues of $X$ are at most $1-t$ by the spherical Hessian, strictly below $a$. Thus any symmetric matrix commuting with $X$ sends $x$ to $\lambda x$. Subtracting $(\lambda/\kappa) H_*$ gives a matrix killing $x$ which now commutes with the full $L_e$. The two summands are orthogonal since $(H_*,H)=(x,Hx)$ for $H\in G$. The test on primary matrices must project off this known line first.

There is also a dimension obstruction. At a global maximum with $0<c\le1$ put $d_h=\dim B_h$ for the $L_e$ eigenspaces and $d'_0=d_0-1$, $d'_h=d_h$ for $h>0$. Then
$$
 \dim(G\cap\operatorname{Cent}(X))
 \le 1+ \sum_{0\le h\le c/18}\binom{d'_h+1}{2}.
$$
Indeed after removing $H_*$ every remaining matrix kills $\omega-e$ and has weighted mean $c/18$ when nonzero. Restriction to these low blocks is injective. If a charge-one local maximum violates this dimension bound, the kernel of restriction contains a nonzero full commuting matrix vanishing on every low block. Its weighted mean strictly exceeds $c/18$, so the test applies and gives the coordinate conclusion and a larger cubic value elsewhere.

## Why the basic sum of squares is automatic

For primary $x$ and $H\in G$ put $X=F_x$, $C=[L_x,H]$ and $p=\Pi_3 C$. Extend $A$ linearly to arbitrary inputs as in PhysicalAction. The algebraic identity is
$$
 27\|C\|^2=2(H,A_{x^2}H)-\|A_xH\|^2+
       \frac{1081}{27}\|p\|^2-\frac{540}{41}\|Hx\|^2. \tag{3}
$$
Adding $t j$ to $x$ leaves both sides unchanged since $A_j=2I$ and commutators with the unit vanish. For a stress, (3) specializes to (2) on $J_e$. For general $H$ the physical leakage bound of [PhysicalAudit §9](../../Calculations/PhysicalAudit.md) becomes
$$
 \|\Pi_3 [L_e,H]\|^2\le\frac{729}{1128}\|[L_e,H]\|^2.
$$
The norm identity alone does not assert this additional inequality.

**Exact certificate.** With $U=\operatorname{tr}(H^2 F_{x*x})$, $M=\|Hx\|^2$, $D=\operatorname{tr}(H^2 X^2)$, $E=\operatorname{tr}(HXHX)$, $I=\|x\|^2\|H\|^2$, the residual on the right minus the left of (3) is
$$
 \tfrac43 I+12U-\tfrac{1278}{41}M-54D+54E+
 \tfrac{4324}{27}\|\Pi_3 XH\|^2-36\|\Pi_4 XH\|^2.
$$
Here $*$ is primary multiplication. In particular the scalar row of $C$ contributes $2M/3$ to its squared norm.

For each of the seven forms take its self-adjoint representing operator on $G$ with $x$ fixed. The script [grade5.py](grade5.py) contracts the Hilbert–Schmidt products of these operators averaged over a standard Gaussian $x$. Each external $H$ pair contributes the projector of [FourthAction §3](../../Calculations/FourthAction.md), and each of the three Gaussian pairings has coefficient one. The skew projector is $(I+\sum D_i\otimes D_i)\operatorname{Alt}/846$ for $D_i=\sqrt3 F_i$. The closed graph evaluator is the same as in GlobalSeven. It uses short trace reductions and swaps on pentagons from the nonalternating fifth trace, itself derived from the four laws. No additional graph values are supplied. All seven products against the residual vanish exactly. Consequently its averaged squared norm is zero, so the polynomial identity holds for every input over a positive real table under those laws. Run `python3 -B grade5.py` here in the supplied directory layout.

## Controls and limits

* In the rank-one oscillator example the pure quartic $J$ gives a commuting matrix of mean $\operatorname{tr}(H^2L_e)/\|H\|^2=13/18$. Taking the same $J$ in a **different perpendicular** oscillator coordinate gives a nonzero commuting matrix with mean $1/18$ instead. For a direct check, the even rank-one vacuum oscillator at grade four has the three vectors with oscillator partitions $(3,1),(2,2),(1,1,1,1)$. Its two Virasoro vacuum descendants are independent and the remaining line is primary, since lower even grades have only vacuum descendants. These states occur in the untwisted even Leech subalgebra. The pure primary survives on weight two by the isometry. Orthogonality to the other coordinate gives complementary energy four for the second example.
* The elementary estimate (2) admits a formal scalar eigenvalue $s=4$ with commutator zero at any $c$ and permits $s\uparrow4$ with arbitrarily small commutator. The physical gap (1) excludes both for each fixed $c<1$. This comparison concerns the relaxation, without constructing a table.
* The constraints leave $c>1$ open, and provide no uniform gap as $c\uparrow1$. Vanishing leakage for all matrices at a maximum would be false. For $x=e-(c/12)j\ne0$ some $H\in G$ has $Hx\ne0$, since $\sum_{H\text{ basis}} H^2=(\dim G/\dim P)I_P$ by tracing one pair of the displayed projector. Such an $H$ leaks into the descendant $C(Hx)$ of PhysicalAudit §9, including at an Ising maximum.

[Research plan and checks](README.md) · [Licenses and reuse](../../../LICENSING.md)
