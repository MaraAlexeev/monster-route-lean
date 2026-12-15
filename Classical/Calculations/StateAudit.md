# Research check of the weight-three counts and the sign criterion

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

15 December 2026. I reviewed [StateCheck](StateCheck.md) through §7 and ran [its script](state_check.py) locally. The reviewed files had SHA-256 prefixes `4f2ee7b8583f` and `a7107bb28421`.

**Verdict.** I obtain the same rank difference of **75,776** and the same third-moment difference of **98,304** in the opposite direction. The six-twist contraction works for the paired formal vacuum convention. The stronger §7 criterion for an arbitrary orthogonal splitting also passes. Below I give a direct check of the original closed-subspace version and an orientation bound that works even before correcting an approximate sign. Finding a suitable splitting at charge 24 remains open.

This is a local mathematical review. I used the inversion orbifold construction, its unitary extension with the indicated old real form, the standard twisted lattice module and the four charge-24 trace identities as inputs. I did not reverify those literature inputs or formalize the proofs.

## 1. Independent counts at charge 40

I generated the octads a second way. If $g_i$ are the original twenty rows and $x$ the new word, use $x$ and $g_i+x_i g_0$ for $1\le i<20$. Both choices have $x_0=1$. These generate the self-dual neighbor, so their columns serve as parity checks. The 780 two-column sums are distinct in each code. Equal syndromes on two distinct four-subsets therefore give disjoint subsets, since an overlap would give a nonzero word of weight at most six. Each octad appears in exactly $\binom84/2=35$ such collisions. This recovered 285 octads per code and the full multiplicity distributions of §2.

In $K$ the squared norm is $\sum t_i^2/2$. At norm six the possibilities with odd coordinates have either eight odd entries and one outside unit or twelve odd entries. An entry of magnitude three together with the required minimum eight odd entries costs at least 16 in $\sum t_i^2$. The all-even possibility of three units fails the sum condition. In the shifted coset the one extraordinary quarter-coordinate has magnitude three, and exactly one sign fits its residue. This contributes $40\cdot 2^{19}$ opposite pairs, all unreachable. Including the twist gives the stated 86,666,240 states.

All 1,960,960 oscillator, excited-line and outside-unit outputs counted together are reached. In particular the mode-zero oscillator matrices span all ordered products of symmetric matrices, and a quadratic acting on a shortest line supplies every oscillator direction. For a half-dodecad the two shared positions of two octads must cancel. The exclusive signs have even total minus parity, so the two requirements on the shared signs agree. There are two decompositions for each unordered support pair. The simple pole gives that line without a second channel. The **rank** counts each reachable line once, regardless of the number of decompositions. Thus the respective product dimensions are

$$
1,960,960+1,024\cdot17,178=19,551,232,\qquad
1,960,960+1,024\cdot17,252=19,627,008.
$$

Skew symmetry and the stress input give the full symmetric image $DB$. The alternating image lies in $\ker L_1$ and $L_1D=4I$ on $B$. Subtracting 20,620 gives **19,530,612** and **19,606,388**.

I checked the block normalizations with the determinant metric. In §3 the projected coefficient from an unordered double-pole pair is $Ps/2$ up to sign in orthonormal coordinates, so the ordered sum has factor $1/8$. At a simple pole each decomposition contributes $1/2$. For the seven-dimensional inside block I used the smaller-support Gram calculation

$$
H_{ij}=|O\cap O_i\cap O_j|-2,\qquad
\operatorname{tr}(10I+VV^t)^j
=7\cdot10^j+\sum_{a=1}^j\binom ja 10^{j-a}\operatorname{tr}H^a ,
$$

where the columns of $V$ are the projected four-subsets in §3 and $H=V^tV$. This avoids extending the inside block by a constant eigenvector. I get the following independent check on cancellation.

| Contribution to $\operatorname{tr}R^3$ | FF | 3F9 | FF minus 3F9 |
|---|---:|---:|---:|
| Zero momentum and distinguished coordinate directions | 173,365,920 | 173,365,920 | 0 |
| Coordinate lines, other directions | 145,203,840 | 145,203,840 | 0 |
| Outside octad directions and outside-unit lines | 467,214,336 | 467,066,880 | 147,456 |
| Inside octad directions | 451,321,344 | 451,124,736 | 196,608 |
| Dodecads | 127,451,136 | 127,696,896 | −245,760 |
| **Total** | **1,364,556,576** | **1,364,458,272** | **98,304** |

The first two traces are 41,220,360 and 164,866,896 on each side. The dodecad count alone explains the rank difference. The third trace requires the other blocks too. Expanding the alternating Gram formula gives the prism and $K_{3,3}$ with the ordered-pair factor $1/8$. Cutting to a spanning path leaves four pairs. The outer grade-two test has $L_1=0$, so the indicated modes read the weight-two product contraction exactly. The [formal reordering lemma](../Notes/HairBlindPartition.md#2-which-contractions-the-formal-series-supply) then supplies a genus-four distinction.

## 2. Triple data and the six twists

The finite equations in §4 pass. In particular a zero or full nonempty combination fixes one of the words after a change of variables and reduces to pair data. The orbit generators exchange variables, add one variable to another and complement a variable. The first three weights may consequently be restricted to their pair representatives. The four cell sizes depend only on these first three weights. MacWilliams summation over the third word works separately for each fixed ordered pair before aggregation. Sorting the three pair intersections loses no ordered information because every permutation of the three edges of a triangle comes from a permutation of its vertices. I reproduced ranks 28 and 215, 222, 232 modulo 101 and repeated the elimination modulo 103 and 1009 with the same ranks. One prime with full column rank suffices. The argument gives equality for all lattice Gram triples because coordinate permutations preserve the total congruence in each coset.

The distinction between a formal series and a coefficient in one expansion matters here. Reorder each **whole restricted series** by locality, establish equality for every mode tuple in the chosen order, then cancel the common locality polynomial in the desired iterated Laurent field. Reordering individual modes without those steps would be invalid.

For the order $A B C C B A$, number the four trilinear vertices from the left after absorbing the vacuum ends. Edges $A,B$ join 1 to 4, $C$ joins 2 to 3, and the internal edges join consecutive vertices.

* If only $A,C$ are twisted, the twisted cycle is $1,2,3,4,1$. Each of the two old edges contributes its lift twice.
* If all three are twisted, two twisted edges join 1 to 4 and two more join 2 to 3. The old edges $1,2$ and $3,4$ carry $\alpha,\beta$. Both cycles see exactly one copy of each old label. The contraction gives a **product of two traces**.

Invariant adjunction and skew symmetry allow an old field at each vertex with one incoming and one outgoing twisted state. For a fixed mode and grades the translation and $L_1$ sums are finite. They preserve the old momentum lines and act trivially on the finite factor in the twist. The same lift occurs at both ends of an old edge. To see why excited old states introduce no new lift, use twisted Jacobi with a Heisenberg insertion $h$ to obtain $Y^T(h_{-r}b,z)$ recursively. The other iterate terms have $h_{-r+j}b$ with $j>0$, hence lower weight, and the product terms only compose $Y^T(b,z)$ with oscillators. The recursion is orthogonally covariant and preserves the finite lift of $b$.

With an oriented cycle the compact real basis sums are matrix traces. One can then complexify the trace and use the Fock factorization. At each allowed integral grade the parity restriction is on the oscillators only. For distinct classes modulo $2L$, conjugating the product of lifts by an anticommuting lift kills the trace. In the equal-class case $\gamma_\beta=\pm\gamma_\alpha$ and $\gamma_\alpha^2=(-1)^{\alpha^2/2}I$. Reversing the order inside one trace has no effect. Thus the product is precisely $2^{40}\mathbf1_{\alpha-\beta\in 2L}$, including the zero labels. The old paired basis is essential to cancellation of the representative sign.

For signed representatives of Gram data $(a,b,c)=(\alpha^2,(\alpha,\beta),\beta^2)$ the congruent pairs correspond bijectively to lattice pairs $\alpha,\lambda$ of Gram data $(a,(b-a)/2,(c+a-2b)/4)$ via $\beta=\alpha+2\lambda$. Aggregate pair counts suffice even if the Gram matrix of an individual pair leaves its congruence undetermined. Divide by two for each nonzero old line. With zero or one twisted pair the cocycle reordering or the single trace removes all lift choices as in §5. I see no missing sector. This supports equality through genus three in the stated formal convention, without an assertion about geometric sewing.

## 3. The sign test at charge 24

I checked the stronger arbitrary-splitting proof in §7 against [the spectral identities](../AxisMoments/RankIdentity.md) and [the rearrangement](GapOperator.md). The two ranks are those of $QPQ$ and $I-QPQ$ **on the range of $Q$**. Therefore $k$ counts fractional eigenvalues. With $D_0$ as in §7, $k=0$ is equivalent to $D_0=0$, also equivalent to the trace equality in §6.

The rearrangement has squared norm four times the exterior squared norm. Its restriction to skew matrices is exactly $R$ in the normalized basis by the indicated difference identity. The symmetric part thus contributes three times the exterior squared norm, also for the difference under conjugation. The two off-diagonal blocks of the commutator give the factor two in (2). The symmetrization in Step 3 needs the transpose on $K(X^t)$ for nonsymmetric $X$. Its skew eigenvalues are $1/3,-845/3$, both below 899. Pairing $b-af$ with $ST(M_0)$ gives $A\|M_0\|^2$ as claimed. These checks yield (3), the exact criterion up to sign and the claim about the stabilizer. For two unrelated cubics with the same $R$, use the common slice projector and $\delta=d-\|M\|^2=0$ directly.

**Closed subspace.** If $0\ne W\ne E$ and $W*W\subset W$, the orientation is fixed. A symmetry negative on $W$ would force $W*W\subset N$ and $W*N\subset W$. Closure and invariance of the metric also give $W*N\subset N$. Thus $F_w=0$ for every $w\in W$, contradicting the second trace. The trace equality therefore detects exactly $I_W\oplus(-I_N)$.

Here is a separate check of the proposed common-eigenline proof. Write $A_w=F_w|_N$ and $B_x y=\operatorname{pr}_N(x*y)$ for $x,y\in N$. Vanishing of the mixed-to-$\bigwedge^2N$ block means $[A_w,B_x]=0$. Hence

$$
A_w B_x y=B_{A_w x}y=B_x A_w y.
$$

On the invariant span of the $B_x y$ the $A_w$ commute, by placing two actions on different arguments. If this span is nonzero take a common unit eigenvector $x$ with $A_w x=(t,w)x$, $t\in W$. The range of $B_x$ lies in that same joint eigenspace because $B_x y=B_y x$. The $WW$ block of $F_x^2$ is $tt^t$ and the $NN$ block is supported on that eigenspace with trace $A-\|t\|^2$. Consequently

$$
899(t,w)=\operatorname{tr}(F_wF_x^2)=(F_w t,t)+(A-\|t\|^2)(t,w).
$$

By closure and the Gram identity, $W\wedge x$ is invariant under $R$ when the cross block vanishes. Its operator is $H=I/3+F_t|_W-tt^t$. The last display gives $Ht=-3720t$, impossible by positivity unless $t=0$. Then $H=I/3$ on nonzero $W$, impossible by $R^2=282R$. Thus the negative cubic vanishes. This derivation needs neither simple joint spectrum nor a bound on the size of a slice.

**Tolerances and a sharpening.** The script gives strict thresholds 12.9285375 and 3732.7220918. The correction implications still use [FirstOrbit](../Notes/FirstOrbit.md) and [ApproximateSign](../AxisMoments/ApproximateSign.md) with their respective hypotheses, including the latter's slice bound. The proposed upper dimension can be reduced to **98,491** using just the four trace laws. In fact even the better approximate orientation is forced at either threshold.

Let $Z$ project onto the proposed negative space of dimension $h$, and write $u,v,z$ for the squared cubic norms in the fixed orders $---,--+,-++$. Then $Ah=u+2v+z$, $\langle Z,KZ\rangle=u+v$ and the ordered odd sum is $u+3z$. Since $K(I)=AI$ and $\ell=-7/3$ is a lower bound on the scalar complement,

$$
u+3z\ \ge\ u-z=2\langle Z,KZ\rangle-Ah
\ \ge\ 2h(A-\ell)(h-492456/5)/d .
$$

At $h=98,579$ this lower bound is $86,552,362/213>138,580$. Thus the better trial orientation must have 98,304 negatives in either tolerance test. An exact sign has odd sum zero, so $h\le98,491$. Combining with the conditional correction by at most 600 gives the interval **97,704 through 98,491**.

**Remaining question.** The charge-40 controls show a failure of inference from counts away from saturation. At charge 24 the criterion tests an actual candidate splitting. Neither argument supplies one with the required dimensions and overlap. The passage from a table sign to a VOA automorphism and any ensuing recognition remain separate inputs to the proposed application.
