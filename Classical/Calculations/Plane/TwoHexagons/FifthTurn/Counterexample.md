# Moving the extra action to the exchange

[Two readings](Alignment.md) · [Exact replay](Counterexample.py) · [Output](Counterexample.txt)

This is a proposed counterexample to necessity if the exchange is also free to change. Use the calibrated switch model and the square and two projective comparisons of [Selection](../Selection/Proof.md). Assume the [projection kernel in the existing model](../Spokes/Freedom.md#what-follows-for-the-actual-switch-labels). Fix the common-origin pentagon, the exchange with minus edges $\{0,w\}$ on boxes 1 through 4, and the fold distinguishing box 4. The fold lift $\Phi$ is an involution as in [Spokes](../Spokes/Words.md). Products below act rightmost first. Greek names denote entire operations.

Let $\rho,\gamma,\Phi$ be the words called R, G, F in *Spokes*. Let $\sigma$ be the single original letter S. Thus $\rho^5=\sigma$. Put

$$
\alpha=\rho^6,\qquad \beta=\sigma\gamma .
$$

* The probes $\alpha,\gamma$ leave an extra reflection invisible.
* The probes $\alpha,\beta$ determine the fold up to the usual sign and basis change. Their orders are five and four.
* Both statements remain true on replacing $\alpha$ by $z\alpha$, whose fifth power is $z$.

The signed coordinate movements are identical throughout. The change is in the exchange lift. Each comparison uses its own calibrated reference target. The argument assumes no prior conclusion about the candidate on the new space.

## The reflection

Let $M,N$ be the commuting switches over $m=[8e_1],n=sm$, with $N=\Phi M\Phi^{-1}$. Write $\ell=m+n$. A lift preserving both labels has readings $i,j$ if it conjugates $M,N$ to $z^i M,z^j N$. On switches these are the pairings against $m,n$. On the new space $z=-I$. The readings are $00$ for $\alpha,\gamma$ and $01$ for $\beta,\sigma$.

Negate only the joint positive space of $M,N$, obtaining an involution $J$. All four spaces are nonempty since the nonsingular pairing supplies switches moving one to every other. Both $\alpha$ and $\gamma$ commute with $J$, and $\Phi$ exchanges $M,N$, so it commutes with $J$ too. Using $\Phi J$ on the new space and the old action unchanged passes all three comparisons. The sign pattern on the four spaces excludes $\pm I$ and $\pm MN$ as discrepancies. This also works for the word H and the corrected braid lift of *Spokes* in place of $\gamma$.

## The switch recovered from the modified exchange

For a candidate $A$ put $J=\Phi^{-1}A$ on the new space. The comparisons give projective commutation with $\alpha,\beta$ and $\Phi J\Phi^{-1}\sim J^{-1}$. Thus $J$ commutes projectively with every member of

$$
K=\langle\alpha,\beta,\Phi\alpha\Phi^{-1},\Phi\beta\Phi^{-1}\rangle.
$$

This use of $\Phi$ is a consequence of the square test. The fold itself need not belong to $K$. Put

$$
k=\alpha\beta\alpha\beta\alpha^{-1}\beta\alpha^{-1},\qquad
L=k\beta^2 k^{-1},\qquad
X=(\Phi\beta\Phi^{-1})\beta^{-1} L(\Phi L^{-1}\Phi^{-1}).
$$

The coordinate action of $L$ is a pure sign with cut $(w,w,w,w,0,0)$, by transporting the square's cut along $k$. This is the cut of the minus set of $\beta$. The unsigned exchange fixes box 4 as a box, hence commutes with the fold. Whole-box signs do too. Consequently $X$ has trivial coordinate action modulo overall sign and is a switch up to $z$. Its readings are $10+01=11$, since $L$ has readings zero. The replay finds its orbit under $\alpha,\beta$ already spans 23 binary dimensions.

Here and below we use the coordinate part of *Selection*. The projection of $K$ includes all signs from the even-block code $C_0$, since conjugates of the square give all cuts and the fold conjugates supply translations and then whole-box pairs. This argument depends only on the signed projections. It uses no fifth-power hypothesis. The lifts in $K$ of these signs will be enough.

## Why 23 dimensions suffice

Write $x$ for the label of $X$. The orbit of $x$ under $K$ lies in $\ell^\perp$, since $K$ fixes $m,n$ and $x$ has readings $11$. It spans that hyperplane by the replay or the argument below. Conjugating $X$ by $K$ preserves the projective commutation sign of $J$ with $X$. The switch $M$ anticommutes with every conjugate. Accordingly $J$ or $MJ$ commutes **exactly** with all switches of $\ell^\perp$.

Expand this exact commutant in the Pauli basis of the first tensor factor. Only labels in $(\ell^\perp)^\perp=\langle\ell\rangle$ survive. Thus, with $J'=J$ or $MJ$, and on the two eigenspaces of $MN$,

$$
J'=\Pi_+\otimes D_+ + \Pi_-\otimes D_- .
$$

Here $\Pi_\pm$ are the two projections on the first factor, and each $D_\pm$ is orthogonal on the 24 positions. The modified $J'$ still commutes projectively with $K$, since $K$ preserves the label of $M$.

The squares $\beta^2$ and $(\Phi\beta\Phi^{-1})^2$ commute exactly with $J'$ and with $M,N$. So do all their $K$-conjugates and products. As in *Selection*, the resulting pure masks separate the positions, and the resulting signed translations are transitive within each box. On each sector the first tensor factor cancels from these exact commutations. Thus $D_+,D_-$ are diagonal with one sign per box.

The turn preserves both sectors and fixes the center as a box. It cannot negate these sign lists by conjugation. Hence each list is constant on the rim. The exchange swaps sectors and interchanges the center with a rim box. Its four stationary rim boxes determine the single possible commutation sign from the two rim signs. The remaining two boxes then force each center sign to equal its own rim sign. Thus $J'$ is $\pm I$ or $\pm MN$. On restoring $M$ if needed, the square comparison forces the discrepancy label to be fixed by $s$, leaving exactly $0,\ell$.

## A paper proof of the orbit span

For any switch label $x$ of readings $11$, even just its orbit under $C_0$ spans $\ell^\perp$. Choose an odd representative of $x$. Let an even row $u=2c+4v$ with $c$ a codeword be perpendicular to the orbit. For $e,f\in C_0$, pair $u$ with

$$
(1-R_e)(1-R_f)x=4x|_{e\cap f}.
$$

This gives $\sum_{i\in e\cap f}c_i=0$ modulo two. Taking $e$ to be two whole boxes shows $c$ is constant within each box. Indeed $f$ can restrict to any two even patterns there by prescribing two cuts and adjusting complements outside. To compare two boxes, use two weight-four cut lists with disjoint blank pairs avoiding the two target boxes. Scale one so that the two cuts differ in both targets. The intersections of the masks have odd size exactly there, as in *Selection*. Thus $c$ is constant everywhere. Subtract twice an odd lattice row if necessary to reduce to $u=4v'$.

Pairing with single differences gives $v'\bmod2\in C_0^\perp=C+\langle\mathbf1_B\rangle$ for any whole box $B$. Hence the class of $u$ belongs to $\langle m,n\rangle$, and the readings of $x$ reduce this to $\langle\ell\rangle$. An odd row in the perpendicular space is impossible. Its difference under reversing two boxes would be even with nonconstant second bits, whereas every representative of $0$ or $\ell$ has constant second bits. This proves the orbit claim.


## Limits and replay

In these tests the candidate fold is the only unknown. Each exchange is compared with its own reference target. The example does not say that we may replace one probe and keep all the old measured data. The labels 00, 01, and 11 here are binary pairs.

The script also checks a different order-ten turn, the product of the original lowercase m with $\alpha$. It has fifth-power readings $11$. Its fifth power differs from S. Projective comparisons on their own cannot distinguish a turn from its central negative either.

Run the following in this directory using Python 3.12, mmgroup 1.0.8, and NumPy 2.3.5.

~~~sh
python3 -B Counterexample.py
~~~

This reruns the earlier [named checks](../Spokes/Named.py) and verifies the extra words, signs, and ranks. The argument about the unknown orthogonal operators is on paper.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
