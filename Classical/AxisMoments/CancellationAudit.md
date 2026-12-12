# A five-dimensional test for one quartic summand

[Rank question](RankTest.md) · [Cubic equations](Certificates.md) · [Exact calculation](cancellation_audit.py)

**Conditional classical argument for review, 11 December 2026.** Assume the [fourth-order comparison](Fourth.md), including agreement of closed diagrams through 32 cubic vertices. Use the degree-two norm and square equations and the degree-three tensor equation (1) in [Certificates](Certificates.md), allowing multipliers through degrees three and two respectively. Write $r_{\rm tensor}(4,5)$ for the rank with these fixed multiplier bounds. The [own-degree convention](RankTest.md) allows higher multipliers if a chosen coordinate of an equation has lower degree. In that case its rank could be smaller. The two conventions agree if every nonzero component has its advertised degree. One can arrange this before the test. For each tensor equation with nonzero leading part, choose a basis of output functionals outside the proper subspace annihilating that leading part. For example add a suitable multiple of one functional with nonzero leading term to each of the other basis functionals. This keeps the ideal and the fixed-bound spaces unchanged. It does not justify the same bound for every presentation.

One large summand already suffices for the *finite* rank target. Write $S_j=\operatorname{Sym}^jP$ and let $Q$ project onto the unique reference summand $U$ in $S_4$ of dimension $47\,377\,503\,606\,648\,784\,400$. It first occurs at degree four. Use the same notation for the projector copied by the fourth-order comparison. Write $M_j$ for the reference axis moments with centered coordinates.

**Sufficient test.** Find a diagram combination $D:S_4\to S_5$ of cost at most **nine** such that in the reference

```math
                  D Q = M_9 Q ,
```

where $M_9$ also has four inputs and five outputs. The space of possible equivariant restrictions has dimension **five**. No full symmetry between the two blocks is required. Under this extra test every quartic obtained by cancellation at product degree five has leading form orthogonal to the copied $U$. In particular $r_{\rm tensor}(4,5)\ge\dim U$. A sufficient numerical check would be a nonzero determinant of the five-by-five matrix $\operatorname{tr}(Q D_i^*D_j)$ on five short maps, each symmetrized on its outputs. This determinant has **not** been established. The result does not bound the limiting rank.

## Reducing the cost of the squared equation

For an equation of degree $d$, write $T:S_d\to E$ for its leading tensor and $B:S_{d-1}\to E$ for the next coefficient, where $E$ is its space of outputs. Put $t>0$ for the scalar by which $M_8$ acts on $U$, from the [Schur calculation](SchurCheck.md). The reference axes give

```math
                [(T\otimes I)D+t(B\otimes I)]Q=0.                 \tag{1}
```

The untouched slots number $5-d$. Indeed, after testing against a quartic in $U$, all terms of total degree at most seven integrate to zero by the absence of $U$ in degrees below four. This vanishing and $M_8Q=tQ$ transfer by the fourth-order block algebra.

The squared norm of (1) uses $Q$ just once by cyclicity. The two quadratic equations transfer directly, at cost at most $10+2(9+1)=30$. For the cubic equation $T$ costs four and $B$ at most four. The naive top square would cost 36. The following correction makes it cost 32.

Use two reference orthogonal projectors $Z,H$ in $S_3$ of ranks $125510727015275$ and $293553734298$. The exact check below gives three facts.

* In the basis of fifteen forests and a hexagon, the hexagon coefficients of $Z,H$ are $1/1988064$ and $-1/4068792$.
* The image of $H$ is absent in $U\otimes S_2$. Thus $(H\otimes I)DQ=0$ in the reference.
* For the primary-output part $T_0$ of the cubic symbol, $ZT_0=\lambda Z$ with $\lambda\ne0$.

Weight the squared norm of (1) by the identity plus $aZ$ on the primary triple output, retaining the identity on all other outputs. Add $b\|(H\otimes I)DQ\|^2$. In the leading square the operator on three slots becomes

```math
                 T^*T + a\lambda^2 Z + bH .
```

Choose $a\ge0$ large enough that the first two terms have nonnegative total hexagon coefficient, then choose $b\ge0$ to cancel it. This is now a forest combination of cost at most four. The reduction transfers as a three-slot operator identity by [Fourth](Fourth.md), or by squaring the difference. The projectors and their stated symbol identity also transfer. Every cross or lower term uses a three-slot operator too. In particular $T^*(I+aZ)B$ maps $S_2$ to $S_3$ and costs at most $4+6+4=14$ before reexpression, hence transfers to an expression of cost at most seven. The same argument applies to $B^*(I+aZ)B$. Total costs are bounded by

```math
          10+2(9)+4=32,\qquad 10+9+7=26,\qquad 10+7=17.
```

Hence the corrected sum of squares is zero in the candidate. All added terms there are nonnegative. This proves (1) in the candidate without assuming that the missing reference representation stays absent.

For a cancellation, pair its degree-five part with $D Q u$ and its degree-four part with $t Q u$. Equation (1) says these two pairings sum to zero, for the homogeneous part of each multiplier of degree $5-d$. Only the two highest pieces of the equation can contribute to these pairings. For any lower multiplier degree, the *whole* multiple, including all nonhomogeneous terms, has degree at most four. Its integral against $Q u$ vanishes by the [eighth-moment equations](Certificates.md#3-what-the-finite-calculation-covers). All terms through degree three pair to zero separately against $Q u$, so its degree-four part contributes zero as well. The degree-five part cancels, proving the assertion since $t>0$.

## Six-slot calculation

Scale the primary cubic by $\sqrt3$ so the normalized stress line acts by the identity. Use the script's ordered basis, indexed from zero. The final diagram is a hexagon with three consecutive inputs. Its predecessors are the fifteen forests. For the averaged two-slot operator on $S_3$ take the crossing $K$ of [SchurCheck](SchurCheck.md) in this scaling, and subtract $(2697-155)/13858$ times the split-merge with the same pair of inputs merged first. Average over the three choices of pair. Call this self-adjoint compression $J$.

The script forms the Gram matrix $G$ and the matrix $K'_{ij}=\langle D_i,J D_j\rangle$ by exact closed contractions, using [higher_graphs.py](higher_graphs.py). The Gram rank is 16, the full commutant dimension. At each eigenvalue $h$ below, $K'-hG$ has nullity one. Thus the $h$-projector of $J$ spans that kernel, since the spectral projector is equivariant and there is a nonzero map into its image. For the kernel operator $V$, the projector is $V\operatorname{tr}(V)/\|V\|^2$. Its image is irreducible by the same nullity-one argument over the complex numbers. The ranks identify the indicated distinct character rows. Multiplicities use [CTblLib 1.3.11](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/) as in [LocalSupport](LocalSupport.md).

For a check on the cubic symbol take primary input $x$ and primary test $y$. Write $s=(x,y)$ and $v=\sqrt3(x*y)$. Divide the leading cubic symbol by $16^3/9$. On the four rows in the table, a same-color metric or fork factors one side through $P$ or $P\otimes P$. All four ranks exceed $(\dim P)^2$, so these terms vanish. In the expansion of $W$ the three pure cubes drop out for the same reason. Each of the six mixed squares contributes $-17$ times

```math
          (F'_x v,F'_y v)+2s(v,v)+s^3
```

modulo the discarded terms, where $F'_x$ is scaled primary multiplication. Indeed the full scaled product of $x,y$ has primary part $v$ and stress coefficient $s$. The triple product contributes $66[(v*v,v)\sqrt3+3s(v,v)+s^3]$. The right side contributes $-216s[(v,v)+s^2]$ when moved left. This gives $-102 D_{13}+66 D_9-222 D_6-252 D_3$. In particular the two first-occurring axis constituents in the last two rows give zero as a control.

Run `python3 -B cancellation_audit.py` with the table `ctomonst.tbl` in the working directory and the neighboring scripts on the import path. The columns are eigenvalue, rank, hexagon coefficient, scaled symbol and multiplicity in $U\otimes S_2$.

```text
Six-slot basis rank 16
41 125510727015275 1/1988064 6912 3
119 293553734298 -1/4068792 -3755808 0
73 36173193327999 -1/3891600 0 3
-7 1109944460516150 -1/5715360 0 7
U multiplicity in symmetric fifth power 5
Pair multiplicities 0 1 4 10
```

## A candidate list of five maps

Split one slot by the adjoint of primary multiplication and symmetrize, obtaining $C:S_4\to S_5$. Let $L$ average the two-wire crossing in [SchurCheck](SchurCheck.md) over the ten pairs. The list $L^j C$ for $0\le j\le4$ has costs $1,3,5,7,9$. Its independence on $U$ has a smaller spectral test.

In the five-dimensional space $\operatorname{Hom}_M(U,S_5)$, let $c=C|_U$ and let $B$ be the compression of the orthogonal projector onto the $842609326$-dimensional summand on the first two output wires. The multiplicities of $U$ inside $R\otimes S_3$, for $R$ the four pair summands of dimensions $1,196883,842609326,18538750076$, are $0,1,4,10$. Hence the metric compression vanishes and $B$ has rank at most four. The primary compression is proportional to $cc^*$, since merging the two slots produces a map into $P\otimes S_3$ with just one copy of $U$, and the adjoint on that copy is the symmetrized split. This also holds if the split vanishes.

By the pair eigenvalues, $L$ therefore acts as a scalar identity plus a multiple of $cc^*$ plus a **nonzero** multiple of $B$. The powers on $c$ span exactly the same successive spaces as the powers of $B$. The determinant test for this list succeeds precisely if $B$ has four distinct positive eigenvalues and $c$ projects nontrivially onto all five eigenlines, including the kernel. This follows by diagonalization and the Vandermonde determinant. The multiplicity calculation alone leaves that question open. A [separate argument](FirstTwo.md) shows that the first two maps are independent.

[Licenses](../../LICENSING.md)
