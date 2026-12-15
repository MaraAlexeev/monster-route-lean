# Review of small supports and large kernels

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December 2026. I find **both proposed implications valid** with the stated project inputs. I checked [SupportExtension](SupportExtension.md) against [SmallSupport](SmallSupport.md) and [FourStates](FourStates.md), and [LargeAudit](LargeAudit.md) against [LargeKernels](LargeKernels.md). The latter's cutoff of 39,940 is inclusive. The local support theorem still has two exceptional tables. Excluding one of them requires the ambient hypotheses.

**A further proposal for review.** The same kernel classification holds for $n(x)\ge38{,}869$ using the project's scalar seventh identity. The [rational certificates](support_kernel.py) need only the Python standard library. The argument gives no reason that a vector with large nullity exists. The earlier recognition, trace, unitarity and fusion results retain their separate dependencies throughout.

## 1. Checking the support reduction

Take a real stress $a$ with $a^2=2a$, charge $C=2(a,a)\le2$, and $A=\ker(L_a-2)$ of dimension at least four. The unit is $a/2$. Closure follows from zero energy and zero translation for $\omega-a$. The latter follows by the norm of the translation of a highest vector. At weight two the missing grade one and orthogonality to a stress suffice for the highest-vector assertion. This also works for the smaller zero spaces used in the proof.

At $C=2$ use FourStates. For $C<2$, polarization when the maximum cubic on $D=A\cap a^\perp$ vanishes would give a charge-$C/2$ stress of transverse energy one. That contradicts the minimal-model list. With positive maximum $T$ at a unit $y$, every tangent energy $h$ of the minimizing stress satisfies $6c_m/C-2\le h\le1$. In particular $m\le9$. The parameter $b=(1-h-r_m)/(2r_m)$ strictly increases as $C$ decreases at each allowed $h$. Here $r_m=1-2c_m/C>0$. This excludes all tabulated entries with $b=1$ at $C=2$. An entry reaching one later still needs treatment.

**The extra tangent vector is legitimate.** At index four, the $7/16$ label squared admits just the vacuum and $3/2$. Fusing it with $3/5$ admits just $3/80$. Only the vacuum family can contribute in the first product and neither tangent output is available in the second. The components on $a,y$ vanish in the product with an orthogonal eigenvector. Thus the chosen $x$ kills the transverse $z$ even if several copies of $7/16$ occur. Otherwise the one-energy space $E$ is all of $D\cap y^\perp$. Maximizing its cubic gives $x^2\in\langle a,y,x\rangle$, so self-adjointness leaves $E\cap x^\perp$ invariant. The cubic bound $-d\le e\le d/2$ on that complement follows by applying the two-point mean and second variation to the projected cubic of $E$. Closure of $E$ itself is unnecessary.

Writing the circle point as $-s y+v x$, its normalized positive value is $t=b/s-(1+b)s=2bs+dv$. The vector $z$ is orthogonal to both $a$ and this point, hence highest for the new stress. In the mixed-energy case its energy is $1-r_n+r_n b_z/b$, where $0<b_z\le b$. This exceeds the largest allowed weight at most one. In the other case $W=bs/t$ satisfies
$$
 W\le \tfrac12-\frac{1}{3(n+1)r_n}\le(9-n)/18 .
$$
For $n\ge7$ this gives $t^2\ge81b^3/(1+10b)$. The two comparisons $72/23>1$ and $9/64>91/775$ exclude that range. The ratio $T_n^2/T_m^2$ indeed increases with $C$ when $n>m$. Its logarithmic derivative is
$$
 (c_n-c_m)\left(\frac4{(C-2c_n)(C-2c_m)}
                 -\frac1{(C-c_n)(C-c_m)}\right)>0 .
$$
The residual index-four case has $s=b/(1+b)$. At $b=1$ one gets $d=e=0$ and forbidden energy one. For $b<1$ the other critical ratio has square $(2b-1)^2(1+b)/2<1$. At ratio zero, centering still produces the equal split. The formula for the resulting charge has the claimed upper bound $7/8$, since for $1/5<r\le3/10$ the factor multiplying $(2/5-2r)^2$ in $(\rho'')^2$ decreases to $5/8$, whose square root exceeds $5/8$. This leaves exactly $4/5$ and $6/7$ as possibilities above $7/10$.

## 2. The Ising case and shorter sign checks

Splitting a zero space of dimension at least two costs less than $3/2$ in all. Without another Ising piece the only possible split is $7/10+7/10$. With a one-dimensional zero space, two orthogonal half-energy vectors give the forbidden transverse energy one by the circle argument. The same applies on the spin space if the half-energy space vanishes. In the remaining case the half-energy space is a line. Its multiplication on the spin space is self-adjoint and preserves that space by fusion. Choosing a unit eigenvector there closes the four-space, including its square since the spin-spin product has no spin output.

The circle of the half-energy vector gives $q^2=(1/2-r)/(13/8-7r/4)$ for the positive deficit $q$ of the other tangent energy. Substitution gives $3q^2/(2-q)=1-c_n$. With $0<q\le1$ the only solution is $2/(n+1)$ and $C=c_n+c_{n+1}$. For $n=3$ this violates the spin lower bound, and $4\le n\le6$ supplies an indicated charge directly.

At $n\ge7$, $b=3/(n(n+2)-12)$ and $k=(7+30b)/16$. The point $(-U,l,\sqrt R)$ of SupportExtension §2 satisfies the three square equations
$$
 U^2-b l^2-kR=-U,\qquad 2bUl+dR=l,\qquad 2kU+2dl=1 .
$$
No branch choice for $d$ is missing. The interval $0<U\le1/(2k)$ reaches every $d\ge0$ by continuity, including zero at the endpoint. The claimed $N(U)$ increases there. In fact the derivative of $U(U+1)(3-\gamma U)$ for $\gamma=4b+2k\le4/3$ is at least $3+(10/3)U-4U^2$, positive on $[0,8/7]$. The denominator $2k+b-6bkU$ decreases to $2(k-b)>0$. Thus $N\le2368/343<8$ forces index three or four. The trace on the projected three-space is $-U+bU+1/2$ with radial eigenvalue one. Subtracting the radial direction reproduces the stated sum $S$ of actual tangent energies.

At index three, $N(3/16)<1<N(3/8)$ as claimed and $1/8<S<1/2$. At index four and $n=7$ the required $471359/101695$ exceeds the endpoint $13298624/3307949$. For $n\ge8$ the following factorization shortens the remaining sign test. Put $Z=(3-8b)(1-b)$ and multiply $N(U)-N_4$ at either test by
$$
 8Z^3(3+4b)(2k+b-6bkU).
$$
This is positive as a multiplier whenever the test is inside the interval. At the lower and upper tests $U=(9+186b)/(8Z)$ and $U=(2+25b)/Z$ the resulting expressions are respectively
$$
 \begin{aligned}
 &-\tfrac{25}{512}(2b+1)^3(11895240b^3+2444866b^2-518227b+19221),\\
 &81(2b+1)^3(1+255b-2664b^2-8932b^3).
 \end{aligned}
$$
The quadratic remaining after dropping the first cubic term decreases to $2581695/2312>0$ at $3/68$. In the second line $2664b+8932b^2\le155961/1156<255$. The lower test is at most $17/20$ and lies in the interval. An upper test beyond the endpoint needs no sign calculation. These strict bounds give $7/10<S<7/8$, which the tricritical pair sums miss. The script checks the two cleared polynomial identities, each of degree at most six, at seven rational arguments.

## 3. The two exceptional tables

The decisive additional input is the pointwise mode calculation in [Tricritical §1](Tricritical.md), which works for each unit vector of tricritical energy $3/2$. It uses self-fusion, zero weight one and the positive form. The equation $6(45/7+B+1)=2(45/7)B+4(66/7)$ gives $B=1$ without assuming ambient multiplicity one. The [single-commutator check](TriAudit.md) supplies a second derivation. Mere multiplication at weight two would leave this step unsupported.

For the split $p,f_1,f_2$ of charges $1/2,7/10,7/10$, off their span the only joint labels summing to two are
$$
 X_i=(1/2,3/2,0),\qquad Y_i=(1/16,3/2,7/16)
$$
in order $p,f_i,f_j$. For an $X_i$ unit vector the square is $2p+(30/7)f_i$. Orthogonal copies have zero product and produce a forbidden energy one for the Ising vector constructed from either copy. For a $Y_i$ unit vector the remainder after removing $(30/7)f_i$ is $p/4+5f_j/4+w$, $w\in X_j$. The first two terms have squared norm $9/16$, forcing $\|w\|^2=7/16$. In particular $X_j$ is a line. The product $X_iY_i$ vanishes because fusion would give total weight $1/2$ and the stress projections vanish. Testing the normalized sum of one unit vector of each type would average two distinct unit remainders to a unit vector. Thus $Y_i$ excludes $X_i$ and consequently $Y_j$.

When $Y_i$ occurs the quadratic map to the two possible $w$ values is constant on its sphere by continuity and evenness. In the oriented $X_j$ direction $x$ one obtains $xy=\sqrt7 y/4$ for every $y\in Y_i$ by invariance and fusion. Replacing $p,f_j$ by $e=(p+5f_j+\sqrt7x)/8$ and $g=p+f_j-e$ changes $Y_i$ into the half-energy space for $e$ of the first type. This again gives a line. The other branch is the line perpendicular to $e,g$ in $\langle p,f_j,x\rangle$. The trace there is $5/2$ for $L_e$, and the two branch lines annihilate each other by invariance. This proves exhaustion, including when the original labels included $Y_i$.

In the final stress equations let $r$ count the active branches and set $\lambda=P(1-P)$. Each active branch has $B_i=(2-P)/3$ and $D_i^2=7(2+\lambda)/135$. Hence $\lambda=14r/(135-7r)$. The two-active charges are $52/55,21/22$, and the one-active charges are $1/2,7/10$ with an optional $7/10$ added. The listed Ising vectors have positive overlaps. The matrix configuration would need charge two. Thus neither exceptional table contains a target locally.

**Shorter global argument at dimension four.** Assume the ambient inputs of [FewPieces](FewPieces.md) and failure of recognition. The four-dimensional table is a triple $T=\{p,u,v\}$ and a perpendicular tricritical piece $f_2$. Every member of $T$ has $f_2$-energy zero. Accordingly the parity of $f_2$ fixes each member, and by Tricritical this is the Ising sign of its distinguished center $e$. If $e$ lies outside $T$, the fixed-pair table gives overlap 32 in units of $1/1024$ with each member. The triple through $p,e$ differs from $T$. The distinct-peak overlap rule of [FourPeaks](../AxisMoments/FourPeaks.md) now gives overlap four between $e$ and $u$, a contradiction. Therefore $e\in T$. Since $p+f_1$ supports $e$, the difference $p+f_1-e$ is a stress. The ambient $3/2$ vector for $f_2$ has energy two for $e+f_2$. Positivity and the ceiling two put it in $A$, which has no such vector. This shorter proof also needs the **whole** support to have dimension four. The five-dimensional 4B case remains open globally.

## 4. Reviewing the 39,940 criterion

Use the mixed trace hypotheses of [SelectionPI](SelectionPI.md), the indicated Ising contractions in [BabyMoments](../AxisMoments/BabyMoments.md), and the ambient input of LargeAudit. Here $x$ is a nonzero real primary and $n(x)$ is the nullity of $L_{x^2}$ on the full weight-two space.

* The least support $s$ comes from the complementary stress to the unit projection of the kernel. If $t$ also supports $x$, its complementary idempotent lies in that kernel and multiplication by the projected unit fixes it. This gives $st=2s$. Thus $t-s$ is zero or a perpendicular stress. The charge count for all nonzero primaries in the two classified families follows since their least support needs at least two pieces and a strict enlargement costs at least $1/2$ more.
* For the wrong-partner exclusion, $H=\ker L_s\cap\ker L_e$ is closed because each factor is a zero-energy algebra. The proof requires no commutation of the two multiplication matrices. The complement to twice its projected unit supports both $s$ and $e$. The lost dimension is at most $1+2432$ by the tricritical parity rule and the Ising half-row moments after subtracting the $3/2$ line. Those two moments become $969/5,969/50$. Thus $h(h-1/10)$ excludes the only higher remaining option. The full kernel counts are $46851$ and $48621$ as claimed. The unique axis pair and triple refer to the full support in each case. In particular the primary unit locus consists of the specified points and circles. It can be empty.
* On removing the two lines $e,q$ of the Ising stress and its perpendicular partner of charge $b$, the shifted input $q'=q-(2b/47)(\omega-e)$ has squared norm $b/2-b^2/47$. Writing $t=2b/47$, one gets $(q'^2,q')=2(1-2t)\|q'\|^2$. The first three contractions on $X$, then the binomial differences for the sum stress through degree five, give exactly the rows $Z,Y,X$ and $w=z_4-7x_4$ of LargeAudit. My script reconstructs those data before each check.
* I reran [large_audit.py](large_audit.py) and checked the nonnegativity and elimination steps. For consecutive weights the cubic $g$ is nonnegative and the count at the largest weight is integral. Bounding $h g(h)$ by $l g(h)$ away from that weight and adding the correction there gives exactly the fourth-moment cap. In the quintics the coefficients of $h^5$ agree and $R_4=8Q_4-7P_4$ cancels the missing fourth moment. At $m=7$ the inequality $M<g(L)+g(l)<2g(L)$ makes the excluded slot $L$ occur once when present and removes $l$ in that case. Subtracting $R(L)$ is therefore valid even if negative. The largest finite upper bound is $34182134719/855855<39940$. Section 5 below already covers every $m\ge12$ at this cutoff, so the original five-moment test can stop after seven indices.

## 5. A continuous bound on the three rows

Keep the three rows with Ising energy $E=0,1/16,1/2$ in order. The remaining energy $h$ of $q$ lies in $[0,2-E]$ even if $b\ge1$. Define $P,Q,R$ by multiplying factors $r-h$ at the following roots, with repetitions as shown.
$$
\begin{array}{c|ccccc}
P&2&7/60&7/60&8/13&8/13\\
Q&31/16&1/18&1/18&11/24&11/24\\
R&3/2&0&-1322/585&7/60&7/60
\end{array}
$$
Each polynomial is nonnegative throughout its own interval. In $R$ the two factors at zero and the negative root have nonnegative product. The sums of roots give $R_4=8Q_4-7P_4$. Hence the total sum of the three polynomials divided by $P(0)$ uses just the moments in LargeAudit and bounds the number of joint zero states from above. Substituting $d=1-b$ gives
$$
 H(d)=\frac{196904953440+141204148699d+169328851086d^2+
 34868223270d^3+6077889675d^4+215601750d^5}{5080320}.
$$
The script verifies this polynomial identity of degree at most five at six points. For $-1/20\le d\le1/26$ its derivative is positive, since even the constant derivative term dominates the two potentially negative terms. Consequently $H(1/26)<39940$ covers $m\ge12$ under the original cutoff. Also
$$
 H(1/260)=5552625476010204349/142866726912000<38869 .
$$
This covers $m\ge39$ and the whole additional interval $1\le b<21/20$ in the following improvement.

## 6. Proposed improvement to 38,869

**Assume also the scalar identity (2) of [Seventh](../Tests/Traces/Seventh.md)**, reviewed in [SeventhReview](SeventhReview.md). Its specialization to a stress uses stationarity of its centered line. No maximum hypothesis is needed for this identity.

Suppose $n(x)\ge38869$. The least support $s$ must have charge less than $31/20$ because $G(449/20)=1061578333/27604<38869$. Split $s$ into two nonzero commuting pieces by the centered cubic. If neither piece is Ising, one must be tricritical and the other costs less than $17/20$. The wrong-partner argument in LargeAudit applies unchanged, since $G(17/20)=130013/66068<2$ forces a one-dimensional top on the other piece. Its bound is at most $2433+G(223/10)<38869$. The same exclusion works for a wrong Ising partner. Therefore apart from the two classified families there must be an Ising piece $e$ and an orthogonal piece $q$ with $4/5\le b<21/20$. Section 5 leaves just $m=5,\ldots,38$.

For $j=1$ take the stress $q+je$ of charge $c=b+j/2$. At $m=13$ use $j=0$ as well. Put $a=2-c/6$, $t=c/12$, $\nu=c(24-c)/48$ and
$$
 D_c(v)=(v-t)^6(v-t-7a/4).
$$
On the same rows with $e,q$ deleted, Seventh (2) reads
$$
 \sum D_c(h+jE)=-\tfrac{637}{54}\nu^3a-\tfrac{2513}{36}\nu^2a^3
 -\tfrac{301}{12}\nu a^5-D_c(a+t)+D_c(0)-D_c(2j).
$$
Indeed the primary trace includes the centered line of eigenvalue $a$. Remove that line, restore full energies zero and two, then delete the lines of $q$ and $e$ with energies $2$ and $2j$. The correction at zero matters when $j=1$.

For each index let the vector $\Phi(E,h)$ consist of the following scalar functions.

1. In each row separately take $1,h,h^2,h^3$, extended by zero elsewhere.
2. Take $h^4,h^5$ on all rows and $h^4$ with row factors $(1,0,-7)$.
3. Append $D_c(h+jE)$ for the indicated choices of $j$.

Their sums are all known. The certificate uses 16 interpolation nodes, or 17 at index thirteen. The [script](support_kernel.py) gives their absolute Kac numerators $k=|(m+1)i-mj'|$ by row, with $h=(k^2-1)/(4m(m+1))$. Solve for coefficients $\alpha$ by prescribing $\alpha\cdot\Phi$ to equal one at $(0,0)$ and zero at the other nodes. The script verifies exact solvability, then checks
$$
 \alpha\cdot\Phi(E,h)\ \ge\ \mathbf1_{(E,h)=(0,0)}
$$
for **every** rectangular Kac label satisfying the energy ceiling. This gives a certificate even for nonintegral nonnegative masses. The larger of the 34 finite bounds and the continuous bound occurs at index thirteen and equals
$$
 \frac{2784171454872561185272}{71630340256577531}
 \ =\ 38868.6057\ldots <38869 .
$$
This excludes every unclassified support at the proposed cutoff. Thus the remaining nullities are $46851$ on the perpendicular-pair lines and $48621$ on the 2A primary planes, with the converses and norms of LargeKernels.

Run the check with **python3 -B support_kernel.py** in this directory, keeping assertions enabled. Linear optimization suggested the interpolation nodes. The verification uses rational arithmetic and checks all inequalities directly. It certifies a sufficient cutoff only. No optimality or existence claim is intended.
