# Research audit of SmallSupport and FourStates

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

15 December 2026. Classical argument only. This is a local check of the two proposals under the positive real form and the unitary minimal-model list and fusion rules used in the cited project notes.

**Verdict.** I found no gap in the local three-state bound or in the four-state list at charge two. The last case has a shorter proof using the two remaining tangent energies at just one stationary point. The global claims use the earlier project arguments as stated. This audit checks their input conditions and does not independently certify those arguments. The existence of the assumed support is still open.

## A shorter finish for FourStates §3

Keep the notation there. If $d=0$, then $t=-8/7$ gives $N=2368/343$, strictly between $91/27$ and $8$. This also covers the missing $x$.

For $d>0$ use **only the negative root** $-8/7<t<0$. Since $N$ decreases from $2368/343$ to zero, the new stress has index $n=3$ or $4$. On $\langle y,x,z\rangle$, the projected multiplication by the new unit vector, divided by $T\lambda$, has matrix

$$
 M=\begin{pmatrix}
 t&0&-b\sqrt R\\
 0&0&d\sqrt R\\
 -b\sqrt R&d\sqrt R&1/2
 \end{pmatrix}.
$$

The last diagonal entry is $-bt+d l=1/2$. The radial eigenvalue is one. On the two remaining directions the trace is $t-1/2<0$ and the determinant is $-td^2R>0$. Both eigenvalues are negative. These are genuine tangent directions since the four-space is closed and multiplication on a tangent vector has zero $a$-component. Thus if $r_n=6/[n(n+1)]$, their new stress energies are each strictly below $1-r_n$ and their sum is

$$
 S=2(1-r_n)+2r_n(t-1/2).
$$

* For $n=3$, $N(t)=1<N(-1/4)=473/448$, whence $S=1/2+t>1/4$. Below $1/2$ the largest energy is $1/16$.
* For $n=4$, $N(-2/3)=664/189>91/27>N(-3/5)=2691/875$. Thus $7/10<S=11/10+3t/5<37/50$. The allowed energies below $7/10$ are $0,3/80,1/10,7/16,3/5$. Their pair sums miss the whole interval $(7/10,7/8)$.

This dispenses with the other root, fine isolating intervals, and any comparison to indices nine and ten in this case. The original other-root check also passes.

## Support, positivity and membership

* Under the dimension assumption $C>0$, since $C=0$ would give $a=0$ and $A=0$. If the state count is complex, $a$ is real and the complex energy-two space is the complexification of the real one.
* For $q=\omega-a$ and $v\in A$, $qv=0$ and $(q,v)=(qa,v)/2=0$. Hence $v$ is a $q$-highest vector of energy zero, and $\|L^q_{-1}v\|^2=0$. The commutator with $L^q_0$ gives closure of $A$. This works at every $C$ in the question. For any stress $p\in A$, $a-p$ belongs to $A$, has charge $C-c$ and annihilates $p$. The same argument with $p$ shows $A\cap\ker L^p_0$ is closed. It equals $A\cap\ker(L^{a-p}_0-2)$. The split of $f=a-p$ in §3 stays inside this intersection. Its Ising case gives a state annihilated by $p$ with commuting Virasoro action. In its other case the residual charge is exactly $3/2-7/10=4/5$.
* On the unit sphere of $D$, stationarity gives $y^2=(4/C)a+Ty$ since $(a,y^2)=2$. A stress $p$ in $A$ satisfies $(p,a)=c/2$, giving precisely the displayed $\alpha^2$ and $\alpha T$. The ratio $(2-4c/C)/\alpha$ is strictly decreasing on $(0,C/2]$. This proves minimality, including at $T=0$. For a tangent eigenvector the second derivative is $6\lambda-3T$ and the two-point mean is $-(T+9\lambda)/8$. These give exactly $6c/C-2\le h\le1$. All such eigenvectors are highest by the vacuum pairing, grading and $V_1=0$.
* In the positive Kac representatives $k=(m+1)i-mj$, $1\le j\le i<m$, the bound $h\le1$ is $k\le2m+1$. The last two integers are impossible by reduction modulo $m$ and the index ranges. The pair $(m-1,m-2)$ gives $2m-1$. Hence $m\le9$ follows with equality allowed. The case $C=2,T=0$ has $uv=2(u,v)a$ on $D$ by polarization. For either occurrence of the matrix alternative, the orthonormal triple consisting of $a$ and the two specified directions corresponds to $I,\operatorname{diag}(1,-1),E_{12}+E_{21}$ in that order. The diagonal projection $e$ and unit off-diagonal state $x$ give $ex=x$, $e(x^2)=4e$, $\|x^2\|^2=4>8/3$, exactly the input of OneToTwentyFour.
* For the ambient cubic the unit vector $p/\|p\|$ has value $\sqrt{8/c}$. The full maximizer therefore has charge at most $14/15<39/40$. SignedSpectra applies to that **full maximizer**. It and PottsRotations give the stated first-axis conclusion conditionally. In FourStates, TwoCharges accepts either displayed charge without a maximum hypothesis.

## Products and circle arithmetic

The complete Kac lists restricted to $3c-2\le h\le1$ agree with the table. With $b=1$, the two test points are maxima because their mean is the maximum. The strictly negative tangent spectra at all three maxima apply at the same charge. A direction orthogonal to their two-plane exists when $\dim D\ge3$. Pairing its square with their zero sum excludes this case.

For $m=4$, $7/16$ is the label $(2,1)$ and its square allows only $(1,1)$ and $(3,1)$ of weights $0,3/2$. On ambient weight two the only possible proper descendant is $p$ from the vacuum. Thus the square has no component in the tangent space then allowed. In the one-energy cases stationarity in that entire eigenspace gives the required projection. For $m=3$, the rules $\psi^2=1$, $\psi\sigma=\sigma$, $\sigma^2=1+\psi$ are fusion rules, so the vacuum family includes the descendant $p$. Since the zero space is $\mathbb R f$, this gives $XX\subseteq\langle a,y\rangle$, $XY\subseteq Y$, and $YY\subseteq\langle a,y\rangle+X$. The restriction to $A$ is legitimate by closure. Invariance and $yx=0$ give $xx'=2(x,x')a$ on $X$. When $X$ is one-dimensional, choosing an eigenvector of its self-adjoint action on $Y$ is precisely what closes the four-space.

For the circle calculation the projected multiplication divided by $T$ is
$$
 \begin{pmatrix}u&-bv\\-bv&-bu+dv\end{pmatrix}.
$$
The radial and transverse eigenvalues are $(1+b)u-b/u$ and $(1+b)u$. On the negative root the transverse energy is below one. Substitution gives the stated square of its deficit. In fact for **every** candidate $n>m$ the deficit squared is a rational nonsquare. The entries below are in increasing order of $n$ starting at $m+1$. The last column brackets the other squared value after $n=m$ is forced.

| $(m,b)$ | Deficit squares for $n>m$ | Other squared value and bracketing indices |
|---|---|---|
| $(4,7/16)$ | $29/104,673/2548$ | $207/11648$ between 12 and 13 |
| $(4,1/6)$ | $37/325,61/637,223/2548,1/12,79/975,241/3025,124/1573,172/2197$ | $16/39$ between 5 and 6 |
| $(7,2/3)$ | $433/7440$ | $8/465$ between 13 and 14 |
| $(8,5/6)$ | none | $16/351$ between 10 and 11 |

I checked the lists independently with the full rectangular Kac ranges and rational arithmetic, and ran the supplied four_states.py with assertions enabled. These calculations verify the finite steps, with the proof relying on the stated VOA inputs.

---

## Further proposal for review, separate from the audit

The same local list appears to extend to **four states with any $C\le2$, except possibly $C=19/10$**. At that exception one can instead have an orthogonal split into charges $1/2,7/10,7/10$. The [4B calculation](../WeightTwo/double-top/Local.md) explains why this split deserves separate treatment. Here are details of the proposed strengthening so it can be checked independently. It is unnecessary for either audited implication.

Assume $C<2$. Keep $m$ for the index of the smallest stress, $c_j=1-6/[j(j+1)]$, and now put
$$
 r=1-2c_m/C,\qquad T^2=32r^2/[C(1-r^2)].
$$
When $T=0$, polarization gives $h=1$ on the tangent space for a stress of charge $C/2<1$, impossible. Thus $r>0$. Here $T_j$ means the positive critical value corresponding to $c_j<C/2$. The original table remains a superset of the possible energies, and now $b=((1-h)/r-1)/2$ is **larger** than its tabulated value. This excludes the old $b=1$ rows. As before $m=5,6$ suffice immediately.

### Non-Ising minimum

For $m=4,7,8$ all tangent eigenvalues are negative. Exclude $b=1$ by the zero-sum argument and choose a closed circle as in FourStates. For its negative stationary root $u=-s$, let $n$ and $h'$ be the new index and tangent energy in the plane, and $\rho=1-2c_n/C$. The circle calculation yields
$$
 \frac{h'(2-h')}{c_n(C-c_n)}
 =\frac{h(2-h)}{c_m(C-c_m)},\qquad h'<1.
$$
Indeed $1-h'=\rho+(1-h+r)s\sqrt{(1-\rho^2)/(1-r^2)}$. Squaring and substituting the stationary equation gives the ratio. For $n>m$ one has $h'>h$ and
$$
 \frac{T_n^2}{T_m^2}
 =\frac{(C-2c_n)^2c_m(C-c_m)}{(C-2c_m)^2c_n(C-c_n)}
 \ge \frac{4b^3}{1+3b}.
$$
The middle expression increases in $C\ge 2c_n$ by logarithmic differentiation. The lower bound increases in $b$. Evaluating at $C=2$ thus bounds $n$ by $6,12,8,8$ for the four rows of the audit table in order.

The ratio test is small enough to reproduce directly. For each $m<n$ up to its bound and each Kac energy $h<h'<1$ put $H=h(2-h)$ and $H'=h'(2-h')$. Solve
$$
 C=\frac{c_m^2H'-c_n^2H}{c_m H'-c_nH}
$$
(discard zero denominator), retaining $2c_n<C\le2$ and $b<1$. This leaves just
$$
 (m,h,n,h',C)=(4,7/16,6,10/21,5914/3145),
 (4,3/5,8,65/96,35143/18826),
 (4,3/5,9,17/24,58303/29530),
 (4,3/5,12,55/78,5723/2930).
$$
The lower bound on $T_n^2/T_m^2$ leaves only $n=9$. There $s^2=26257/242811$ from the formula for $1-h'$. The other root has squared coordinate
$$
 u^2=\frac{b^2(1-s^2)}{b^2(1-s^2)+(1+2b)^2s^2}=316771/2382363.
$$
Writing $L=((1+b)u^2-b)^2/u^2$, the squared charge parameter $Lr^2/(1-r^2+Lr^2)=6890343381/11317456768981$ gives a charge strictly between $c_{12}$ and $c_{13}$. This is impossible.

Thus $n=m$. At $h=7/16$, fusion gives $d=0$, which would require $4b^3/(1+3b)=1$, impossible for $0<b<1$. In the remaining cases the other stationary line has squared ratio $L=(2b-1)^2(1+b)/2<1$. For $m=7,8$, $b>1/2$ makes the positive-value orientation have $u<0$, so again its tangent energy is below one. The same ratio test applies with the new lower bound $L$ at the tabulated $b$. The index bounds become $13,10$, respectively. Neither range admits any candidate in the displayed formula for $C$.

For $m=4,h=3/5$, write $D=2/5$. The other line gives a stress of charge $c''=C(1-\rho'')/2>7/10$ with
$$
 \rho''=|D-2r|\sqrt{(D+r)/(4r-3D^2r+D^3)} .
$$
If $r\le1/5$, then $C/2\le7/8$. Otherwise the square root is at least $5/8$ for $r\le3/10$, so $\rho''\ge5(r-1/5)/4$ and again $c''\le7/8$. The only possible charges are $4/5,6/7$.

### Ising minimum

If the zero space has dimension at least two, split the remaining charge $C-1/2<3/2$. Apart from a perpendicular Ising pair the only possible split is $7/10+7/10$, giving precisely the stated exception. Otherwise use $X,Y$ from FourStates. If $\dim X\ge2$ choose orthonormal $x,x'$ there. Fusion gives $xx'=0$ since both the $a$ and $y$ projections vanish. The closed $y,x$ circle has $d=0$, $b>0$, and the negative stationary point satisfies $s^2=b/(1+3b)$ and $T'=2bsT$. Multiplication by that point on $x'$ has eigenvalue $bsT=T'/2$, giving forbidden energy one for the new stress. The same argument applies to $Y$ when $X=0$, since then $YY\subseteq\langle a,y\rangle$.

This leaves $\dim X=1$ and $Y\ne0$. Let $n$ denote the index of the stress from the negative stationary root in the $y,x$ circle. This closed circle with $h=1/2$ and $d=0$ already forces
$$
 C=2-12/[n(n+2)].
$$
Indeed the same negative stationary point gives $q=1-h'>0$ with $q^2=(1/2-r)/(13/8-7r/4)$ and $\rho=(1/2-r)q$. Hence $1-c_n=3q^2/(2-q)$, so $q=2/(n+1)$ and the formula follows. The complementary charge is $c_{n+1}$. For $n=3$ the bound $h_Y\ge3/C-2$ fails. For $4\le n\le6$ one of the two charges suffices.

Suppose $n\ge7$. Put $u=n(n+2)-12\ge51$. The centered cubic on the closed $y,x,z$ space with $z$ chosen as in FourStates is now
$$
 U_1^3-3bU_1U_2^2-3kU_1U_3^2+3dU_2U_3^2,\qquad
 b=3/u,\quad k=(7u+90)/(16u),\quad d\ge0
$$
in units of $T$. For a positive stationary point proportional to $(-U,l,\sqrt R)$ with unnormalized radial eigenvalue one, solve
$$
 \eta=\frac{l^2}{R}=\frac{1-2kU}{2-4bU},\quad
 R=\frac{U(U+1)}{k+b\eta},\quad
 d=\frac{(1-2bU)l}{R}.
$$
Taking $l\ge0$, the last expression varies continuously from infinity to zero on $0<U\le1/(2k)$. This supplies the point for every $d$. Its inverse squared normalized value is
$$
 N(U)=U^2+\frac{U(U+1)(3-(4b+2k)U)}{2k+b-6bkU}.
$$
It increases on this interval. The denominator is positive and decreasing, and the numerator of the fraction increases since $4b+2k\le4/3$, $U\le8/7$. Its endpoint value $U^2+U(U+1)/k$ is at most $2368/343<8$. Thus the new index $j$ is three or four, since the ratio $T_5^2/T_3^2$ is at most $1/8$. With $p=1-2c_j/C$ one must have
$$
 N(U)=\frac{1/p^2-1}{1/r^2-1},\qquad S=2-3p-2p(1-b)U.
$$
Here $S$ is the sum of the two tangent energies by the trace of the projected multiplication, whose diagonal before restoring the stress is $(-U,bU,1/2)$.

The bounds are $1/8<S<1/2$ for $j=3$ and $7/10<S<7/8$ for $j=4$. Neither interval contains a pair sum from its Kac list, even without any individual upper bound beyond positivity. For $n=7,j=4$ the required norm $471359/101695$ already exceeds the endpoint $13298624/3307949$. To verify the other bounds, solve $S$ at each claimed endpoint for $U=a/b_0$. Below, letters a and b denote this numerator and denominator only. Evaluate the sign of $N(U)$ minus the required norm after clearing denominators. At the lower endpoint of $S$ the sign should be positive and at the upper negative. If the test $U$ lies above $1/(2k)$ for a lower endpoint the inequality is automatic. The upper-end tests are always inside the interval. For $j=3$ the tested $U$ is at most $9/48$, and for $j=4$ it is at most $17/20$ by substituting $u=68$ into the decreasing ratio. Both bounds are below $1/(2k)$. The cleared polynomials have degree at most 12. Their first thirteen forward differences, including order zero, have the stated weak signs with strict constant term. This proves the signs for every subsequent integer by Newton expansion.

```python
def test(u, i):
    if i < 2:
        num, den = 1, 1
        a, b = ((3*(u+30), 8*(u-3)), (9, u-3))[i]
    else:
        num = u*u*(100*(u+6)**2-9*(u-8)**2)
        den = 9*(u-8)**2*(4*(u+6)**2-u*u)
        a, b = (((4*u+150)*u, 6*(u-8)*(u-3)),
                (3*(u+62)*u, 8*(u-8)*(u-3)))[i-2]
    return ((a*a*den-b*b*num)*(u*(7*u+114)*b-9*(7*u+90)*a)
            +a*(a+b)*den*u*(24*u*b-(7*u+186)*a))

for i in range(4):
    start = 51 if i < 2 else 68
    row = [test(u,i) for u in range(start,start+13)]
    assert (-1)**i * row[0] > 0
    while row:
        assert (-1)**i * row[0] >= 0
        row = [b-a for a,b in zip(row,row[1:])]
```

This is a proposed extension for independent review. It leaves the exceptional charge and the existence of any such support open.
