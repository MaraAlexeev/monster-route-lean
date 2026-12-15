# Independent review of the cubic threshold

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research mathematical review, 15 December 2026. I checked [TriAudit](TriAudit.md) against the one-peak version of [PeakPairs](PeakPairs.md), the equations of [MarkedCheck](MarkedCheck.md), and the cited local VOA arguments. The strict $2/\sqrt3$ implication passes, conditional on those inputs. There is a shorter way through $n=8,9$ and **the same inputs also rule out equality at $n=10$**. Thus a sufficient test is
$$
                   |b(x)|>\frac{23}{9\sqrt5}
                   \qquad (\|x\|=1).
$$
The right hand side is the value at $n=11$. The first unproved existence step after a given real $7/10$ stress is to force a large enough cubic value. Nothing here forces that value, or the initial stress.

## Check of the new deductions

I use the hypotheses of [Tricritical](Tricritical.md) and the more detailed notation in TriAudit §§3–5. In particular $B>0$ is the maximum of the odd cubic, $T_y y=B y$, and $q$ denotes a transverse label. I take the earlier trace, commutator, fusion and recognition results as inputs, without claiming an independent proof of all their source theorems.

* In the short commutator proof of the initial norm, $x_3Dx$ has weight one and $[x_3,x_0]=3u_2-(3/2)u_2$. Consequently the two terms paired with $z$ each equal $3A$. This gives the stated energy moment. The grade-four Gram solve gives $66/7$ and hence $\|x^2-30p/7\|^2=1$ for the initial unit $3/2$ vector. The equality argument for $e$ and the extraction of the peak agree with the cited one-peak construction.
* For $a=e+p+r$, its energy-two subspace in weight two is the kernel of $(\omega-a)_1$. On that kernel the complementary translation vanishes by unitarity, so its products stay in the kernel. Thus $a c_s=2 c_s$. Since $ef=0$, one obtains $(p+r)f=2f$, which gives $R^2=2R$, $Rf=0$ and the charge difference used in the draft. This also explains why subtracting $f$ is legitimate without initially assuming it commutes with either summand separately.
* Both roots are needed for the short proof below. To check the second formula algebraically, replace $(n,L,q)$ in the first formula by $(-n-1,-L,-q-1)$. This preserves $B,D,z$, exchanges the two roots and yields index $j=n-1$ and Kac number $|j-q|$. The first root gives $j=n+1$. No simultaneous decomposition for the two residual Virasoro algebras is required.
* On a highest vector the Kac number is $|(j+1)r-js|$. Its parity is that of $r$ if $j$ is even and of $s$ otherwise. The reflection of labels preserves this parity and the fusion rule makes $(-1)^{|(j+1)r-js|-1}$ multiplicative. The signs in $K$ are independent since the first Ising sign is trivial on $X$ and the other is negative on its nonempty complementary block there. Both fix $R$. Under failure of recognition, the rank-three obstruction forces the residual sign into $K$. Hence $q\equiv n\bmod 2$ as claimed.
* The polarized coefficient in §5 for the unnormalized $s'_j=t_jv+y$ simplifies to
  $$
  \mu t_j+\frac9{14}(z_a+z_b+z_c)
     =\frac{3}{2L}(a+b+c-j+1).
  $$
  Thus the exceptional sum really must be retained. The modes of $s'_j$ commute with those of $R_j$ by vanishing energy, translation and positive Virasoro modes. The positive modes vanish by grading and orthogonality. Consequently the pairing tests the stated fusion channel, even if a particular image $s'_j i_1$ vanishes.
* I reran the [exact fifth-trace elimination](marked_check.py) and recomputed the moments by shifting the five traces, with the line $y$ subtracted before shifting. They agree in both rows of §4. A separate finite check using all representatives $1\le r<j$, $1\le s\le j$ of each Kac number gives exactly the four unequal pairs in §5 after both filters. At $n=9,a=-7$ I get $K_z/B=18130/24453$. Thus the original contradiction also works.

## The top transverse label is impossible

This argument applies for $n\ge8$ under the same parity, support and row hypotheses. Write $z_a=(7a-3n+2)/(3L)$ and denote the two residual stresses by $R_j$ with $j=n-1,n+1$.

Suppose $a=n$ occurs and choose a unit transverse eigenvector $w$ there. Both residual energies on $w$ vanish. For each $j$, $u_j=s'_j w=c(s'_j,w)$ is consequently in the energy-zero subspace of $R_j$. Its multiplication commutes with $(R_j)_1$. For eigenvectors $i_b,i_c$ with distinct labels and nonzero $(i_c,T_w i_b)$, the pairing $(u_j,i_b i_c)$ must therefore vanish unless the residual energies agree. Equal energies require $b+c=2j$. Otherwise the displayed coefficient forces $b+c=j-1-n$.

The two possible sum sets are $\{2n+2,0\}$ and $\{2n-2,-2\}$. They are disjoint. Thus every unequal pair contributes zero and the transverse sum $L_z=[(s-t)^2]_z$ must be zero. But $z=B/2$, so [MarkedCheck, (1)](MarkedCheck.md#six-equations-on-every-transverse-row) gives
$$
 L_z=2(7/3)^2-2(1+B^2/4)^2>0
$$
already from $B^2\le3$. Hence $N_n=0$.

This alone completes the strict test in the draft. Substituting $N_n=0$ in the two interpolation identities gives $N_{-6}=-64/5$ at $n=8$ and $N_{-5}=-7/3-14N_{-7}/3$ at $n=9$. Each is negative. No fusion table for the row $-7$ or reduction modulo a prime is necessary.

## Equality at the original threshold

For $n=10$ one has $B^2=4/3$, $D=24$ and
$$
 z_a=B(a-4)/12,\qquad h_a=\frac1{15}+\frac{(a-4)(a-2)}{144}.
$$
Here $h_a$ denotes the $r$-energy $h_{z_a}$ of MarkedCheck. The bound $-B\le z\le B/2$, the parity, nonnegativity of the first $f$-energy and the top-label argument leave
$$
                -8,-6,-4,-2,2,4,6,8 .
$$
The moments of the label through degree five are
$$
              (1937,7736,40112,213248,1320512,8585216).
$$
Put $k=N_{-8}$ and $m=N_8$. Interpolating on the six inner nodes gives
$$
 4N_{-6}=3m-501-21k,\quad
 4N_{-2}=21m-3259-35k,\quad
 4N_2=6909-35m+21k.
$$
For example, for a given inner node $a$, multiply the five factors $q-d$ for the other inner nodes $d$ and divide by their product evaluated at $a$. Sum by the displayed moments and subtract the values at the endpoints weighted by $k,m$. Nonnegativity gives $m\ge167+7k$, hence
$$
                   N_{-2}\ge62+28k,\qquad N_2\le266-56k.
$$

Use $X_{abc}$ for the symmetric sums of squares of MarkedCheck with **label** subscripts. For a polynomial $P$ in the two labels put
$$
  \mathcal S_a(P)=\sum_{b,c} X_{abc}P(b,c).
$$
These sums use ordered pairs and are left unnormalized, so zero-dimensional rows cause no division.

### Row $-2$

For either $j=9,11$ the Kac number at this row is $j+2$, represented by $(2,1)$. Fusion by $(2,1)$ changes $r$ by one in either direction and keeps $s$ fixed, subject to truncation. Thus a nonzero triple requires $j-c=|j-b\pm(j+1)|$ or the exceptional sum $b+c=j+1$. Equivalently, the necessary options are $|b-c|=j+1$ or $b+c\in\{j-1,j+1\}$. A difference at least ten forces $b+c\le6$ since $b,c\le8$, and the two required differences cannot coincide. Hence both filters together give $b+c=10$. Only the unordered pairs $(2,8)$ and $(4,6)$ survive.

Here $z_{-2}=-B/2$. The first and fourth equations of MarkedCheck give
$$
 \mathcal S_{-2}(1)=86N_{-2},\qquad
 \mathcal S_{-2}((b-c)^2)=108(98/9)N_{-2}=1176N_{-2}.
$$
Subtracting four times the first equation from the second gives $64X_{-2,2,8}=832N_{-2}$, or $X_{-2,2,8}=13N_{-2}$.

### Row $2$

On even labels the polynomial
$$
              P=(b-c)^2(b+c-8)(b+c-10)
$$
is nonnegative. The differences of $z$ and $h$ are $B(b-c)/12$ and $(b-c)(b+c-6)/144$. Thus at $z=z_2$ the last three equations of MarkedCheck yield
$$
 \mathcal S_2(P)=N_2(20736J_z-10368 K_z/B+864L_z)
                =\frac{104000}{27}N_2 ,
$$
using $(J_z,K_z/B,L_z)=(112/243,332/243,7138/729)$. Keeping just the two orderings of $(-2,8)$ gives
$$
 \frac{104000}{27}N_2\ \ge\ 2\cdot800\cdot13N_{-2},
 \qquad\text{so}\qquad 5N_2\ge27N_{-2}.
$$
This contradicts $5\cdot266<27\cdot62$. No integrality condition on the multiplicities is needed here.

## Scope

The formula $B^2=32/27+392/[27(n-3)(n+4)]$ is decreasing for $n>3$ and gives $529/405$ at $n=11$. The new threshold is above the double-root value $\sqrt{32/27}$, so the two positive roots used throughout are available. Thus the improved strict bound leaves only $4\le n\le10$. The cases $4$ through $7$ are those handled by [BabyMoments](../AxisMoments/BabyMoments.md) and [FourPeaks](../AxisMoments/FourPeaks.md). Equality at the new threshold, $n=11$, is **unresolved here**. For example, the six scalar moments alone with $N_{11}=0$ allow multiplicities $(0,12,77,30,588,918,168,144)$ at $(-7,-5,-3,1,3,5,7,9)$. This is only a moment check.
