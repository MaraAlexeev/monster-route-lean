# Three interior energies force the Potts spectrum

*Classical proof proposal · 15 December 2026 · AI-generated draft for independent review*

## Abstract

Suppose a stress in a real multiplication algebra has only one direction of energy two. If there are exactly three distinct energies between zero and two, we determine all their values and multiplicities from four trace laws. The decisive constraint is arithmetic. The three energies are the roots of a cubic, and each root must account for a whole number of dimensions. The only surviving spectrum has charge $4/5$, with the energies of the three-state Potts model. We also determine which triples of energy spaces can have nonzero products. At a local maximum with four or more interior energies, the same calculation gives a strict upper bound on the dimension of the zero-energy space.

## The theorem

Assume the real positive multiplication table, dimension, unit and four ordered trace laws of [Two interior energies and the geometry of 496 axes, §§1–2](TwoEnergies.md). Write $j$ for the unit, $(j,j)=3$, and $\omega=2j$. We allow either orientation of a split. A stress is a nonzero $e$ with $e^2=2e$. Its charge is $c=2(e,e)$. Write $B_h$ for the eigenspace of multiplication by $e$ at energy $h$.

**Theorem.** Suppose $\dim B_2=1$ and exactly three distinct energies occur strictly between zero and two. Then $c=4/5$ and the entire spectrum is

| Energy | $0$ | $1/15$ | $2/5$ | $2/3$ | $2$ |
|---|---:|---:|---:|---:|---:|
| Dimension | 57,478 | 129,168 | 8,671 | 1,566 | 1 |

This is the Potts spectrum. The theorem identifies the numbers alone. It assumes neither a vertex algebra nor any symmetry of the multiplication table.

In particular, a positive local maximum of the full unit cubic with exactly three interior energies must have value $\sqrt{10}$. Indeed, for such a maximum $q$ with value $M$, constrained differentiation gives $q^2=Mq$. The stress $e=2q/M$ has charge $8/M^2$ and the constrained Hessian on $q^\perp$ is $3M(L_e-I)$. Thus the energy-two eigenspace is just the maximizing line. Conversely, the spectrum in the theorem makes that Hessian strictly negative at $e/\|e\|$.

## 1. The cubic recurrence

We use two earlier consequences of the trace laws. The first is the moment and endpoint calculation in [§3 of the companion paper](TwoEnergies.md). The second is the polynomial identity (2) of [The seventh trace and a lower bound from the table alone](../Tests/Traces/Seventh.md). The latter identity follows from its tensor identity (1) whenever the centered stress squares to a scalar multiple of itself under primary projection, which holds for every stress. The proof below needs no bound on the Hessian.

By the endpoint calculation all energies lie in $[0,2]$. The complementary stress $\omega-e$ is nonzero and has charge $24-c$. Write $k=\dim B_0$ and set
$$
 d(x)=x^2-55x+748,\qquad
 F(x)=\frac{(2x-1)(5x+22)(7x+68)}{2d(x)}.
$$
With three interior levels, both endpoint inequalities are strict. Thus
$$
 1<1+F(c),\qquad 1\le k<1+F(24-c).
$$
In particular $1/2<c<47/2$ and $k<96256$, since the numerator of $F$ is increasing and its positive denominator decreasing there and $1+F(47/2)=96256$. The calculation below allows the redundant endpoint $k=96256$.

Write $s_i$ for the sum of the $i$-th powers of the interior energies with multiplicities. The first six sums are
$$
\begin{aligned}
s_0&=196883-k,\\
s_1&=16407c-2,\\
s_2&=1271c^2+2310c-4,\\
s_3&=93c^3+465c^2+900c-8,\\
s_4&=(13c^4+120c^3+534c^2+864c)/2-16,\\
s_5&=(7c^5+100c^4+740c^3+2720c^2+3840c)/16-32.
\end{aligned}
$$
Let $H=(s_{i+j})_{0\le i,j\le2}$, $D=\det H$ and
$$
 (q_0,q_1,q_2)^t=-\operatorname{adj}(H)(s_3,s_4,s_5)^t .
$$
The Gram matrix $H$ is positive definite because no nonzero quadratic vanishes at three distinct points. Hence $D>0$. The monic cubic $P$ with these three roots is orthogonal to $1,h,h^2$ for the interior measure, so
$$
 P(h)=h^3+D^{-1}(q_2h^2+q_1h+q_0).
$$
Applying its recurrence twice yields
$$
 Ds_6=-q_0s_3-q_1s_4-q_2s_5,\qquad
 D^2s_7=-D(q_0s_4+q_1s_5)-q_2Ds_6 .
$$

## 2. The seventh identity determines the missing multiplicity

Put $t=c/12$, $a=2-2t$, $n=c(24-c)/48$ and
$$
 G(h)=(h-t)^7-\tfrac74a(h-t)^6=\sum_{i=0}^7 g_i h^i,\qquad
 R=-\tfrac{637}{54}n^3a-\tfrac{2513}{36}n^2a^3-\tfrac{301}{12}na^5.
$$
The primary multiplication by the centered stress $e-t\omega/2$ has eigenvalue $a$ on its own line and $h-t$ on the space perpendicular to both stresses. Thus the seventh identity says
$$
 \sum_{i=0}^7 g_i s_i+(k-1)g_0-\tfrac34a^7=R.
$$
The $k-1$ is essential because the complementary stress line has already been removed.

The following factorization explains why a calculation with two unknowns reduces to a single rational parameter. Write
$$
\begin{aligned}
 A(c)&=5c^4+80c^3+280c^2+88c+96,\\
 B(c)&=6(c-24)(150c^3-6127c^2+41314c+131256),\\
 J(c)&=c^3(c-24)^3(2c-1)(5c-142)(5c+22)^3(7c+68),\\
 L(c,k)&=2d(24-c)\big(k-1-F(24-c)\big).
\end{aligned}
$$
After the two recurrence substitutions, polynomial expansion gives
$$
 6144D^2\left(\sum_{i=0}^7g_i s_i+(k-1)g_0-\tfrac34a^7-R\right)
 =J(c)L(c,k)\big(A(c)k+B(c)\big).
$$
Here $J$ is nonzero in the allowed interval, $L$ is strictly negative by the endpoint inequality, and $A$ is positive. Consequently
$$
 k=K(c)=-B(c)/A(c).
$$
Substitution in the monic cubic gives
$$
 P(h)=h^3-\frac{c+6}{6}h^2+
 \frac{(261c^3+2968c^2+5788c+720)h-A(c)}{48(578c-7)} .
$$

## 3. Why the charge must be rational

Write $r_1,r_2,r_3$ for the roots of $P$ and $w_1,w_2,w_3$ for their positive integral multiplicities. Define
$$
 U=(r_j^i)_{0\le i\le2,\ 1\le j\le3},\qquad
 V=UU^t,\qquad \Delta=\det V=\operatorname{disc}(P).
$$
The entries of $V$ are the unweighted power sums of the three roots. They are computed by tracing powers of the companion matrix of $P$. With $k=K(c)$, the two rational functions
$$
 W_3(c)=\frac{D}{\Delta},\qquad
 W_2(c)=\frac{\operatorname{tr}(\operatorname{adj}(H)V)}{\Delta}
$$
are integers at the proposed charge. Indeed $H=U\operatorname{diag}(w_j)U^t$, so $W_3=w_1w_2w_3$ and $W_2=W_3\operatorname{tr}(H^{-1}V)=\sum_{i<j}w_iw_j$.

For any reduced rational function $f=N/Q$ with rational coefficients form the polynomial
$$
 \mathcal D_{f}(c,z)=\frac{N(c)Q(z)-Q(c)N(z)}{c-z}.
$$
The two resultants
$$
 R_i(c)=\operatorname{Res}_z\big(\mathcal D_{K}(c,z),\mathcal D_{W_i}(c,z)\big),\qquad i=2,3,
$$
satisfy the exact polynomial calculation
$$
 \gcd(R_2,R_3)\ \doteq\ A(c)^3(181c^2-4344c-11092),
$$
where $\doteq$ denotes equality up to a nonzero rational constant. The [companion script](../Calculations/Three/three_levels.py) obtains this gcd directly from the displayed matrices. Its quadratic factor is $181c(c-24)-11092$, strictly negative throughout the interval.

Now $A(c)k+B(c)=0$ is a nonzero polynomial equation with integer coefficients. If $c$ were irrational, it would have a distinct algebraic conjugate $z$. All denominators nonzero at $c$ remain nonzero at $z$. The three values $K,W_2,W_3$ are rational at $c$ and therefore unchanged at $z$. This forces both resultants to vanish at $c$, contradicting the gcd calculation. Hence $c$ is rational.

## 4. The finite calculation

For each prime $67\le p\le409$ reduce a primitive integral numerator and denominator for $c$ modulo $p$. They give a point of the projective line. A finite value $x$ requires $A(x)k+B(x)=0\pmod p$. No tested prime has a simultaneous zero of $A,B$ in its prime field, as checked by the script. The point at infinity requires the leading coefficient $5k+900$ to vanish. Thus the allowed residues of $k$ are
$$
 \{-180\}\ \cup\ \{-B(x)/A(x): x\in\mathbb F_p,\ A(x)\ne0\}.
$$
Filtering the integers from 1 through 96,256 leaves
$$
 1,\ 987,\ 7449,\ 11911,\ 40496,\ 57478,\ 57750,\ 63366,\ 83056,\ 96256.
$$
Taking all rational roots of the ten quartics $kA+B$ in $(1/2,47/2)$ gives the following list.

| $c$ | $k$ | $W_3$ |
|---:|---:|---:|
| $4/5$ | 57,478 | $1753944630048$ |
| $2$ | 11,911 | $39843897318002815488/2346325$ |
| $26/5$ | 987 | $12392424498519936/121$ |
| $12$ | 1 | $3537873642042996048/15625$ |

Only the first row has integral product. There $P=(h-1/15)(h-2/5)(h-2/3)$. The Vandermonde system on the first three moments gives the multiplicities in the theorem. The script also substitutes them into all six original moments and the seventh identity. $\square$

## 5. Which products can occur?

Put $f=\omega-e$. Remove the two lines spanned by $e,f$ and call the remaining spaces $U_0,U_1,U_2,U_3$ in increasing order of energy. Thus $Z=B_0=\mathbb R f\oplus U_0$ and $H=U_3=B_{2/3}$. For orthonormal bases let $W_{ijk}$ be the sum of $(xy,z)^2$ over triples of basis vectors in the indicated spaces, in that order.

**Proposition.** Up to permutation, the triples with $W_{ijk}>0$ are exactly
$$
 000,\ 011,\ 022,\ 033,\ 111,\ 112,\ 113,\ 123,\ 333 .
$$
In particular $H H\subseteq Z+\mathbb R e+H$, and the latter space is closed under multiplication. No nonidentity symmetry fixing $e,f$ and acting by one sign per space $U_i$ can exist.

*Proof.* Multiplication by a vector of $Z$ commutes with $L_e$ by the preliminary inequality of the companion paper. Hence a zero index forces the other two to agree. For each $i$, use a unit $y\in U_i$ in
$$
 \operatorname{tr}(L_e^p L_y L_e^q L_y),\qquad p,q\ge0,\quad p+q\le3.
$$
These values are fixed by the four trace laws and the repeated fifth identity. The two removed lines contribute explicitly since $ey=h_i y$ and $fy=(2-h_i)y$. Summing over an orthonormal basis of $U_i$ determines the moments of $W_{ijk}$ in $h_j,h_k$ through total degree three. The [numerical table and full equations](../Calculations/Three/Blocks.md) provide one solution by substitution.

For uniqueness, the difference of two solutions vanishes at index zero by the four diagonal moment equations there. For each positive first index, consider the remaining three-by-three matrix in the other two indices. All its pairings on $1,h,h^2$ vanish except possibly that of $h^2$ with itself. Its column space therefore lies on the line perpendicular to $1,h$, spanned by $w=(4,-9,5)$. Symmetry in all three indices makes the difference a multiple of $w^{\otimes3}$. The entries $133$ and $233$ would change with opposite signs. Both start at zero and must remain nonnegative. This proves uniqueness. Finally $000$ and $111$ force positive signs on the first two spaces. The triples $112$ and $113$ force the other two signs. $\square$

## 6. A strict bound when four or more levels occur

At a positive local maximum of the full unit cubic write $c=8/M^2$ for the charge of its stress, with $M$ now denoting the local value, and $k=\dim B_0$.

**Theorem.** If there are at least four strictly interior energies, then
$$
 k<K(c)=\frac{6(24-c)(150c^3-6127c^2+41314c+131256)}
 {5c^4+80c^3+280c^2+88c+96}.
$$
Thus $k\le57477$ at charge $4/5$, and $k\le11910$ at charge two. For three interior energies the corresponding inequality is an equality and the only spectrum is the Potts spectrum.

**Proof.** We have $1/2<c<26/5$ by the endpoint inequality and the earlier local bound of [The seventh trace and a lower bound from the table alone](../Tests/Traces/Seventh.md). The Hessian gives $0<h\le1$ for every interior energy. Write $\langle\cdot\rangle$ for summation over these energies with their multiplicities. Form the same $H,D,q_i$ and monic cubic $P$ as in §1. Positive definiteness still gives $D>0$. The cubic is orthogonal to $1,h,h^2$. It need no longer vanish at each level.

Set
$$
 \alpha=\frac72+\frac{7c}{24},\qquad \rho=\alpha+\frac{2q_2}{D}.
$$
The factorization of §2 now reads
$$
 6144D^2\langle(\rho-h)P(h)^2\rangle=J(c)L(c,k)\big(A(c)k+B(c)\big). \tag{1}
$$
Indeed, replace the two highest moments by the formal predictions of the cubic recurrence. This leaves the first six moments unchanged. The polynomial $(\rho-h)P^2$ sums to zero under the predicted moments, by the recurrence and orthogonality. Its leading two terms are $-h^7+\alpha h^6$, opposite to those of the seventh identity's polynomial $G$. Hence its actual sum equals the predicted sum of $G$ minus the actual sum of $G$, giving (1).

It remains to prove $\rho>1$. Use the Gram matrix
$$
 N_{ij}=\langle (1-h)b_i(h)b_j(h)\rangle,\qquad
 (b_0,b_1,b_2)=\left(1,h,h^3+\frac{1-\alpha}{2}h^2\right).
$$
It is positive semidefinite. Only $N_{22}$ has degree above five in $h$. Its top two terms are again $-h^7+\alpha h^6$, so the seventh identity evaluates this entry without knowing the sixth moment.

Put
$$
\begin{aligned}
 U&=5c^7+288c^6-1606c^5-98400c^4+249368c^3\\
  &\qquad+3612576c^2+1105536c+1248768,\\
 V&=155c^4+5696c^3+30172c^2+13660c+4848,\\
 W&=155c^4+1577c^3-107234c^2+682300c-15408.
\end{aligned}
$$
Expanding the determinants gives the cancellation
$$
\begin{aligned}
 48UD(\rho-1)-36864V\det N
 &=c^2(60-c)(24-c)^2(12-c)(2c-1)\\
 &\qquad\cdot(142-5c)(5c+22)^2(7c+68)W .
\end{aligned}
$$
All three polynomials are positive. For $U$ use $3612576>1606(26/5)^3+98400(26/5)^2$. For $W$ use $682300-107234(26/5)>2\cdot15408$ and $c>1/2$. Thus $\rho>1$.

At least four distinct points make $\langle(\rho-h)P^2\rangle$ strictly positive. Since $J>0$, $L<0$, $A>0$, equation (1) gives $k<-B/A$ as claimed. $\square$

The [exact check](../Calculations/Three/four_or_more.py) runs alongside [the original computation](../Calculations/Three/three_levels.py) with Python and SymPy. It verifies both polynomial cancellations, including (1) with a free sixth moment. The bound alone cannot exclude four or more levels. For example, the second charge-two control in [the mixed-moment calculation](../AxisMoments/MixedMaximum.md) has 11,150 transverse zero directions. Including the complementary stress gives $k=11151$, which satisfies the bound.

## Verification and scope

The [symbolic script](../Calculations/Three/three_levels.py) uses Python 3 and SymPy. An [independent verification](../Calculations/Three/README.md) uses rational interpolation, integer divisibility and just four primes for the rationality step. Neither calculation assumes that the charge is rational.

The result classifies this spectrum whenever it occurs. Since all three energies are below one, the Hessian permits a strict local maximum here. The [sequel](PottsFromTraces.md) uses the products inside the space of energy $2/3$ to construct axes with a larger cubic value. Thus no **global** maximum has exactly three interior energies.
