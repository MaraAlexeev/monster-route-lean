# A gap below the Potts value

[Two commuting energies](MixedMaximum.md) · [From one maximum to a symmetry](TriangleToMoonshine.md#two-useful-limits) · [Exact check](signed_spectra.py) · [Positive relations](signed_spectra.json)

**Proposed classical result for human review.** The cubic measures how strongly a unit vector multiplies in its own direction. A sufficiently large local maximum forces a symmetry. The new point is that nine consecutive alternatives just below the Potts value can be ruled out together.

The argument counts the same states in two ways. First count the states with alternating signs on the Virasoro labels. After modular inversion the signs disappear and the labels are permuted. A given multiplicity can then contribute at two very different grades. Requiring both counts to be consistent forces a positive sum of multiplicities, including the vacuum, to be zero.

## Statement

Let $V$ be a strongly rational holomorphic VOA of CFT type and central charge 24 with $V_1=0$. Assume a compact real form with positive invariant form, normalized by the vacuum. On the real unit sphere of $V_2$ put $Q(u)=(u^2,u)$ with $xy=x_{(1)}y$.

**If a local maximum has value $M>\sqrt{320/39}$, then $M=4$ or $M=\sqrt{10}$.** The first gives an Ising vector. At the second, the [Potts argument](TriangleToMoonshine.md#two-useful-limits) gives a symmetry of order three.

In fact the following nine charges are impossible for a real stress tensor $e$ whose energy operator on $V_2\cap e^\perp$ has spectrum at most one.

$$
c_m=1-\frac{6}{m(m+1)},\qquad 6\le m\le14 .
$$

To see the implication, take $e=2u/M$ at a positive local maximum. The first and second variations give $e^2=2e$, $c=2(e,e)=8/M^2$ and the required [energy bound](MixedMaximum.md#a-degree-seven-test). Above the stated threshold $c<39/40=c_{15}$. The [unitary list](TriangleAlgebra.md#1-from-critical-values-to-small-central-charges) starts at $m=3$. At $m=4$, charge $7/10$, the first six ordinary moments force a state of energy $3/2$ as checked in [the earlier calculation](triangle_potts.py). The two remaining indices are $3,5$.

**What is still missing.** We have no proof that a maximum exceeds this threshold, approximately $2.864$. In particular this calculation leaves the entire range $c\ge1$ untouched. The later [reconstruction](PottsRotations.md) obtains Moonshine from one Potts maximum alone. The [two-charge argument](TwoCharges.md) also allows certain saddles.

## The two counts

Let $d=m(m+1)$ and $a=c_m/24$. Under the Virasoro action of $e$, use the [minimal-model labels](https://arxiv.org/pdf/1311.2829#page=4)

$$
1\le s\le r<m,\qquad k=(m+1)r-ms,\qquad h_k=\frac{k^2-1}{4d}.
$$

The convention for $m$ here is two larger than the index in that reference. Write $\chi_k$ for the irreducible character, with leading power $q^{h_k-a}$. Define $x_{n,k}$ to be the number of highest vectors of label $k$ in ambient grade $n$. These counts **include descendants for the complementary action**. Positivity allows orthogonal splitting into highest-weight copies grade by grade. The complementary stress $\omega-e$ has nonnegative energy, so $x_{n,k}=0$ if $n<h_k$.

We have $x_{0,1}=1$, no other grade-zero tops and no grade-one tops. At grade two $x_{2,k}=0$ for $h_k>1$ by hypothesis. The single excluded stress direction $e$ is a descendant of the vacuum. Every vector at grade two perpendicular to it is highest for $e$.

With $q_w=\exp(2\pi i w)$ set

$$
b_k(w)=\sum_n x_{n,k}\,q_w^{n-h_k-1+a},
\qquad Z(z,w)=\sum_k\chi_k(z)b_k(w).
$$

The complementary exponent and intrinsic exponent add to $n-1$ on each top. Both energies are nonnegative before the central shifts. Ordinary character convergence thus gives local normal convergence in the two upper half-planes. The [simultaneous modularity theorem of Krauel and Miyamoto](https://arxiv.org/pdf/1501.00124#page=4), applied to the vacuum as in [the ordinary calculation](MixedMaximum.md#a-degree-seven-test), gives invariance of $Z$ under simultaneous modular substitution.

Now put $\epsilon_k=(-1)^{k-1}$, and let $J$ replace $r$ by $m-r$, using the positive absolute label after reflection. In the [minimal-model inversion matrix, equation (5)](https://arxiv.org/pdf/hep-th/0003110#page=4) the sine factors give $S_{Ji,k}=\epsilon_k S_{i,k}$. The matrix is symmetric and $S^2=I$. The characters are linearly independent by their distinct leading powers, so inversion of $Z$ gives $b(-1/w)=S b(w)$. It follows that

$$
\begin{aligned}
Z_-(z,w)&=\sum_k\epsilon_k\chi_k(z)b_k(w),\\
Z_-(-1/z,-1/w)&=\sum_k\chi_{Jk}(z)b_k(w).
\end{aligned}
$$

This step requires no prior choice of automorphism or twisted module. The multiplicity $x_{n,k}$ now starts at grade

$$
n'=n+h_{Jk}-h_k,\qquad h_{Jk}-h_k=\frac{(m-2r)(m+1-2s)}4.
$$

The shift is half-integral since at least one factor in the numerator is even. Therefore the original signed function is invariant under simultaneous translation by one, and its inverse transform under translation by two. These give the generators $T,ST^2S^{-1}$ of $\Gamma_0(2)$ up to sign. The two cusps have widths one and two.

## The equations

At grade $n$ and energy $h$, use $R_0=1$, $R_1=h-an$ and the following [diagonal derivatives](MixedMaximum.md#a-degree-seven-test) for $t\ge2$.

$$
R_t(n,h)=\sum_{j=1}^{t-1}(-1)^j
\binom{t-1}{j}\binom{t-1}{j-1}
(h-a)^j(n-1-h+a)^{t-j}.
$$

The resulting functions have weight $2t$. The same derivative rule holds after inversion, with the transformed grades and energies. At either cusp the contribution of $x_{n,k}$ includes the intrinsic descendants. At infinity their grades and energies are $(n+l,h_k+l)$, and at zero they are $(n'+l,h_{Jk}+l)$. Use the coefficients of $\chi_k$ and $\chi_{Jk}$ respectively from the [Rocha–Caridi formula (1.1)](https://arxiv.org/pdf/hep-th/0108063#page=2).

For a cutoff $B$, retain all variables with $n\le B$ **or** $n'\le B$. In particular one must keep some tops of original grade greater than $B$. We use the following weight-two differentials, all holomorphic in the upper half-plane.

1. For the ordinary function and each $2\le b\le B$, multiply the order-$t$ derivative by $E_4^u E_6^v/\Delta^{b-1}$ whenever $4u+6v=12(b-1)+2-2t$, $u\ge0$ and $v=0,1$. Its constant coefficient vanishes.
2. For the signed function put

$$
A=2E_2(2\tau)-E_2(\tau),\qquad C=16E_4(2\tau)-E_4(\tau).
$$

Use $A^j C^i/\Delta^{B-1}$ with $j+2i=6(B-1)+1-t$, $j\ge0$ and $0\le i\le2B$. The form $A$ is the negative logarithmic $q$-derivative of $\Delta(\tau)/\Delta(2\tau)$, so has weight two. The transformations at the second cusp are

$$
A|_2S=-A(\tau/2)/2,\qquad
C|_4S=E_4(\tau/2)-E_4(\tau),\qquad
\Delta|_{12}S=\Delta .
$$

At infinity take the constant term in $q$. At zero take the constant term in $q^{1/2}$ after these transformations and label permutation. The first plus **twice** the second is zero by the residue theorem. The two comes from the cusp width. The script multiplies this equation by $(-2)^j$ and both sets of order-$t$ equations by $(24d)^t$ to work over the integers.

## Positive relations

For $m=6$, the two counts already force

$$
7038x_{0,1}+9x_{3,17}+566x_{6,29}=0 .
$$

Every term is nonnegative and the first is strictly positive. The last term illustrates the role of inversion. The label $29$ has weight $5$ and is paired with the vacuum label, so a top in grade six contributes at grade one at the other cusp.

For $m=7$ the corresponding contradiction is

$$
478400x_{0,1}+25x_{2,6}+13431x_{4,26}+91840x_{4,27}=0 .
$$

The [certificate file](signed_spectra.json) gives one such equation for every row below. Each triple $[n,k,v]$ means $v x_{n,k}$. The last column excludes the vacuum.

| $m$ | Cutoff $B$ | Unknowns besides vacuum | Rank | Other terms in the contradiction |
|---:|---:|---:|---:|---:|
| 6 | 2 | 18 | 17 | 2 |
| 7 | 2 | 23 | 21 | 3 |
| 8 | 3 | 57 | 52 | 6 |
| 9 | 4 | 108 | 99 | 10 |
| 10 | 4 | 129 | 115 | 15 |
| 11 | 4 | 149 | 128 | 22 |
| 12 | 6 | 296 | 271 | 26 |
| 13 | 6 | 338 | 303 | 36 |
| 14 | 8 | 552 | 510 | 43 |

For each row the [checker](signed_spectra.py) builds the equations, verifies that all listed coefficients are positive and the vacuum occurs, then reduces the claimed equation against the original rows. A zero remainder proves the identity. Only nonnegativity of the unknowns is needed. The search used numerical linear programming to suggest supports. All the displayed conclusions use exact integer elimination.

## What the simpler tests missed

For $m=6$ the seven ordinary grade-two moments alone admit the following nonnegative integral row, on labels $1,2,3,4,5,8,9,10,11$ after removing both stress lines.

$$
(39456,10854,74358,59820,1938,5044,4374,58,980).
$$

Thus those ordinary moments alone cannot supply the first contradiction. In the opposite direction, applying the same two-cusp check through grade four to the Ising and Potts cases gives nonnegative integral solutions and the expected grade-two spectra. The cutoff matters. Failure to find a positive relation at a smaller cutoff is inconclusive.

Run from the repository root with Python 3.9 or later.

```sh
python3 -B Classical/AxisMoments/signed_spectra.py
```

AI-generated classical work for review. A useful independent check is to reconstruct the second-cusp columns, especially their descendants and their cutoff. No general exclusion for all minimal models, originality claim or formal verification is intended.

[Licenses and reuse](../../LICENSING.md)
