# What 24 directions can supply

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research note, December 14–15. The cubic is the symmetric trilinear form $(ab,c)$ of a real commutative multiplication with positive invariant inner product. We write $f(x)=(x^2,x)$, $L_x y=xy$ and $j$ for the identity. In our application $\|j\|^2=3$.

**Question.** Can we choose 24 orthonormal vectors so that the cubic vanishes throughout their span and their multiplication operators commute? The first condition and many additional cancellations follow from dimension alone. Under the four trace laws the second condition would give an entire frame of 48 perpendicular peaks. A concrete example separates these assertions.

## 1. Why 24 commuting directions would suffice

Here is a short version of [Reviewer #2, §3](ReviewerTwo.md). Assume Norton, the unit cubic bound 4 and the [slope bound](../OneDirection/PairRoute.md). Write $U$ for a subspace with $f|_U=0$ on which the operators $L_x$ commute on the full algebra.

For each unit $x\in U$ we have $\|x^2\|^2\le8$. Also $\|z^2\|\le4$ for every unit $z$ by Norton applied to $z,z^2$. For $t=(x,z^2)$,
$$
 t^2\le\|xz\|^2\le(x^2,z^2-tx)\le\sqrt8\sqrt{16-t^2}.
$$
Thus $\|L_x\|\le\sqrt8$. At equality in the bound on $|t|$, the square $x^2$ has squared length 8.

Simultaneously diagonalize the operators. Let $P_i$ be the orthogonal projections on distinct joint eigenvalue spaces, $\ell_i(x)$ the corresponding linear eigenvalue and $w_i=\|P_i j\|^2$. Since $x=L_xj$,
$$
 \sum_i w_i=3,\qquad
 \|x\|^2=\sum_i w_i\ell_i(x)^2,\qquad
 \|x^2\|^2=\sum_i w_i\ell_i(x)^4.
$$
Taking the trace of the second formula gives $\dim U\le3\cdot8=24$.

At equality every $\ell_i$ of positive weight has norm $\sqrt8$. For such an $i$ take $x=\ell_i^\sharp/\sqrt8$, where the sharp denotes the vector representing the linear form. A unit vector in the corresponding eigenspace attains $t=\sqrt8$, so $\|x^2\|^2=8$. Subtracting the fourth-power formula above from eight times the second shows that every positive-weight $\ell_k(x)$ belongs to $\{0,\sqrt8,-\sqrt8\}$. Thus all the active forms are parallel or perpendicular in pairs. They span $U$. The vanishing of $f(x)=\sum_k w_k\ell_k(x)^3$ forces both signs in each direction with equal weights. The weight per sign is $1/16$.

For an orthonormal axis of this description the two vectors
$$
 z_\pm=x^2/4\pm x/\sqrt2=4P_{\pm}j
$$
are unit and mutually perpendicular. The 24 such pairs are pairwise orthogonal by construction. Their cubic average is
$$
 \tfrac12(f(z_+)+f(z_-))=\frac{(x^2,(x^2)^2)}{64}+\frac38\|x^2\|^2\ge1+3=4.
$$
Indeed Norton bounds the numerator below by $\|x(x^2)\|^2\ge64$. Each value must be 4, hence each is a peak. The normalized pair differences give the 24 orthonormal directions. This proof makes the equality count independent of the multiplicities of joint eigenspaces.

## 2. What is automatic

In a primary space of dimension 196,883 one can always choose an orthonormal 24-frame $x_i$ such that **every** cubic and every expression $(x_i x_j,x_m(x_k x_l))$ vanishes, and $(x_i x_j,x_k x_l)$ vanishes if any label occurs oddly. Repetitions are allowed throughout. This holds for a completely arbitrary symmetric cubic. See [the independent check and strengthening](ParityReview.md). The argument is an application of standard sign-equivariant topology, as in [Chan, Chen, Frick and Hull](https://arxiv.org/abs/1902.00935).

For clarity, choose 24 independent lines in the sense of 24 separate projective factors, initially allowing coincident lines. Include 276 orthogonality equations. Each scalar equation defines a section of the tensor product of tautological dual lines for indices occurring oddly. Its first Stiefel–Whitney class is the sum of the corresponding variables over the field with two elements. All factors are nonzero linear forms. In a given variable the degrees of their product are bounded as follows.

| Equation | Degree contribution |
|---|---:|
| Orthogonality | 23 |
| Cubic | 277 |
| Quartic pairings | 6,371 |
| Quintic trees | 185,312 |
| **Total** | **191,983** |

For example there are 300 symmetric pairs of indices, 23 of which change sign when index one flips. The trace of that flip on pairs is 254. The space of unordered pairs of pairs has dimension 45,150 and flip trace $(254^2+300)/2=32,408$. Giving it a middle index multiplies its dimension by 24 and its trace by 22. Half the dimension minus half the trace gives the quintic entry above. The [check](parity_counts.py) also counts coefficients directly.

The product in the ordinary polynomial ring is nonzero. No exponent can reach 196,883, so it stays nonzero in the cohomology of the product of projective spaces. This is the top Stiefel–Whitney class of the direct sum of the equation bundles. Every section has a zero. The argument uses no probabilistic independence of coefficients.

Write $U=\langle x_i\rangle$, $W=\langle j,x_i x_k\rangle$. The cubic gives $U\perp W$. The quintic gives $UW\perp W$, including the terms with $j$ by the cubic. Consequently simultaneous negation on $U$, fixing $W$, preserves the product **projected** onto $U\oplus W$. For independent signs, pair products transform consistently as inner-product vectors by the quartic tests. The triple product on $W$ would involve six leaves.

## 3. Why even many more tests fail

In the known Griess algebra use the symmetric matrices of order 24 with $A\cdot B=AB+BA$ and $(A,B)=\operatorname{tr}(AB)/2$ as in [the coordinate construction](../Reconstruction/Recovery.md). Take the 24 edges $E_i=e_i e_{i+1}^t+e_{i+1}e_i^t$ on a cycle of length 24. They are orthonormal and perpendicular to the identity.

Conjugation by a diagonal sign matrix realizes every assignment of edge signs with product $+1$ on this matrix subalgebra. For a scalar contraction of fewer than 24 leaves using just products and inner products, there is an unused edge. If a used edge occurs oddly, flip it and that unused edge. This negates the evaluation, so it vanishes. **The tests through 23 leaves all pass**. At 24 one can multiply the first 23 consecutive edges successively and pair the result with the last edge. The value is one. This concerns tree calculations inside the table. It does not assert invariance of arbitrary ambient matrix traces of high degree.

Yet adjacent edges have Norton gap one. Indeed $E_i^2$ is twice the diagonal projector on its endpoints, and two consecutive edges multiply to the edge joining their outer endpoints. Disjoint edges have zero gap, so the total gap is 24. All unit $x$ in this plane satisfy $\|x^2\|^2\le4$, since in the bipartition $x$ has off-diagonal blocks $B,B^t$ with $\|B\|_F=1$ and $\|x^2\|^2=4\operatorname{tr}((B^tB)^2)$. The target is 8.

One can even rotate the 24 coordinate directions so that **no nonidentity choice of signs on this tuple extends to the full algebra**. Use only that the full group of the reference algebra is finite, as in [the group identification](../Reconstruction/Recovery.md). For a fixed global automorphism and any prescribed pattern containing a minus sign, the extension equations are real analytic on the connected rotation group. If they held on an open set they would hold everywhere. The orbit of the negatively signed edge spans all traceless symmetric matrices. It contains the edges between every pair of coordinates and, by a rotation through 45 degrees, diagonal differences. Thus the automorphism would act as minus the identity on that space. This is impossible since the product of two successive edges is a third traceless edge. Finitely many such closed sets with empty interior cannot cover the rotation group.

## 4. The live question

The space of cubic-zero 24-planes is now known to be nonempty and compact. Minimize the sum of the pairwise Norton gaps there. In the four-trace setting a zero gives commutation by the [exterior Gram identity](../Reconstruction/Foundations.md). Positive stationary values occur. The example in §3 is one of them. The [corrected review](CycleReview.md) gives a descending perturbation after a rotation in the reference algebra. The earlier three-slot perturbation goes uphill. The existence of a zero in an unknown table is the outstanding step. The extra topological cancellations are optional constraints and should not be imposed on a minimizer without a separate reason.

## 5. A sharp positive minimum in the matrix model

Here is an obstruction to a descent proof confined to the off-diagonal blocks. Split the coordinate space into two 12-spaces. Identify a rectangular $12\times12$ matrix $A$ with the symmetric matrix of off-diagonal blocks $A,A^t$. This embedding preserves the Frobenius inner product. Every subspace so obtained has zero cubic.

Take an orthonormal list $A_1,\ldots,A_d$ and put
$$
 R=\sum_i A_i A_i^t,\quad C=\sum_i A_i^t A_i,\quad
 P_{ab,cd}=\sum_i(A_i)_{ab}(A_i)_{cd},\quad
 P^\Gamma_{ab,cd}=P_{ad,cb}.
$$
Thus $P$ is a rank-$d$ projection and partial transpose preserves the Frobenius norm. The sum $D$ of the unordered pairwise Norton gaps is
$$
 D=\tfrac12(\operatorname{tr}R^2+\operatorname{tr}C^2)-\langle P,P^\Gamma\rangle
   =d^2/12-d+
   \tfrac12\left(\|R-dI/12\|_F^2+\|C-dI/12\|_F^2+\|P-P^\Gamma\|_F^2\right).
$$
Indeed the gap at $A,B$ is
$\operatorname{tr}(AA^tBB^t)+\operatorname{tr}(A^tAB^tB)-2\operatorname{tr}((AB^t)^2)$
by direct block multiplication. Summing over ordered pairs gives the formula because the last contraction is the displayed partial transpose pairing. Both partial traces have trace $d$.

In particular $D\ge24$ at dimension 24 **throughout this 144-dimensional space of matrices**. The cycle attains equality, since each vertex has two incident edges and the projection onto edge coordinates is diagonal. No perturbation staying in these blocks can decrease it.

In the reference algebra all rotated copies of the cycle are connected at constant $D$ by orthogonal conjugation inside the matrix subalgebra. The conjugations need not preserve the ambient product away from that subalgebra. Choose oriented coordinates so that one shortest momentum has the two consecutive nonzero coordinates in [the corrected one-slot perturbation](CycleReview.md). A constant-value path followed by that perturbation gives a way below 24 from **any** of the cycles. This is weaker than local descent at every cycle. It is sufficient to exclude a positive minimum at that value on that connected component. No such matrix subalgebra is given at the outset of our existence problem.
