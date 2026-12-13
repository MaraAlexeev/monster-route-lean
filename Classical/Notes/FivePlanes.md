# What the modulo-five test detects

[Overview](../TensorGeometry.md) · [The proposed trace formula](OneRotation.md) · [Reproduce the counts](check_tensor_arithmetic.py)

**Classical calculation for review · 13 December 2026.** The first test concerns the trace of multiplication on a proposed subalgebra. We then test the resulting **vector equations** in a twelve-dimensional piece of actual Moonshine. The distinction matters. We do not assert that each vector is obtained from such a subalgebra.

## From an order-three fixed space to two equations

Use the [hypotheses and notation of the rotation argument](OneRotation.md#the-question) in the case of two currentless ends. Take a compatible form over a number field and a place above five at which the metric is perfect and the table integral. If the symmetry acts integrally, its fixed space $D$ is an orthogonal summand by averaging over its three powers. More generally, to try a proposed $D$ directly, require its restricted form to be perfect and $\omega\in D$.

Use dual bases and set $C_D=\sum d_i d^i$. This is independent of basis and pairs against $x$ as the trace of compressed multiplication by $x$. Since $(C_D,\omega)=2\dim D=132300$, the proposed formula becomes

$$
a=2430p=81\omega-\operatorname{proj}_{\omega^\perp} C_D
       =11106\omega-C_D .
$$

If $p$ is the claimed stress of central charge $4/5$, then $a^2=4860a$ and $(a,\omega)=972$. Reducing gives

$$
\bar a=\omega-C_D,\qquad \bar a^2=0,\qquad (\bar a,\omega)=2
\quad\text{in characteristic five}.
$$

This is a necessary test. An abstract real vector has no reduction without an arithmetic model.

**A stronger test.** For any real Virasoro vector of this charge in the compact model, the possible eigenvalues of $L_p$ are the unitary minimal weights plus nonnegative integers. See [Lam and Yamauchi, (2.1)](https://arxiv.org/pdf/1311.2829#page=4) and [the unitary argument](../AxisMoments/TriangleAlgebra.md#1-from-critical-values-to-small-central-charges). Write the weights as

$$
h=((6r-5s)^2-1)/120,\qquad 1\le r\le4,\quad 1\le s\le5 .
$$

After multiplying by 2430 the residues are $(81/4)(r^2-1)$, hence **only 0 and 2**. Integer shifts vanish. The characteristic polynomial of integral $L_a$ reduces with the same root multiplicities, adding multiplicities when eigenvalues merge. No diagonalizability in the residue field is required.

## A direct test in Moonshine

Use the inversion-fixed Leech algebra in Moonshine. [Carnahan, Corollary 3.26 at the prime 2](https://arxiv.org/pdf/1710.00737#page=34) supplies an inner-product preserving identification over $\mathbb Z[1/2]$ with a fixed summand of an integral Moonshine form. One may conjugate the lift of inversion to the usual one by a character after adjoining square roots of units if necessary. Indeed the lifts differ by a character and conjugating inversion by a character changes the lift by its square. Fix that identification.

To compare at the complex place, identify the class 2B involution with the sign in the Frenkel–Lepowsky–Meurman construction. The isomorphism on the fixed algebra can differ from the usual one by an automorphism of $V_\Lambda^+$. By [Griess and Lam, Appendix B, Lemma B.2 and Theorem B.3](https://sites.lsa.umich.edu/rlg/wp-content/uploads/sites/1335/2024/09/moonshinepath13oct09.pdf#page=32), this acts by a lattice isometry and signs. This preserves the real plane calculation and the twisted plane energy bound used below. We need no assumed identification of integral twisted bases.

Below we count only coefficients over $\mathbf F_5$ in the indicated basis.

In [Leech coordinates](https://arxiv.org/pdf/2102.08163#page=2), take the three vectors $\alpha_i$ given by $4(e_j-e_k)/\sqrt8$ for the cyclic differences in a triple of coordinates. They have square four, pairwise inner product $-2$ and sum zero. Call their plane $P$. A disjoint triple gives an orthogonal plane $Q$.

For each plane set $v_i=\alpha_i(-1)^2\mathbf1$ and $X_i=e^{\alpha_i}+e^{-\alpha_i}$. Choose signs with $X_iX_j=X_k$ for distinct indices. The three signs of these structure constants agree by invariance, and changing one basis sign adjusts them all. The six states are independent also at five. The Gram matrices have diagonal 32 and off-diagonal 8 on the $v_i$, and $2I$ on the orthogonal $X_i$. [Shimakura, Lemma 1.5](https://arxiv.org/pdf/1202.6107#page=4) gives, for distinct $i,j,k$,

$$
\begin{aligned}
 v_i^2&=16v_i,& v_iv_j&=4(v_i+v_j-v_k),\\
 v_iX_i&=16X_i,& v_iX_j&=4X_j,\\
 X_i^2&=v_i,& X_iX_j&=X_k .
\end{aligned}
$$

Also $(v_i,\omega)=4$ and $(X_i,\omega)=0$. Products between planes vanish. Thus the two-plane test checks all $5^6$ inputs in each plane and combines only the square-zero solutions.

### The count by hand

Write $x=\sum_i(r_i v_i+y_i X_i)$, $S=\sum r_i$, $T=\sum_{i<j}r_i r_j$. In $\mathbf F_5$ the square equations become

$$
y_i^2=-Sr_i-2T,\qquad y_j y_k=(S-2r_i)y_i .
$$

Thus $-(S-2r_i)(Sr_i+2T)$ has the same value $y_1 y_2 y_3$ for every $i$. For $S=0$, nonzero $T$ would force all $r_i$ equal, a contradiction. If $S=T=0$, the $r_i$ have equal cubes by their common monic cubic, and cubing is injective in this field. They all vanish.

For $S\ne0$ the quadratic allows at most two distinct values. If they are $u,u,v$ with $u\ne v$, subtraction gives $2S(u+v)+4T-S^2=v^2-u^2=0$. Hence $v=-u$ and $y_3^2=3u^2$, impossible in $\mathbf F_5$. The remaining possibilities are zero and

$$
t\sum_{i=1}^3(v_i+\epsilon_i X_i),\qquad
t\in\mathbf F_5^\times,\quad \epsilon_i=\pm1,\quad
\epsilon_1\epsilon_2\epsilon_3=1.
$$

That gives 17 solutions on one plane. The pairing is $2t$. On two planes the parameters add to one, giving eight single-plane choices and $3\cdot4^2=48$ mixed choices.

### What actually lifts?

Let $s=(v_1+v_2+v_3)/12$ be the plane stress. With the same signs, put

$$
r=2s+\sum_i\epsilon_i X_i,\qquad
w=v_1-v_2+3(\epsilon_1X_1-\epsilon_2X_2).
$$

Direct multiplication gives $r^2=10r$, $(r,\omega)=2$ and $rw=7w$. Thus $p=r/5$ is a real charge-$4/5$ Virasoro vector and $2430p=486r$ reduces to the solution with $t=1$. On each occupied plane the eigenvalue on $w$ reduces to $2t$. Every mixed choice has a forbidden eigenvalue. This excludes even a real charge-$4/5$ lift elsewhere in the algebra, provided the lift has the specified reduction. For example $3(r_P+r_Q)$ passes the two vector equations but has eigenvalue one modulo five.

| Requirement in this twelve-dimensional test | Remaining vectors |
|---|---:|
| Square zero and prescribed pairing | 56 |
| Allowed eigenvalue residues for a real charge-$4/5$ lift | 8 |
| Explicit lifts to such Virasoro vectors | 8 |
| Full characteristic polynomial of the [specific Potts spectrum](../AxisMoments/PottsCubic.md#the-smaller-multiplication) | 0 |

The last distinction is essential. Our explicit vectors have an energy $7/5$. [Lam and Yamauchi, Remark 3.1](https://arxiv.org/pdf/1311.2829#page=7) discuss this issue on the same lattice. We check next that even choosing another lift of the eight residues cannot give the specified spectrum.

## The full multiplicity test

In the known order-three Potts table the multiplicity of residue two for $2430 L_p$ is $129168+8671=137839$. For the plane lifts it is **140964**. This is an integer multiplicity in a characteristic polynomial. The difference 3,125 is invisible in a scalar trace modulo five.

Here are details of an independent way to compute the plane multiplicity. In the inversion-fixed part, take the 98,280 lines of Leech minimal vectors, omitting the three plane lines. For a representative $\gamma$, the triple of inner products with the $\alpha_i$ sums to zero and has entries of absolute value at most two by the lattice minimum. Up to sign and permutation the possibilities and their contributions are

| Triple | Squared projection $d=\sum_i(\gamma,\alpha_i)^2/6$ | Lines | Energies for $p$ |
|---|---:|---:|---|
| $(0,0,0)$ | 0 | 24,948 | 0 |
| $(1,0,-1)$ | $1/3$ | 62,208 | $1/15$ |
| $(2,-1,-1)$ | 1 | 8,448 | $0,2/5$ per pair |
| $(2,-2,0)$ | $4/3$ | 2,673 | $2/3,1/15,1/15$ per triangle |

The [spherical design property](https://www.math.rwth-aachen.de/~Gabriele.Nebe/papers/venklat.pdf#page=15) gives the counts from $\sum N_d d^j=4^j(98280/\binom{11+j}{j}-3)$ for $0\le j\le3$, since the squared proportion in a two-plane has distribution $\mathrm{Beta}(1,11)$. On the lines, $5L_p$ is $dI$ plus signed adjacency to the lines of $\gamma\pm\alpha_i$ of norm four. In the last row each line has two neighbors which are also adjacent since the three roots sum to zero. The cycle sign is positive since a negative triangle would have adjacency eigenvalue $-2$ and violate nonnegative energy. The six plane states have energies $0,2,7/5$ with counts $3,1,2$ by the multiplication table. Oscillators entirely outside the plane add 253 zeros and mixed oscillators add 44 at $2/5$.

In the inversion-twisted part, each of 24 directions contributes $1/16$ to the ground energy. Weight two requires a single half-mode. Thus the plane energy is $1/8$ or $5/8$ by [Bakalov, Elsinger, Kac and Todorov, (3.55)–(3.56)](https://arxiv.org/pdf/2210.11936#page=25). The complementary stress $s-p$ has nonnegative energy by unitarity, so $L_p$ has energy at most $5/8$ here. The six possible Kac energies in this range are distinct. Subtracting the fixed part from the [full moments of orders zero through five](../AxisMoments/TwoCharges.md#the-two-even-spectra) determines their counts by Vandermonde inversion. The moments depend only on the charge, before any parity restriction.

| Twisted energy | 0 | $1/40$ | $1/15$ | $1/8$ | $2/5$ | $21/40$ |
|---|---:|---:|---:|---:|---:|---:|
| Count | 0 | 69,632 | 0 | 25,600 | 0 | 3,072 |

The result follows by summing the multiplicities reducing to two in both parts. The [script](check_tensor_arithmetic.py) recomputes the moments and the finite enumeration.

## A separate obstruction even for closed subalgebras

The following deliberately artificial positive metrized algebra tests weaker hypotheses. It is **not** a Moonshine candidate. It satisfies closure, form invariance, dimensions and the first trace, but lacks the higher trace identities.

Take unit $e=\omega/2$ and $v$ with Gram matrix $\left(\begin{smallmatrix}3&1\\1&5\end{smallmatrix}\right)$, and complete by 196,882 mutually orthonormal vectors $x_i$ orthogonal to both. Set $v^2=5e/3$, $vx_i=\lambda_i x_i$, and $x_i x_j=0$ for $i\ne j$. Define $x_i^2$ in the first plane by pairings $1,\lambda_i$ against $e,v$. The cubic is symmetric and the Gram determinant 14 is a unit at five.

Let $D$ include $e,v$ and the first 66,148 vectors $x_i$. Give 8,671 of these and 129,168 of the remaining vectors coefficient $\lambda_i=2$, all others zero. Change one coefficient outside $D$ by $65628-2\cdot137839$, a multiple of five. Then $\operatorname{tr}L_y=32814(y,\omega)$ on the full space. On $D$, the trace functional has values $66150,17342,0$ on $e,v,x_i$ respectively, so $C_D\equiv 2e-v$ and $a\equiv v$. Thus both vector equations hold. Even the characteristic polynomial matches the specified Potts reduction, on the full space and on $D$ separately, by the counts of the $\lambda_i$ and the nilpotent two-dimensional block.

Yet for every $b\equiv v$ modulo five, invariance gives $(b^2,b)\equiv(v^2,v)=5/3$ modulo 25. This cannot equal $4860(b,b)$, which vanishes there. The failure occurs already at the next digit. Whether the full trace identities and actual vertex algebra structure preclude this obstruction for a suitable $D$ is open.
