# Referee check of the single weight-two coefficient

**Verdict.** [Anchor.md](Anchor.md) passes. The full rational function $[q_1^2\cdots q_g^2]Z_{V,g}$ at $g=14$ has 71 independent values as $V$ ranges over the specified list. Here independence is in the vector space of rational functions of the $2g$ freely varying positions. Every $g>14$ follows by closing the additional pairs. The calculation gives no upper bound for the space containing those functions.

## The two ends of the anchor

I used [Carpi and Codogni, equations (14)–(17)](https://arxiv.org/pdf/2605.26972#page=12) and their [Definitions 3.1–3.2, Theorem 3.5 and Remark 3.7](https://arxiv.org/pdf/2605.26972#page=17). Write $P$ for the normalized invariant bilinear form and $B=-P|_{V_1}$ for the current double-pole form. All the following operations act on rational coefficients, so one can change the radial order before taking a new expansion.

First isolate a whole trace cluster by the lowest possible power of its common scale. Translate its center to zero, place all exterior fields outside, and apply the cluster to the vacuum. With $\ell+2$ incoming fields of weight two, the weight-$h$ vector has scale exponent $h-2(\ell+2)$. The coefficient at $h=0$ is the internal sphere correlation times the vacuum because $V_0=\mathbb C\mathbf1$. This leaves exterior fields untouched. The argument uses ordinary translation and dilation, which work on all homogeneous states including derivatives. Multiple clusters can therefore be treated successively. This justifies multiplication of the individual theory's component values in a single linear measurement.

For $b\in V_2$ the adjoint applied to the vacuum is $e^{z^{-1}D}(z^{-4}b+z^{-3}L_1b)$, $D=L_{-1}$. The $z^{-3}$ coefficient is exactly $L_1b$ since $L_1^2 b=0$. On the other end of the inverse tensor this leaves $D$, with no scalar factor, by $L_1^*=D$. Equivalently the factor $1/2$ on the inverse derivative tensor cancels $L_1D=2I$ on $V_1$. The selected coefficient is $H'(y)$ in the notation of the draft.

The lost constant deserves particular care. After reordering the remaining current to the left, applying its field to the weight-$h$ part of the spectator word on the vacuum contributes $y^{-h}$ to the weight-one component. In particular $H(\infty)=\dim(V_1)\,P(\mathbf1,F\mathbf1)$, generally nonzero. The map
$$
H'(y)\longmapsto H(0)-H(\infty)
$$
is linear and intrinsic. For example a principal part $c_{p,j}(y-p)^{-j}$ of $H'$ at a spectator $p\ne0$ contributes $-c_{p,j}(-p)^{1-j}/(j-1)$ for $j\ge2$. There are no simple poles or polynomial terms in this derivative. In a nested radial expansion the requested spectator coefficient annihilates $H(\infty)$, because the rightmost $a_{(1)}$ kills the vacuum. At zero the other term is the trace of the specified matrices. This works for every nonempty word. For an empty word the surviving difference is zero, so no independent dimension test follows from this operation alone.

## The two matrix kernels

Choose a complex $B$-orthonormal basis $e_i$ of the currents. Write $M(a)_{ij}=B(a_{(1)}e_j,e_i)$. Skew symmetry gives $a_{(1)}e_j=(e_j)_{(1)}a$ because the only possible correction differentiates a vacuum multiple. The current-adjunction sign cancels $B=-P$ to give
$$
M(a)_{ij}=P(a,(e_j)_{(-1)}e_i).
$$
On summing over $P$-dual weight-two labels the covariance tensor is
$$
C_{ij,kl}=\sum_a M(a)_{ij}M(a^\vee)_{kl}
=\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}
-B([e_j,e_l],[e_i,e_k]).
$$
This calculation uses the current commutator with mode indices $1,-1$. No symmetry of $M(a)$ is presumed. In fact derivative labels give skew operators, so reversing a single matrix without checking its indices could change the answer.

Identify a matrix $X$ with the array $X_{jk}$. Summing the outer matched letters implements $X\mapsto \sum_a M(a)X M(a^\vee)$, with entries $A_{il,jk}=C_{ij,kl}$. The last pair contributes $J_{jk,il}=C_{jk,li}$. Since $K_{ik,jl}=B([e_i,e_j],[e_k,e_l])$, these are
$$
A=S+H+KS,\qquad J=I+S-KS.
$$
Thus the word in the draft contributes $\operatorname{Tr}(A^{m-1}J)$. Its $2m$ entries occupy $m$ pairs. The single anchor makes the total cost $m+1$.

## Arithmetic and independent reproduction

The low moments in [check_anchor.py](check_anchor.py) are correct. With $t=\dim V_1$ and $\lambda=t/12-2$, one has $\operatorname{Tr}(\operatorname{ad}x\,\operatorname{ad}y)=\lambda B(x,y)$ on every simple factor by [the central-charge-24 dimension relation](https://arxiv.org/pdf/2005.12248#page=6). The third adjoint trace is $\lambda B([x,y],z)/2$ by transposition. Contracting the two bracket tensors contributes $-t\lambda$, giving $\operatorname{Tr} K^3=-t\lambda^3/4$. In the alternating square the bracket map $b$ satisfies $b^* b=K(I-S)$ and $bb^*=-\lambda I$ by Jacobi and invariance. This recovers the alternating eigenvalues in the draft. The metric line has $S=1$, $K=-\lambda$, $H=t$. On the remaining symmetric space $H=0$. For the abelian example $K=0$ everywhere, which also gives $U_2=t^2+3t$ directly. The zero-current case has no metric line and all trace words vanish.

I ran [check_anchor.py](check_anchor.py) and found the stated 156 tests at genus 14 with rank 71. The separate 123-row genus-13 result is a control on this set only. The second number returned by the rectangular rank routine is a pivot product. Only the square selected minor gives the quoted determinant.

For an independent check of the critical signs and multiplicities, [anchor_adams.py](anchor_adams.py) uses the [audited root-system data](GenusReferee.md) but computes the difference between the symmetric and alternating characters by a separate Weyl calculation. Indeed the flip trace of $g\otimes g$ is $\operatorname{Tr}(g^2)$, so the weight multiset of the difference consists of the **doubled** roots and the original zero-weight multiplicity. Multiply by the Weyl denominator and reflect each $\rho+2\beta$ to the dominant chamber with sign. The Weyl dimension formula then gives signed dimensions for each Casimir eigenvalue. Combining with full tensor-square dimensions recovers both flip eigenspaces without the asserted bracket-image decomposition or the low-moment shortcuts. Distinct-ideal cross terms have zero flip trace. Move just one symmetric line to the $H=t$ block for nonzero $t$.

I compared all 852 word values for $m=2,\ldots,13$ on all 71 theories with the first implementation. They agree. The first independent rows of that implementation coincide with [word14.csv](word14.csv). The independent verifier checks handle costs, every one of the 5,041 rational entries in the selected square, and its determinant by column elimination. Run from the project root.

    python3 -B Classical/WeightTwo/double-top/anchor_adams.py

| Prime | Determinant residue |
|---:|---:|
| 65,537 | 46,300 |
| 1,000,000,007 | 776,340,561 |
| 1,000,003 | 709,138 |

The nonzero minor proves the asserted rank. At higher genus closing each unused handle scales the corresponding column by $196884+2t$, which is nonzero in characteristic zero. This ends the independence argument. No restriction on a potential additional theory follows from independence alone.
