# What the icosahedron predicts

[Overview](../ThreeIsingSigns.md) · [The eight directions](EightDirections.md) · [Exact computations](three_signs.py)

**Classical comparison and a proposed quantum test · 12 December 2026.** AI-generated research notes for review. The two McKay correspondences and the lattice formulas are established mathematics. The reverse test below is conditional. The detector is a theoretical protocol.

## Two readings of one diagram

Lift the rotation group of the regular icosahedron through the double cover $SU(2)\to SO(3)$. The resulting binary icosahedral group has order 120. Its nine irreducible representations give the vertices of a graph. Tensor each with the defining two-dimensional representation and connect it to the summands. This gives the extended $E_8$ diagram by the [McKay correspondence, §4.5 and Table 4](https://arxiv.org/pdf/0906.4314#page=20). If $m_i$ is a dimension, then $2m_i=\sum_{j\sim i}m_j$ by taking dimensions. Also $\sum_i m_i^2=120$.

In the Monster, take two involutions of class 2A. There are nine possible conjugacy classes of the product. Their orders match the dimensions. The overlap of the associated Ising vectors supplies another number. Write $p=1024(e,f)$ with $(e,e)=1/4$. The letter after the order distinguishes conjugacy classes.

![The extended E8 diagram, with dimensions, product classes, and scaled overlaps](extended_eight.svg)

| Class | 1A | 2A | 3A | 4A | 5A | 6A | 4B | 2B | 3C |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Dimension or order | 1 | 2 | 3 | 4 | 5 | 6 | 4 | 2 | 3 |
| Scaled overlap | 256 | 32 | 13 | 8 | 6 | 5 | 4 | 0 | 4 |

The branch 3C attaches to 6A. [Lam, Yamada and Yamauchi, diagram (1.1)](https://arxiv.org/pdf/math/0403010#page=2) give the reference values.

## Compute the overlaps from roots

On a scaled $E_8$ use the Ising vector with oscillator part $\omega/16$ and coefficient $1/32$ on each of 240 momenta. The [coefficient proof](EightDirections.md) explains why these numbers are forced for a sign moving currents in a rootless lattice theory.

Delete the affine node to get simple roots. For node $i$ rotate the coefficient of the root $\alpha=\sum_j c_j\alpha_j$ by $\exp(2\pi i c_i/m_i)$. Use the trivial rotation at the affine node. The new vector $f_i$ is a torus translate of $e$. Its scaled overlap is

$$
1024(e,f_i)=16+\sum_{\alpha\in\Phi(E_8)}\exp(2\pi i c_i/m_i).
$$

The 16 comes from $(\omega,\omega)=4$. The script builds the roots by simple reflections and counts residues exactly. All nine entries agree. It also distinguishes the two order-four classes by squaring the phase. The resulting overlaps are 0 for 4A and 32 for 4B, agreeing with the Monster power map. This reproduces the calculations of [Lam, Yamada and Yamauchi, §§3–4](https://arxiv.org/pdf/math/0403010#page=6) using a single formula. The order of the phase need not equal the order of the product of the two signs on this small lattice alone.

## The reverse test

Forget the edges. Retain only the table. Seek a tree rooted at 1A in which overlaps strictly decrease away from the root and the sum of neighbor orders is twice the order at each vertex. Exactly one such tree exists.

A short proof starts at the root. Its neighbors must have total order two, so its only neighbor is 2A or 2B. It must be 2A, since otherwise 2A has no possible parent. Next 3A can only attach to 2A, whose remaining capacity it fills. Similarly 4A must attach to 3A, then 5A to 4A and 6A to 5A. The two vertices with overlap four both have to attach to 6A, using the remaining $12-5=7$. The only capacity left for 2B is at 4B.

As a check, the script tries all 34,560 choices of one higher-overlap parent for each nonroot. Every such choice gives a tree because the parent chain strictly increases up to 1A. Only one passes the sum rule. This test takes both rules as inputs. It does not explain why a physical coupling of Monster classes should satisfy them. [Duncan, Proposition 3.5](https://arxiv.org/pdf/0810.1465#page=31) gives an earlier reconstruction using arithmetic data.

## Two proposed mechanisms fail

**Putting all phase choices in one copy.** The adjacent 5A and 6A node characters $\sigma_5,\sigma_6$ have orders five and six. Their ratio has order 30. On the small lattice theory the sign of $e$ is inversion $\theta$ by [Lam, Yamada and Yamauchi, Lemma 4.1](https://arxiv.org/pdf/math/0403010#page=13). Inversion inverts the torus. Consequently the product of the signs of the two translates is $(\sigma_5\sigma_6^{-1})^2$, of order **15**. It still has order 15 on the generated subalgebra, as any torus character fixing the first translate is trivial on all roots and hence on the lattice. A graded realization of this configuration by real Monster axes would violate [Sakuma's six-transposition theorem](https://arxiv.org/abs/math/0608709). The individual two-axis models have embeddings, as explained by [Höhn, Lam and Yamauchi, Remark 5.15](https://www.math.ksu.edu/~gerald/papers/e7Aug05.pdf#page=38).

**Composing two Ising dualities.** Suppose an object $D$ in a rigid semisimple fusion theory satisfies $gD\simeq D$ for some nonidentity invertible $g$. This holds for a product starting with an Ising duality, by [Lin and Shao, (4.2)](https://arxiv.org/pdf/1911.00042#page=15). Then $DD^*$ contains both $1$ and $g$ by reciprocity. On simple labels of a module where duality acts by transpose, denote the action matrices by $A,P$ respectively for $D,g$. Thus $PA=A$ and $AA^t\ge I+P$ entry by entry. In a closed undirected component of the proposed graph, a leaf has squared row length one. If fixed by $P$ it needs squared length at least two. If moved it needs another leaf sharing its neighbor. The extended $E_8$ tree has no such leaves. This rules out the proposed generator of that closed component. It leaves open larger systems with other transitions.

## An independent quantum test

There is a different appearance of the binary icosahedral group **inside the known Monster**. It offers an exact prediction for an engineered detector. It presupposes the group whose origin we seek.

Take a Sylow subgroup $E\simeq\mathbb F_{11}^2$. Its normalizer is $11^2:(5\times 2.A_5)$ by [Dietrich and collaborators, Theorem 2.23](https://users.monash.edu/~heikod/files/monster_subs_const.pdf#page=11). All elements of order 11 are conjugate. The normalizer is transitive on nonzero vectors since an element conjugating one to another can be adjusted in the centralizer of the target to conjugate the Sylow subgroups as well. Thus the image order is divisible by 120 and divides 600. Its kernel in the complement has order dividing five, hence the binary icosahedral factor $H$ acts faithfully. Here $H\simeq SL_2(5)$ is perfect with only its center as a proper nontrivial normal subgroup.

The determinant is trivial on $H$. No nonidentity element of $H$ has eigenvalue one, since the order is prime to 11 and a second eigenvalue would also be one. It follows that $H$ acts freely and transitively on the 120 nonzero charges, the nonzero characters of $E$. In any finite energy space with such charges, their direct sum consists of copies of the regular representation of $H$. Choose a reference charge and transport its basis to the others.

Prepare a maximally mixed state on a chosen $H$-isotypic part of this sum. A pure ancillary qubit initially in a fixed state is sent to a unit vector $v_a$ controlled by charge $a$, leaving the charge unchanged. Discard the qubit and measure the outgoing $H$-type. Assume the Gram matrix of the vectors is invariant under simultaneous $H$ action and the vectors are not all the same. This is a symmetry condition on the coupling.

The map $v_a\mapsto v_{ha}$ is unitary on their span. A perfect group has no nontrivial one-dimensional representations, so a nonconstant probe gives one of the two spinor representations $S$ of dimension two. Both give the same graph up to relabeling. Conversely, acting on any one qubit vector by a spinor along the regular orbit realizes the assumption.

Discarding the qubit multiplies each charge block by $\langle v_b,v_a\rangle$. Average over right translations of the regular representation. This leaves the probabilities unchanged because the input and measured projectors commute with these translations. Schur averaging makes the multiplier $\chi_S(ab^{-1})/2$ in group coordinates. The projector for $\rho$ has matrix entries $d_\rho\chi_\rho(ab^{-1})/120$ up to complex conjugation, immaterial here since the characters are real. Character multiplication and normalization by the isotypic dimensions now give

$$
\Pr(\rho\longrightarrow\sigma)=\frac{d_\sigma}{2d_\rho}
[S\otimes\rho:\sigma].
$$

The [script](three_signs.py) checks the transition law from the spinor character using exact arithmetic in the golden ratio. From dimension six the outgoing dimensions must be five, four and three with probabilities $5/12,4/12,3/12$. Resetting to the measured maximally mixed type after each step gives stationary probabilities $d_\rho^2/120$. A simulation can use 120 charge basis states and a qubit. Testing this on an independent apparatus would require coherent control of the charges and measurement of the representation projectors. No experiment on a physical Monster system was performed.

There is a sharp reason to keep the two interpretations separate. The central involution of $H$ inverts $E$. Two distinct $E$-conjugates of this involution multiply to a nonzero element of $E$, of order 11. Hence this involution cannot be of class 2A. It is 2B by the [Monster class list](https://brauer.maths.qmul.ac.uk/Atlas/spor/M/). An observation of the predicted transition graph would test this coupling, without establishing an identification with the nine 2A products.
