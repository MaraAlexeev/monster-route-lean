# Which projection does triality select?

This check uses only NumPy and the construction in [fromflag.py](fromflag.py). Run `python3 -B test_sign.py`. The formulas below use right actions and the convention in which the sign of star zero is negative in the raw Pauli labels. The factor choice can be made without measuring any large word orders.

## The test

Use lowercase letters for the operators in one projection. Let $p_i$ be the image of $P_0P_i$, including $p_0=1$, let $s_i$ be the star at $P_i$, and write $z$ for the central sign of the extraspecial group. The Pauli calculation gives

$$
p_i^2=s_i^2=1,\quad [p_i,p_j]=[s_i,s_j]=1,\qquad
[s_i,p_j]=z^{[i=j]+[i=0]}.
$$

Here $z$ acts by $-1$ on the spin tensor summand and fixes the other summands. It is a nonidentity matrix. Put $D=\{0,1,3,9\}$. The Singer transport and the chosen normalization are

$$
p_i^U=p_{i-1}p_{12},\qquad s_i^U=s_{i-1},\qquad
\prod_{i=0}^{12}s_i=1.
$$

For $i\in D$, write $a<b<c$ for the other three points of $D$. Define

$$
d_i(T)=(p_a T p_b p_c)^3 .
$$

When $T$ represents $P_0L_0$, the word inside the cube represents $P_a L_0 P_b P_c$. The cube is the central involution of the $D_4$ diagram on those four nodes. The omission of the fourth point labels its star. This definition, the line independence of the star in the classical presentation, and the final relation choosing a component are in [Norton's appendix to Farooq, pp. 75–77, especially relation (9)](https://www.academia.edu/171380475/Some_computations_in_the_Monster_group_and_related_topics). The [published matrix account](https://doi.org/10.1016/j.jalgebra.2013.01.015) gives the broader construction.

The check gives $d_i(X)=s_i$ for all four points. Taking $i=1$ and transporting around the cycle therefore gives

$$
\left((X p_3 p_9)^3 U\right)^{13}=\prod_i s_i=1.
$$

This is Norton's factor relation. In the chosen code the product of the four raw star labels on $D$ is `Z ^ omega`. That is the signed all-ones lift in this basis. The convention is visible also in the conversion of the spin basis to $e_d\mp e_{d+\Omega}$. Changing just one part of this convention can switch the answer.

## Two ways to change the sign

Put $v=\prod_{i=1}^{12}p_i$. At the level of the abstract incidence generators let $\alpha=\prod_{i=0}^{12}P_i$. Then $v$ represents $\alpha P_0$. Conjugation by $\alpha$ fixes the Singer motion and the products of two points. It sends $P_0 L_0$ to $v(P_0 L_0)^{-1}v$, where $v$ here denotes its word in the generators. In the wreath-square model $\alpha$ swaps the two copies, as in [Seysen's construction](https://mmgroup.readthedocs.io/en/latest/api.html#construction-of-the-mapping-from-the-coxeter-group-into-the-bimonster). This explains exactly which alternative implements the other projection.

| Move $T$ | $d_0(T)$ | $d_i(T)$ for $i=1,3,9$ | Result |
|---|---|---|---|
| $X$ | $s_0$ | $s_i$ | Star product $1$ |
| $vX^{-1}v$ | $zs_0$ | $zs_i$ | Star product $z$ |
| $X^{-1}$ | $zs_0$ | $s_i$ | Inconsistent star transport |

Indeed, $d_i(X^{-1})$ is $d_i(X)^{-1}$ conjugated by $p_a p_b p_c$. The commutator formula flips its sign only when $i=0$. Conjugating once more by $v$ flips each of the other three. Transport by $U$ now flips all thirteen stars, so the product changes by $z^{13}=z$. For the plain inverse, transport of $d_1$ disagrees with $d_0$. All three choices pass **every** local power test $(p_iT)^{m_i}=1$ with $m_i=3$ on $D$ and $2$ off $D$. These powers alone miss the defect.

## Scope of the verification

[The checker](test_sign.py) verifies the Pauli equalities directly. For the local power and star identities it splits the full space into 24 fixed coordinates, 276 triples, 759 blocks of 64, and 147,456 signed permutation coordinates. It treats the diagonal sign patterns of each block exactly, grouping identical patterns. It checks every signed permutation coordinate. The three local choices are tested in this way without sampling. For the triality dictionary compare [Seysen §§7–8, especially (8.1.1)–(8.1.4)](https://arxiv.org/pdf/2002.10921#page=20), allowing for the signed all-ones lift.

A separate check applies the implementation to one deterministic vector with nonzero entries across all summands. It tests the 24 Pauli generators against $U$, the incidence words, the four stars and $(L_0L_j)^2$ for every $j\ne0$ in both projections. These last vector checks do not certify operator equality. No use of an existing Monster library or table of element orders is required. The distinction between the two components uses the classical interpretation of the presentation. The local calculation alone proves neither a presentation theorem nor simplicity of the generated group.
