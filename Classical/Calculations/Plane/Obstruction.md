# Why incidence alone cannot identify the two commutators

*AI-generated classical calculation · 16 December 2026 · For independent review*

This is a control for [the one-pair question](CalculatedSign.md). It keeps every incidence relation and the cyclic symmetry. It changes the representation. The example cannot settle the question in the supplied ternary model.

## A 25-dimensional example

Over the ternary field give the 26 point and line symbols a symmetric form. Every symbol has squared length 2. Distinct symbols have inner product $-1$ when incident, zero otherwise. At a symbol $e$ use the reflection
$$
r_e(v)=v-(v,e)e .
$$
Nonincident switches commute. For incident symbols $e,f$, reflecting either in the other gives $e+f$, so $r_e r_f r_e=r_f r_e r_f$. Thus all the incidence relations hold, even before passing to even words.

The radical has dimension one. Indeed the incidence matrix $A$ satisfies $AA^{\mathsf T}=3I+J$, where $J$ is the all-ones matrix. Eliminating the line coordinates in the Gram matrix gives $4I-AA^{\mathsf T}=I-J$ up to a nonzero scalar, of nullity one in characteristic three. Pass to the nondegenerate 25-dimensional quotient. Cyclic rotation of the labels gives the required rotation $U$.

Write $y_i$ for a point symbol, $l$ for a line symbol and $P_i,L$ for their switches. For $i$ on that line put
$$
\delta_L=2l+\sum_{a\in L}y_a .
$$
It is perpendicular to the five symbols here and pairs to $-1$ with every other line symbol. In particular it survives in the quotient. The star $d_i$ obtained by omitting $i$ negates the span of $l$ and the other three points and fixes $\delta_L$. For the first assertion one may multiply the four reflections and cube, or use the central inversion of $D_4$. Hence
$$
y_i d_i=2\delta_L-y_i .
$$
The commutator with the pair $P_iP_j$ for $j\ne i$ is $q_i=d_iP_i d_iP_i$ since $d_i$ commutes with $P_j$. It fixes all point symbols except $y_i$, and
$$
y_i q_i=y_i+4\delta_L\ne y_i .
$$
Consequently all thirteen commutators differ, whichever line is used at each point. In particular the local powers, the commuting lines and rotation cannot by themselves prove one comparison. The argument only needs the five symbols of a line and one more line to detect the discrepancy.

One can put the identity for all the given stars and $z$ on this example. One can also append it to the reference action with those identity choices on the added summand. Then the nontrivial central sign on the reference summand survives, as do the abstract point and star relations, the three prescribed star commutations and the rotation. But the bit module has changed.

## Why the example cannot just be inserted in the even summand

In the specified space $E$, a vector having the point character of $y_i$ is fixed by the given star $s_i$. Indeed the signs on a short label are its commutator readings against the bit operations. In coordinates given by the point pairs and stars with indices 1 through 12, their two binary readings have zero dot product, since the short label squares to one. For a single point $i\ne0$ this says that the reading at $s_i$ is zero. Rotation gives the statement at zero as well. The symmetric summand has trivial point character.

Suppose that a submodule inside $E$ for the point pairs and line moves had the displayed reflection action. We need not suppose the given stars preserve that submodule. On any line $N$ where $i$ is a nonanchor, $s_i$ commutes with the move for $N$ and with the point pairs on $E$. It therefore fixes $y_iP_iN=-y_i-l_N$. It fixes every projection of that vector onto a point character. The projection onto the character of any other $y_j$ with $j\in N$ is a nonzero multiple of $y_j$, because the point symbols are orthogonal, $(l_N,y_j)=-1$, and the component perpendicular to all of them has trivial point character.

Now fix $j=1$. For any $i$ except $0,5,11$, the point $i$ either equals 1 or is a nonanchor on its joining line with 1. Hence $y_1$ would have to be positive under all the given stars except possibly these three. But none of the 84 short labels of the point character at 1 has negative-star set contained in $\{0,5,11\}$. This is checked directly in [the script](obstruction.py). Thus no such copy is contained in $E$. This last argument makes no claim about copies mixing $E$ and $T$.
