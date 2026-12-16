# Recognizing the stars from their bit action

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

[Which signs are intended?](Signs.md) · [Application to the singleton cycles](CycleFreedom.md)

The [common basis calculation](CycleFreedom.md) uses four specific matrices for the star words. Here is a weaker hypothesis that suffices. Ask only that these four words belong to the given group of bit operations. We do not prescribe which elements they are. We retain the three local commutations with the given infinity stars.

**Claim.** Each star word is then its prescribed signed matrix. This also gives the same answer on every line through the omitted point, and the product of all thirteen recovered stars is the identity. No product relation, transport of star words between different lines through a point, prescribed singleton cycles, or orbit minimality enters the proof.

This still assumes the bit group and three local commutations. We assume membership separately. The [later argument](EvenStars.md) derives the exact stars from the ordered product and the other hypotheses. We do use the known product identity for the given bit operators.

## 1. The input

Use the point pairs $p_i=P_0P_i$, the given stars $s_i$, their group $\widehat Q$ of signed bit operations, its nontrivial central involution $z$, and the rotation $U$ from [FromFlag.md](FromFlag.md). For an even set $A$ of points write $p_A=\prod_{i\in A}p_i$. The point-pair notation includes $p_0=1$. We have

$$
 [s_j,p_A]=z^{[j\in A]},\qquad
 \prod_{i=0}^{12}s_i=1.
$$

The $s_i$ commute with one another. Every bit operation has the form $z^\delta p_A \prod_{j\in J}s_j$ for some even $A$, with $J$ defined up to complementation. These facts follow directly by writing the twelve translation and phase pairs in the flag coordinates.

Use $D=\{0,1,3,9\}$ and $g^h=h^{-1}gh$. For the unknown $x=P_0L_0$ require the local powers $(p_i x)^3=1$ for $i\in D$, $(p_i x)^2=1$ for $i\notin D$, the commutations $[s_i,x]=1$ for $i\in D\setminus\{0\}$, and the twelve line comparisons

$$
 x^{-1}p_{-j}x^{U^j}=(x^{U^j})^{-1}p_{-j}x\qquad(1\le j\le12).
$$

For each $i\in D$ write $a<b<c$ for the other three points. The additional condition under examination is

$$
 d_i=(p_a x p_b p_c)^3\in\widehat Q.
$$

We will show $d_i=s_i$.

## 2. Why incidence calculations apply

The switches $P_i,L_j$ are formal involutions. It suffices that their even words act on the given space. To see this, attach to every node $v$ the proposed matrix $g_v$ for the product $P_0 v$. Thus

$$
 g_{P_i}=p_i,\qquad g_{L_j}=p_{-j}x^{U^j}.
$$

These satisfy $(g_u^{-1}g_v)^{m_{uv}}=1$ for all distinct nodes, where $m=3$ on incidence edges and $m=2$ otherwise.

* Point pairs commute and square to one.
* For a point and a line, $p_i p_{-j} x^{U^j}=(p_{i+j}x)^{U^j}$ by the rotation rule.
* For two lines, the given comparison says exactly that $g_{L_0}^{-1}g_{L_j}$ equals its inverse. Every ordered pair of distinct lines is a rotation of such a pair. Indeed $g_{L_h}^{-1}g_{L_{h+j}}=(g_{L_0}^{-1}g_{L_j})^{U^h}$.

Now take the abstract group on letters $g_v$ with just those relations and $g_{P_0}=1$. Inversion of each generator gives an automorphism, since $g_u g_v^{-1}$ is conjugate to $(g_u^{-1}g_v)^{-1}$. Adjoin an involution $t$ realizing it and set each formal switch equal to $t g_v$. The incidence presentation holds, and every even word in the switches is in the original abstract group. Thus any identity of even words deduced from incidence can be evaluated on our matrices. No extra involution is needed on the matrix space.

For a line $L$ let its **anchor** $o$ be the point such that $P_o L$ is the rotated copy of $x$. Explicitly $o=-j$ for $L=L_j$. Set $x_L=P_o L$. For every nonanchor point $h$ on $L$ we have $[s_h,x_L]=1$ by rotation of the given commutations.

## 3. The central sign cannot fix or invert a flag

Choose a nonanchor $h$ on $L$ and set $u=P_oP_h$ and $X=x_L$. Then

$$
 X^3=(uX)^3=1,\qquad (zuX)^3=1.
$$

The last relation follows by conjugating the previous one by $s_h$. Since $z$ commutes with $u$ and is nontrivial, it cannot commute with $X$.

Suppose it inverts $X$. Then $z$ normalizes $H=\langle u,X\rangle$, and the last cube forces $z\in H$ by taking the quotient of $\langle H,z\rangle$ by $H$. But $(uX)^3=1$ shows that the three conjugates of $u$ by powers of $X$ multiply to one in a suitable order. As they are involutions they generate a normal elementary abelian 2-group. The quotient of $H$ by this subgroup is cyclic of order three, since $X\ne1$ by $u\ne1$. No inner automorphism can invert $X$ in that quotient. This proves the assertion.

## 4. A star has no extra point factor

Fix $i\in D$ and write $d=d_i$. Its word in formal switches is $(P_a L_0 P_b P_c)^3$. The switches of this four-node diagram form a quotient of the Coxeter group of type $D_4$. The cube is the central inversion, as one can see in the [even signed permutation model](https://www.math.uni-bielefeld.de/~acarneva1/oddL.pdf#page=3). Hence $d$ commutes with each of the four switches. Every point outside $L_0$ commutes with all four switches as well. And any other line $L$ through $i$ misses $a,b,c$, so also commutes with all four switches.

In particular $d$ commutes with every point pair excluding $i$. It also commutes with $P_k L$ for every $k\ne i$ and every line $L$ through $i$. These are all even-word identities.

Write $d$ as a bit operation. Commutation with every point pair excluding $i$ forces the star subset to be constant off $i$ in its indicator vector. By complementation we can write

$$
 d=z^\delta p_A s_i^\tau,\qquad |A|\text{ even},\qquad
 \delta,\tau\in\{0,1\}.
$$

Let $L$ be any line through $i$ and $o$ its anchor. For any nonanchor point $h$ on $L$, choose another nonanchor point $k$ distinct from $i,h$. This is possible since $L$ has three nonanchor points. Both $d$ and $s_h$ commute with $P_k L$. For $s_h$ this follows by writing $P_k L=(P_kP_o)x_L$ with $h\ne k,o$. Consequently $[s_h,d]=z^{[h\in A]}$ commutes with $P_k L$. Section 3 excludes this for $z$, since $z$ already commutes with $P_kP_o$. Thus $A$ misses all three nonanchor points on $L$.

Now take $L$ through $i$ with $o\ne i$. Both $d$ and $s_i$ commute with $x_L$. Therefore $z^\delta p_A$ also commutes with $x_L$. The even product of point switches $p_A$ fixes $x_L$ by conjugation if $o\notin A$, and inverts it if $o\in A$. Indeed all its other points miss $L$, and $P_o$ inverts $P_o L$. Section 3 rules out $\delta=1$ in either case. It follows that $o\notin A$ as well, since $x_L$ has order three.

There are three lines of this kind through $i$. On the fourth the anchor is $i$ itself, which was already excluded from $A$ as a nonanchor on the other three. The four lines cover the plane. Thus $A=\varnothing$ and $d=s_i^\tau$.

## 5. One more line excludes the identity

Add any second line through $a$ to the four-node diagram defining $d$. It meets $L_0$ only at $a$. This gives the diagram of type $D_5$, with two short arms ending at $b,c$.

In the [even signed permutation model](https://www.math.iitb.ac.in/~swapneel/Shuffle.pdf#page=33) on five letters use successive swaps $12,23,34,45$ for the added line, $P_a,L_0,P_b$, respectively. Use the signed swap of $4,5$ for $P_c$, negating both letters. The word $d$ negates letters $2,3,4,5$. Its conjugates by even permutations negate every four-element subset. The products of two such conjugates give every two-letter sign change, including $P_bP_c$. These conjugations use even words in the diagram, so the same implication holds on the matrices.

For explicit even conjugators, write $J$ for the added line and take $g=J P_a L_0 J$ and $h=J P_a L_0 P_b$. These take 1 to 4 and 5 respectively. Thus $d^g d^h=P_bP_c$.

If $d=1$ then $P_bP_c=1$, contradicting the independent point operations. Hence $d=s_i$. Permuting the three leaves of a star leaves its central inversion unchanged. Rotating the four recovered words therefore gives the specified stars on all lines, including their product relation. This finishes the claim under the stated membership hypothesis.
