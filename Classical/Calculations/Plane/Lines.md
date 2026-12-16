# What the transported star commutators force on all thirteen lines

*AI-generated classical proof proposal · 16 December 2026 · For independent review*

[Previous step](CalculatedSign.md) · [Next step](TensorStars.md) · [Coordinate checks](lines_check.py)

Let the formal point and line switches satisfy the incidence Coxeter relations of the plane of order three. Only even words have to act on the given space, as explained in §2 of [StarRecovery](StarRecovery.md). For an even point mask $A$ write $p_A=\prod_{a\in A}P_a$. Write $g^h=h^{-1}gh$ and $[g,h]=g^{-1}g^h$.

For any point $i$ on a line $M$ put

$$
e_i(M)=(P_a M P_b P_c)^3,\qquad \{a,b,c\}=M\setminus\{i\}.
$$

This is the central inversion of its four-node $D_4$, independent of the ordering of the leaves. Thus it is an involution, allowing the identity. It commutes with all point switches except possibly $P_i$, and with every line switch through $i$. Indeed a different line through $i$ misses $a,b,c$. We use these commutations only in even words.

## Input and conclusion

Put $D=\{0,1,3,9\}$ in cyclic coordinates. The transported stars are $d_i=e_i(i-1+D)$, one per point and one per line. Assume the conclusion of the [commutator calculation](CalculatedSign.md) for them,

$$
[d_i,p_A]=z^{[i\in A]}
$$

where $z$ is the given central bit sign, an involution commuting with all $p_A$. In fact only the commutator for one pair containing $i$ is needed for each $d_i$, since it commutes with every pair avoiding $i$.

For any line $M$ and any $a\in M$ let $t_M=z^{P_a M}$. This is independent of $a$ since all point pairs fix $z$. Then

* $z$, $t_M$ and $z^{M P_a}$ commute and multiply to one.
* Every one of the 52 local stars satisfies $[e_i(M),p_A]=z^{[i\in A]}$ and commutes with $z$.
* The four stars calculated on a given line commute, with product $z t_M$.
* **Every local star commutes with every $t_H$**, even if its omitted point is off $H$. In particular the thirteen $t_H$ commute with one another.

Once the stated commutator is available, the following steps use only incidence and the central sign. They need no product of the thirteen $d_i$, given infinity stars or multiplicity data.

## 1. The missing cube at the anchor

Fix $a\in M$, let $x=P_aM$, and write $p_b=P_aP_b$ relative to this anchor. If $b\in M\setminus\{a\}$ then $p_b x=P_bM$ commutes with $d_a$. Since $p_b^{d_a}=z p_b$, this gives

$$
x^{d_a}=z x,\qquad 1=(z x)^3=z z^{x^{-1}}z^x .
$$

Thus $v_M=z^{x^{-1}}=z t_M$, with the three factors commuting since they are involutions. This proves $c=1$. The same argument using $b$ as anchor gives $z^{M P_b}=z t_M$, so $p_b$ fixes $v_M$ and $t_M$. For $f\notin M$, $p_f$ inverts $x$, hence interchanges $t_M$ and $v_M$. Altogether

$$
t_M^{p_A}=z^{|A\cap M|} t_M .
\tag{1}
$$

## 2. Four stars on one line

Label the points of $M$ locally by $0,1,3,9$, with the transported star on this line at $1$. Take $x=P_0M$. Use the faithful affine $D_4$ realization from [CycleFreedom, §1](CycleFreedom.md). The five mirrors in Euclidean four-space are

$$
P_0:u_1+u_2=1,\quad P_1:u_1=u_2,\quad P_3:u_3=u_4,\quad P_9:u_3+u_4=0,\quad M:u_2=u_3 .
$$

Write $\epsilon_j$ for the standard basis vectors and $\alpha_i$ for the normals $\epsilon_1+\epsilon_2,\epsilon_1-\epsilon_2,\epsilon_3-\epsilon_4,\epsilon_3+\epsilon_4$ in that order. The stars $e_i=e_i(M)$ invert about the respective centers

$$
w_0=0,\qquad w_1=\epsilon_1,\qquad w_3=(1,1,1,-1)/2,\qquad w_9=(1,1,1,1)/2 .
$$

For $b\ne i$ on this line, $[e_i,P_iP_b]$ translates by $2(w_i P_i-w_i)=\pm2\alpha_i$, since $P_b$ fixes both centers. The translation for $i=1$ evaluates to $z$. The word $M P_1P_i M=x^{-1}(P_1P_i)x$ takes $\alpha_1$ to $\pm\alpha_i$ by its linear part. It centralizes $z$ by (1), since $P_1P_i$ fixes $v_M$. Hence **each** translation by $\pm2\alpha_i$ evaluates to $z$. This gives all the claimed point commutators. Each star inverts every translation, so it commutes with the image $z$.

Now $[e_0,e_i]$ translates by $4w_i$. For $i=1,3,9$ these vectors are $2(\alpha_0+\alpha_1),2(\alpha_0+\alpha_3),2(\alpha_0+\alpha_9)$ respectively. They evaluate to $z^2=1$. As the $e_0 e_i$ are translations, all four stars commute in the representation. Their ordered product $e_0e_1e_3e_9$ translates by $2(1,0,0,1)$. The linear part of $M P_0 P_1 P_3$ takes $\alpha_1$ to $-(1,0,0,1)$. Consequently

$$
\prod_{i\in M} e_i(M)=z^{x^{-1}P_1P_3}=v_M=z t_M .
\tag{2}
$$

Only identities between even words of the affine Coxeter group have been evaluated here.

## 3. A five-letter calculation across an intersection

Take different lines $M,H$ with intersection $k$. The star $e_k(M)$ commutes with $z$ and $P_a H$ for $a\in H\setminus\{k\}$, hence with $t_H$. For $i\in M\setminus\{k\}$ let $a,b$ be the other two points of $M$. Use the finite $D_5$ diagram with the following simple reflections in the even signed permutation model,

$$
H=(12),\qquad P_k=(23),\qquad M=(34),\qquad P_a=(45),\qquad P_b=\text{signed }(45).
$$

The last swap negates both letters as it exchanges them. Write $r_{uv}$ for negating letters $u,v$, so $r_{45}=P_aP_b$. In these coordinates $e_i(M)$ negates $2,3,4,5$.

First $z$ commutes with $r_{45}$ and with $r_{35}=M P_aP_b M$. For the second assertion insert $P_kP_k$ on both sides of $P_aP_b$ and use (1), since $P_aP_b$ fixes $v_M$. Conjugating $r_{35}$ by $P_kP_a=(23)(45)$ gives $r_{24}$, which therefore also commutes with $z$. The edges $45,35,24$ connect $2,3,4,5$. Thus $z$ commutes with all even sign changes avoiding letter 1.

Conjugate this last statement by $P_k H$ and $H P_k$. The two conjugated signs $z^{P_k H}$ and $z^{H P_k}$ commute with the even sign changes avoiding letters 2 and 3 respectively. Both commute with $r_{14}$, and by §1 their product is $z$. This adds the edge $14$, so $z$ commutes with **all** even sign changes. This sign subgroup is normalized by $P_k H$, hence $t_H=z^{P_k H}$ commutes with all of it as well, including $e_i(M)$.

The case $M=H$ follows from §2. Equation (2) now proves $[t_M,t_H]=1$ for every pair.

## 4. The remaining freedom on the tensor space

For every point $i$ set

$$
b_i=\prod_{H\ni i}t_H,\qquad A_i(M)=e_i(M)b_i,\qquad B=z\prod_H t_H.
$$

All products defining $b_i$ commute. The four lines through $i$ meet $i$ four times and every other point once. Thus (1) gives $[b_i,p_A]=z^{[i\in A]}$ for even masks. Each $A_i(M)$ is an involution commuting with $z$, every $p_A$ and every $t_H$. Counting intersections in the dual plane and using (2) gives

$$
\prod_{i\in M} A_i(M)=B .
$$

On the tensor space $T$ the point characters are binary masks of thirteen bits up to complement, each with multiplicity 24. Equation (1) says that $t_H$ adds the mask of $H$. The thirteen masks span the even words, with only the all-lines relation. Indeed their binary Gram matrix has zero diagonal and ones off the diagonal, of rank twelve. The masks themselves sum to zero. Thus products of the $t_H$ transport the trivial point character space to every other one. Every $A_i(M)$ on $T$ is determined by its restriction to that single 24-dimensional space. The restriction is orthogonal when the original action is isometric. The same holds for $B$, which also commutes with the given rotation.

Stars at the same point commute across lines since their defining diagrams are disjoint and mutually commuting. For different $i,j$ the stars $e_i(M),e_j(H)$ commute whenever $i\in H$ or $j\in M$. For example, if $i\in H$, then $e_i(M)$ commutes with the flag $P_a H$ for $a\ne i$, and conjugates the remaining leaf pair by a factor $z$ if it contains $i$. For $g=P_a H P_bP_c$ with $a,b,c$ on $H$, one has $z^g=t_H$ and $z^{g^{-1}}=v_H$ by (1), so $(zg)^3=g^3$. This proves the assertion after taking the cube. The same commutations hold for the $A_i(M)$.

For the full space the remaining case for two local stars is the diagram of affine type $D_6$ where the intersection appears in both stars. Commuting with the product of the four stars on another line does not by itself prove commutation with each factor. The [tensor argument](TensorStars.md) avoids that case by first comparing the three nonanchor stars at a point, then choosing a convenient line to test commutation.
