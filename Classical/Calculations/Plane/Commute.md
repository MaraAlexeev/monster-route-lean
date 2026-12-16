# Five shifts eliminate the exceptional cubes

*AI-generated classical proof proposal · 16 December 2026 · For independent review*

The input is [the local and line equations](CalculatedSign.md#1-statement-and-assumptions) **before** the one-pair comparison. Keep the given bit operators, rotation and three local star commutations. No product or comparison between calculated stars will be used.

For a line $M$ with anchor $o$, put

$$
x_M=P_o M,\qquad t_M=z^{x_M},\qquad v_M=z^{x_M^{-1}},\qquad c_M=z t_M v_M.
$$

**Claim.** All thirteen $t_M$ commute and $c_M=1$ on every line. In particular $t_M$ has exactly the prescribed commutators with all point pairs. In the notation of [RowSigns](RowSigns.md), every cube has $c=1$, even the 22 cubes where the local dimension count alone leaves room for an exception.

## 1. Two lines and two points

Use right actions and $g^h=h^{-1}gh$. To discuss two lines $M,H$ at once, choose a point $f$ off both. In this section a switch $V$ denotes the even word $P_f V$ in the original switches. These words are involutions with the original incidence relations, since $P_f$ commutes with every switch used. This follows from the [even-word argument](StarRecovery.md#2-why-incidence-calculations-apply). Denote the two line operations by $m,h$ and the point operation at $a$ by $u_a$. In particular $mh=hm$ and $t_M=z^m$, since all point pairs commute with $z$.

By [the local calculation](RowSigns.md#2-count-three-signs-at-once), $z,t_M,v_M$ are commuting involutions, $c_M$ commutes with every point pair and with $x_M$, and

$$
t_M^{u_a}=
\begin{cases}
t_M & a\notin M,\\
z t_M & a\in M,\ a\ne o,\\
z c_M t_M & a=o .
\end{cases}
$$

Indeed $u_o$ inverts $x_M$ and interchanges $t_M,v_M$, while $P_o P_a$ for a nonanchor $a$ on $M$ takes $t_M$ to $c_M t_M$.

Choose a nonanchor $a$ on $M$ off $H$ and a nonanchor $b$ on $H$ off $M$. Set $d=z^{mh}=z^{hm}$. Then $u_a$ commutes with $h$ and $u_b$ with $m$, so

$$
d^{u_a}=t_H d,\qquad d^{u_b}=t_M d .
$$

Conjugate in both orders. The point operations commute, giving

$$
z t_H t_M d=d^{u_a u_b}=d^{u_b u_a}=z t_M t_H d .
$$

Cancellation proves $[t_H,t_M]=1$.

Now $c_M=z t_M t_M^{u_o}$. For $H\ne M$ its anchor differs from $o$, so $t_H^{u_o}$ is $t_H$ or $z t_H$. Both commute with $t_M$. Thus $c_M$ commutes with $t_H$ as well as $t_M$. Since each $c_M$ commutes with all point pairs, this same expression shows all $c_M$ commute with each other.

## 2. Five independent shifts

Rotate the line under examination to $D=\{0,1,3,9\}$. If $c_D$ has a negative space on the tensor summand $T$, take a common nonzero eigenspace there for all the $c_M$ where $c_D=-1$. It is preserved by all $t_H$ and all point pairs. Decompose it further by point characters. These characters are thirteen binary readings up to simultaneous complementation, with $P_iP_j$ reading the difference of bits $i,j$.

Since $z=-1$ on $T$, the formula of §1 says $t_M$ shifts the character by the indicator of $M$, with its anchor deleted precisely if $c_M$ acts negatively on this common space. To apply that formula on a single line we can choose any outside point $f$, since the pairs $P_fP_a$ generate the point operations.

Retain just the nine readings off $D$, up to complementation. They are exactly the cube indices of [RowSigns §2](RowSigns.md#2-count-three-signs-at-once), since the affine point operations read those bits while the three infinity operations vary only the remaining bits. [A single transversal](BadCubes.md) also suffices if we use the shape of the exceptions. For a proof using only their number, the following shifts are independent for **every** choice of the unknown signs.

| Line | Required bits off $D$ | Optional bit |
|:---|:---|:---|
| $D+1$ | $2,4,10$ | |
| $D+3$ | $4,6,12$ | |
| $D+9$ | $5,10,12$ | |
| $D+2$ | $5,11$ | $2$ |
| $D+4$ | $5,7$ | $4$ |

No sum can be all ones since bit 8 is absent. In a sum giving zero, bits 11 and 7 force the last two coefficients to vanish. Bits 2, 6 and 5 then force the first three to vanish.

Five independent shifts carry any occupied character into **32 distinct cubes**. Yet [the cube count](row_signs.py) allows a negative $c_D$ in at most **22**. This proves $c_D=1$ on $T$. On the remaining summand the only possible negative patterns of $c_D$ are $+-+$ and $++-$ for $(z,t_D,v_D)$. The move $x_D$ cycles each to a pattern with negative $z$, already excluded. Hence $c_D=1$ everywhere. Rotation gives the same result on every line.

## 3. What follows without identifying a star

We have shown
$$
t_M^{p_A}=z^{|A\cap M|} t_M
$$
for all even point masks $A$. Also every calculated star $e_i(M)$ commutes with $z$: use an expression $(P_a M P_bP_c)^3$ with $a,b,c$ on $M$. The word inside the cube cycles $z,t_M,zt_M$. The same-line commutation with $t_M$ follows from the same cycle. The [five-letter argument](Lines.md#3-a-five-letter-calculation-across-an-intersection) now shows every $e_i(M)$ commutes with every $t_H$. Its proof up to this commutation uses only the displayed point law, $c_H=1$ and the commutation of stars with $z$.

These statements leave open the commutator of a calculated star with the point pair containing its omitted point.
