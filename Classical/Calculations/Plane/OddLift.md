# Two words lifted from the diagram

Take one involution for each point and each line. Impose the incidence Coxeter relations and deflate all induced twelve-cycles. In other words, the twelve successive generators of such a cycle are images of $(0,1),(1,2),\ldots,(11,0)$ in $S_{12}$. This is the operation of [Conway and Simons](https://doi.org/10.1006/jabr.2000.8494). We use the relations alone. The argument works even if the whole quotient collapses. It proves equalities on labelled generators, leaving the size and faithfulness of the action open.

Form these two lists of nodes.

$$
\begin{aligned}
C&=(P_7,L_6,P_8,L_5,P_9,L_4,P_5,L_{11},P_2,L_{12},P_1,L_2),\\
A&=(P_0,L_3,P_6,L_{10}).
\end{aligned}
$$

Write $B[k]$ for the product of the first $k$ entries in a list. Define the word

$$
g=C[11]A[4]A[3]A[2]A[1].
$$

Let $g_j$ be the same word with $P_r$ replaced by $P_{r-j}$ and $L_s$ by $L_{s+j}$ modulo 13. This relabelling just edits subscripts.

**The 126-letter word $u=g_0^3g_{11}g_7g_3$ acts by conjugation as $P_i\mapsto P_{i-1}$ and $L_i\mapsto L_{i+1}$. The 63-letter word $b=g_8g_{10}g_4$ acts as $P_i\leftrightarrow L_i$.** Use $x^g=g^{-1}xg$. The proof below is reproducible with [odd_lift.py](odd_lift.py), using standard Python alone.

## Checking the 21-letter step

The cycle $C$ and path $A$ commute with each other. The symmetric groups $S_{12}$ and $S_5$ therefore suffice for calculating on these 16 generators. The first factor rotates $C$ by one place and the second reverses the path $A$. The candidate extension $\tau$ exchanges colors. Its line subscripts on $P_0,\ldots,P_{12}$ and its point subscripts on $L_0,\ldots,L_{12}$ are respectively

$$
(10,12,11,9,1,4,3,2,6,5,7,8,0),\qquad
(4,3,1,6,9,8,7,11,10,12,0,5,2).
$$

Checking the incidence matrix shows that this is a diagram automorphism.

For each of $x=P_3,P_4,P_{12},L_0,L_1,L_9$ find a free twelve-cycle comprising $x$, $y=\tau(x)$ and ten nodes of $C\cup A$. Write it as $x,B,y,F$ in cyclic order. The two paths from $x$ to $y$ give $h=B F^{\mathrm{rev}}$, products of their interior nodes ordered from $x$ to $y$. In this cycle's $S_{12}$ we have $x^h=y$. To check $x^g=y$ it suffices that $h g^{-1}$ commutes with $x$.

For this last check delete all neighbors of $x$ from the generating transpositions of each of the original $S_{12}, S_5$. The transpositions left generate the full symmetric group on each connected block of letters. The script checks that $h g^{-1}$ preserves each such block. Thus it is a product of generators commuting with $x$. This proves the required identity in the quotient, regardless of additional relations there.

Each of the four remaining nodes $P_{10},P_{11},L_7,L_8$ belongs to a free twelve-cycle whose other eleven nodes were settled above. In a deflated cycle the twelfth transposition is a word in the other eleven. Conjugate this word by $g$ and apply the same identity in the cycle relabelled by $\tau$. This completes all 26 checks. Composing the resulting permutations after the indicated subscript shifts proves the assertions for $u$ and $b$.

## Why the other projection reverses the three gaps

Set $x=P_0L_0$. Then $x^b=x^{-1}$ by the label action alone. Also $u^b$ and $u^{-1}$ act identically by conjugation on the generators, hence differ by a central element. In a centerless realization they agree. The 126-letter word has thirteenth power central for the same reason. If the labels remain distinct in a centerless realization, its order is exactly 13.

In a centerless wreath-square realization with the generators in the swapping coset, $b$ is odd and exchanges the two components up to inner conjugacies. Thus on passing from one projection to the other the order of

$$
u^a x u^r x u^s x
$$

equals the order in the original projection with $r$ and $s$ interchanged. Indeed, invert each letter and read the resulting word as a cyclic shift of the inverse of the reversed product. In particular the sets of prime divisors obtained by varying $r,s$ at fixed $a$ agree. Individual cells can change. The orientation test in [Signs.md](Signs.md) specifies the component without consulting any of these orders.
