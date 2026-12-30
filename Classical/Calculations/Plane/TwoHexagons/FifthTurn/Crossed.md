# Four colors, two orders

[The switch formulas](FromThreeStrings.md) · [Overview](Cancellation.md) · [The earlier ten inputs](Forward.md) · [The two odd readings](DoublyOdd.md) · [Check the changes of basis](Crossed.py)

Draw four dots and set one apart. Give the other three a plus sign and the lone dot a minus sign. A nonconstant binary character puts two pluses and two minuses on the four dots, with a plus on the lone dot. So the sum on the three ordinary dots is $-1$, just the contribution of the lone dot with its sign reversed.

This explains why a move with three possible intermediate colors can agree with a move with just one. The same count determines the off-diagonal entries of the reflection on eight cards.

**Result.** In the [three-string construction](FromThreeStrings.md), the two point switches commute on all 69,888 short labels with nonzero shared reading and at least one even reading. This covers eight of the [ten inputs](Forward.md#the-ten-remaining-inputs). The [other two inputs](Rectangles.md), $(24,0)$ and $(16,8)$, have zero shared reading. The proof uses a computer to identify local coordinates for each switch and to transport the result by the nine common symmetries. The comparison of the two orders in those coordinates is by hand.

## What to draw

Take the paired tensor bases $u_{ij},v_{ij}$ from [the odd calculation](DoublyOdd.md#four-copies-of-the-same-transform), now on **the other cards**, with $\chi=q$. We relabel $i,j$ as $\alpha,\beta$ to reserve $i,j$ for rows and columns. It suffices to treat $k=1,1191,7$. Each has $s=1$. The first two use sixteen cards, and the last uses eight. The normalized change of basis $F$ is unchanged in form. On sixteen it is a binary Fourier transform in both indices. On eight it is a binary Fourier transform on the first index and a reflection $R_8=I-\mathbf1\mathbf1^{\mathsf T}/4$ on the second. The derivation in the odd calculation uses only the tensor bases and applies to either choice of cards.

The active coordinates for each of the four tensor spaces $N_{\alpha\beta}$ are the same. We will give two orthogonal matrices $H,G$ with

$$
F=HG^{\mathsf T}.
$$

Thus $H^{\mathsf T}u_{\alpha\beta}$ and $G^{\mathsf T}v_{\alpha\beta}$ are the **same** basis, writing lists of vectors as columns. Each new coordinate corresponds to a place on a board. For a place in row $i$ and column $j$ there are two signs, $d_j$ and $g_i$.

Call a short vector OE if its readings are odd at $V$ and even at $W$. Define EO and EE in the same way. For each place on the board we get the following diagrams. An edge exchanges two unit vectors with positive sign.

~~~text
      N00                N10 ── V ── OE₀               N01
                                                         │
                                                         W
                                                         │
                                                        EO₀

                         N11 ── V ── OE₁
                          │           │
                          W           W
                          │           │
                         EO₁ ── V ── EE crossing
~~~

Where no $V$ edge is drawn, $V$ multiplies by $d_j$. Where no $W$ edge is drawn, $W$ multiplies by $g_i$. The two orders therefore agree throughout the diagrams. There is one more EE vector per place. Its row and column moves will require the four-dot count.

### How to check a diagram

In the original $u$ coordinates take the images $u_{1\beta}V$ as the OE basis for $\beta=0,1$, then change basis by $H^{\mathsf T}$. On the other side use $v_{\alpha1}W$ and $G^{\mathsf T}$ for EO. Each original vector here is just a sum or difference of two signed shorts divided by $\sqrt2$. At $\alpha=0$ the two terms in $u_{0\beta}$ have the same $V$ sign $d_j$. Likewise for $v_{\alpha0}$ under $W$ with sign $g_i$. This is why we can separate the two diagrams on each side.

Pair EE labels by keeping the first mask and adding a fixed mask to the second. Use normalized sums and differences, up to a common choice of sign for each vector in the two frames.

| $k$ | Mask to add | EE crossing | EE residual |
|---|---:|---|---|
| 1 | 1190 | sum | difference |
| 1191 | 1185 | sum | difference |
| 7 | 1184 | difference | sum |

The [local check](Crossed.py) converts the single 64-by-64 blocks to these paired coordinates. The following are exactly the facts checked, together with the support, tensor signs, and completeness of the pairs.

* $W$ on the original OE₀ list has the matrix $H\operatorname{diag}(g_i)H^{\mathsf T}$. The analogous $V$ on EO₀ has $G\operatorname{diag}(d_j)G^{\mathsf T}$. We give explicit entries below.
* $W$ sends the original OE₁ list to the EE crossing list by $H$. The other switch sends the original EO₁ list there by $G$. The signs of the crossing vectors are fixed by the first list and tested on the second.
* Both switches preserve the EE residual list as a space and have the matrices below in a common choice of signs. To choose signs, start at one place and propagate along the nonzero entries of the prescribed matrices. Check every entry including those outside the propagation tree.

These local identifications are substantive. In particular, changing signs differently in the two frames could spoil the common square. The program never applies either product of point switches. It checks a more detailed description of each switch separately.

## A square board for $k=1,1191$

Use $E$ for the even triples, a two-dimensional binary space with dot product. Put $X=E\oplus E$. Take $L=M=I$ at $k=1$. At $k=1191$ take

$$
L=\begin{pmatrix}1&1\\1&0\end{pmatrix},
\qquad M=\begin{pmatrix}0&1\\1&1\end{pmatrix}.
$$

In both cases $LM=I$. For a symmetric binary matrix $B$ put

$$
Q_B(x)=B_{11}[x_1\ne0]+B_{22}[x_2\ne0]+B_{12}x_1\cdot x_2 .
$$

Label the first basis by bit and card coordinates $(x,C)$ and the second by $(y,D)$ using the even parts of the cards as in the [odd calculation](DoublyOdd.md). The column and row are

$$
j=Lx+C,\qquad i=My+D .
$$

There is one place per cell of this 16-by-16 board. Write $\eta=[k=1191]$. The exponents of the signs $d_j,g_i$ are $\eta+Q_M(j),\eta+Q_L(i)$ respectively.

A row of $H$ is supported on a board column, and a row of $G$ on a board row. Their coefficients at $(i,j)$ are

$$
H_{(x,C),(i,j)}=\tfrac14(-1)^{Lx\cdot i},\qquad
G_{(y,D),(i,j)}=\tfrac14(-1)^{My\cdot j+i\cdot j}.
$$

Both changes are orthogonal by character cancellation. Their overlap is $F$ since the unique intersection contributes the exponent

$$
Lx\cdot i+i\cdot j+My\cdot j=x\cdot y+C\cdot D.
$$

This single intersection explains the relative sign $(-1)^{i\cdot j}$.

Within a column the entry of $H\operatorname{diag}(g_i)H^{\mathsf T}$ is $(-1)^{\eta+Q_L(x+x')}/4$. Complete the square in $i$ by adding $x+x'$. The sum of the sixteen signs of $Q_L$ is four. For $I$ it is $(-2)^2$, and in the other case summing over the second triple leaves only the zero first triple. The same calculation with $M$ gives the other entry $(-1)^{\eta+Q_M(y+y')}/4$ within a row.

**EE residual.** Moving within a column by $W$ has matrix $(-1)^{\eta+Li\cdot i'}/4$ on rows. Moving within a row by $V$ has matrix $(-1)^{\eta+Mj\cdot j'}/4$ on columns. The two moves act on separate indices.

## A board with one or three places per cell for $k=7$

Write $x=(b+w,w)$ and $y=(a+z,z)$ in $E\oplus E$. Divide the eight cards into two groups according to the sign bit $u=k\cdot c$. In each group give the four cards the four names $C\in E$, in increasing mask order. Use $v,D$ for the second card in the same labeling. Here lower-case $v$ denotes a bit. The row is $i=(a,v)$ and the column $j=(b,u)$. The exponents of $d_j,g_i$ are $[b\ne0]+u,[a\ne0]+v$ respectively.

A place has one extra color $t\in E$, subject to

$$
u+v=[t=0].
$$

Thus a cell has three nonzero colors when the bits agree and just the zero color when they differ. Each row and column has sixteen places. The coefficients in a column and a row are

$$
H=\tfrac14(-1)^{w\cdot a+C\cdot t},
\qquad G=\tfrac14(-1)^{z\cdot b+D\cdot t+a\cdot b+u+v}.
$$

Again both are orthogonal. In a fixed column the free variables are $(a,t)$, and in a fixed row they are $(b,t)$. To compute the overlap, $w\cdot a+z\cdot b+a\cdot b=x\cdot y$. The color sum is

$$
\sum_{t:\,[t=0]=u+v} (-1)^{(C+D)\cdot t+u+v}
=4[c=d]-1 .
$$

For equal bits this removes the zero term from a full character sum. For opposite bits only the zero term is present with its sign reversed. After division by sixteen this gives exactly the required bit transform times $R_8$.

Within a column, $H\operatorname{diag}(g_i)H^{\mathsf T}$ has entries

$$
\tfrac14(-1)^{[w\ne w']+[C=C']+u}.
$$

Indeed the sum over $a$ gives $-2$ for $w=w'$ and $2$ otherwise. Since $v=u+[t=0]$, the sum over $t$ apart from $(-1)^u$ gives $2$ for $C=C'$ and $-2$ otherwise. Exchange $(w,C,u)$ for $(z,D,v)$ for the other matrix. The extra column signs in $G$ cancel within each row.

**EE residual.** A move $V$ fixes $(a,v)$ and has coefficient $(-1)^{1+v+b\cdot b'+t\cdot t'}/4$. A move $W$ fixes $(b,u)$ and has coefficient $(-1)^{1+u+a\cdot a'+t\cdot t'}/4$. In either order the factors $(-1)^{a\cdot a'+b\cdot b'}/16$ agree. What remains is

$$
\sum_{r:\,[r=0]=e}(-1)^{(t+t')\cdot r+e},
$$

where one order uses $e=v+u'$ and the other uses $e=u+v'$. If $t=t'$, the color rule gives $u+v=u'+v'$, so the two choices are the same. Otherwise the four-dot count gives $-1$ with either choice.

## What the signs mean

Within this factorization, if the three nonzero colors have weight $+1$, agreeing for distinct colors forces the lone color to have weight $-1$. On the square board the overlap likewise fixes the relative crossing sign. Reversing a basis vector simultaneously in both descriptions is immaterial. This reasoning does not force the original point formulas from the six lines or decide how symmetric matrices attach at $k=0$.

Run `python3 -B Crossed.py` with NumPy and the neighboring Python files. The coverage check uses the nine common signed symmetries to transport the short labels at the three readings to exactly the claimed set. The identification of the local charts still uses finite checks. A shorter hand derivation of those charts would improve this proof.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
