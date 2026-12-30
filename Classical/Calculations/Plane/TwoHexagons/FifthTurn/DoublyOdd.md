# The two odd readings

[Ten-case proof](Forward.md) · [Check the local identities](OddSquares.py) · [Output](Forward.txt)

This proves commutation on all 25,600 short inputs with odd readings at both points, conditional on the checked local tables. Pair two tensor vectors, then take their sum and difference. In those coordinates each of the two possible routes around a square is a product of familiar transforms. The local checks below concern single labels, single signs, and the six unchanged bits. The matrix identities follow by summing characters. We use right actions throughout.

## The four readings to keep

Take the points $v,w$ with switches $V,W$. In the numbering of [the construction](FromThreeStrings.md), the two exclusive triples are

$$
A=(3,6,9)=584,\qquad B=(4,8,11)=2320.
$$

Write $\Delta=A+B$ for the six changed bits, $k$ for the reading on the other six, and $s=k_n$. Use the same physical line names in both frames, so the second card set is $\tau^{-1}\mathcal C$. Let $C_0$ denote the eight shared cards missing $\Delta$. Put

$$
h=\#\{c\in C_0:k\cdot c=1\},\qquad q=h/2\pmod 2.
$$

The nine common outside symmetries of [the fast comparison](FromThreeStrings.md#the-decisive-comparison) commute with both switches. They are signed permutations of the short basis. They preserve oddness at each point, since in either frame an odd short is exactly one sent into the tensor space. The seven nonblank shared cards sum to zero, and choosing the six reading bits gives all even subsets of those seven cards as the negative signs. The orbit check groups the 64 readings as follows. It acts on the actual doubly odd labels, so the count also checks coverage within each reading.

| $h$ | Representative $k$ | Readings covered |
|---:|---:|---:|
| 0 | 0 | 1 |
| 4 | 7 | 35 |
| 2 | 1 | 21 |
| 6 | 1191 | 7 |

Thus it suffices to prove the assertion on all doubly odd short inputs above these four $k$. We need no transport rule for the auxiliary coordinate bases used below.

For a first-frame card $c$, put $\chi=[c\cap\Delta\ne\varnothing]$. Its restriction to $B$ has parity $\chi$. Write $p(a)=a\cdot t(a)$. The first local identities, checked from the offset on each mask, are

$$
t(a)\cdot B=q+s,\qquad p(a+B)+p(a)=q,
$$

and their counterparts in the other frame with $A,B$ exchanged. Consequently an odd short $(a,b_a(c))$ in the first frame has second parity $s+b_a(c)\cdot B=q+\chi$. Keep precisely $\chi=1+q$. These are the sixteen cards meeting $\Delta$ for $k=0,7$, and the eight shared cards for $k=1,1191$. The same selection holds in the second frame.

## Four copies of the same transform

Let $E$ be the even triples, with binary dot product. Identify the triples using their displayed order. Put $H=E\oplus E$. Complementing each odd triple in the restriction of a mask $r$ to $\Delta$ gives its even part $\bar r\in H$. On the sixteen cards use $C=\bar c$ and $C'=\bar d$ for the first and second card coordinates. Each runs once through $H$. On the eight use the actual cards.

For $i,j\in\{0,1\}$ form the following tensor vectors in the two frames. The second-frame vectors are understood in the same space using the prescribed translation.

$$
u_{ij}(x,c)=
\frac{(-1)^{\chi c\cdot A}}{\sqrt 2}
\sum_{\lambda=0}^1 (-1)^{(s+j)\lambda}
 e_V(k+x+(s+i)A+\lambda B,c),
$$

$$
v_{ij}(y,d)=
\frac{(-1)^{\chi d\cdot B}}{\sqrt 2}
\sum_{\nu=0}^1 (-1)^{(s+i)\nu}
 e_W(k+y+(s+j)B+\nu A,d).
$$

Here $x,y\in H$. The two bases for a fixed $i,j$ span the same cell $N_{ij}$. Indeed, in the six-bit Fourier kernel the exponent is

$$
x\cdot y+(s+i)\nu+(s+j)\lambda.
$$

Summing over $\lambda,\nu$ pairs only matching cells and leaves $(-1)^{x\cdot y}/4$. On the sixteen cards the rephasings cancel $c\cdot A+d\cdot B$ in the card kernel, leaving $(-1)^{C\cdot C'}/4$. Thus the matrix $F$ of inner products, rows in the first frame, columns in the second, is independent of $i,j$. Write $H_4(x,y)=(-1)^{x\cdot y}/4$. Then

$$
F=H_4\otimes H_4\quad\text{on sixteen},\qquad
F=H_4\otimes R_8\quad\text{on eight},\qquad R_8=I-\tfrac14\mathbf1\mathbf1^{\mathsf T}.
$$

The even tensor sign changes by $q+\chi=1$ when $\lambda$ changes. Hence $V$ interchanges $u_{00}$ and $u_{01}$ with a diagonal sign matrix $D$. Likewise $W$ interchanges $v_{00}$ and $v_{10}$ with a diagonal sign matrix $G$.

## The single-label calculation

For a symmetric binary two-by-two matrix $L$ acting on $H$, set

$$
Q_L(x)=L_{11}[x_1\ne0]+L_{22}[x_2\ne0]+L_{12}x_1\cdot x_2.
$$

Its polar form is $x\cdot Ly$, since two different nonzero even triples meet once. Use $J$ for the all-ones two-by-two matrix.

| $k$ | $L$ | $M$ | $r$ | $\epsilon$ |
|---:|---|---|---:|---:|
| 0 | $0$ | $0$ | 0 | 0 |
| 7 | $J$ | $J$ | 1 | 1 |
| 1 | $I$ | $I$ | 1 | 1 |
| 1191 | $\begin{pmatrix}1&1\\1&0\end{pmatrix}$ | $\begin{pmatrix}0&1\\1&1\end{pmatrix}$ | 0 | 1 |

The exponent $d_A$ of $D$ is

$$
\begin{aligned}
r+Q_L(x)+x\cdot C+Q_M(C)&\qquad\text{on sixteen},\\
r+Q_L(x)+k\cdot c&\qquad\text{on eight}.
\end{aligned}
$$

For $G$ exchange $L,M$ and use $y,d$. In particular the constant at $k=7$ includes the card sign. The [local verifier](OddSquares.py) checks these signs and the next two matchings directly from single labels, with no invocation of the two-switch equation. The formulas come from $p(k+x+sA)+(k+x+sA)\cdot c$. The two terms independent of $x$ from the reading and the card contribute $[k=1]$ and $[k=7]$, respectively, in addition to the displayed card function.

Let $P_f$ have its one in row $z$ at column $f(z)$. On sixteen use

$$
f(x,C)=(y,C'),\qquad y=Lx+C,\qquad C'=x+My.
$$

On eight put $f(x,c)=(Lx,\sigma c)$, where $\sigma$ exchanges the two cards with the minority sign $(-1)^{k\cdot c}$ and fixes the other six. Put $\Lambda=(-1)^\epsilon D$. The two short matchings, with rows on the left and columns on the right, are

$$
\langle u_{11}V,v_{11}W\rangle=P_f,\qquad
\langle u_{10}V,v_{01}W\rangle=\Lambda P_f.
$$

Here is how to check these two assertions using a single short label at a time. Take $a=k+x+(s+1)A$, $b=b_a(c)$, and $\mu=b\cdot A$. Exchanging the bits on $\Delta$ gives second reading $\beta=k+y+(s+1)B+\mu A$ and card $d$ specified by $f$. The local formulas give $\mu=d_A+\epsilon$. Replacing $a$ by $a+B$ changes $\mu$ to $\mu+1$ and leaves $y,d$ unchanged. The exponent comparing the two terms for the first matching at $\lambda=0$ is

$$
a\cdot c+\beta\cdot d+
 \lvert a\cap\beta\cap\Delta\rvert+
 \chi(c\cdot A+d\cdot B)+(s+1)\mu.
$$

It is zero modulo two on substitution. The same sign holds at $\lambda=1$, since both card parities on the opposite triple are $\chi$ and the two changes in the exchange exponent cancel. For the second matching the extra exponent is $\lambda+(\lambda+\mu)=\mu$. The crossed matchings vanish by subtraction. This accounts for both short vectors of every pair.

## Why the two orders agree

On $N_{11}$, use the $u$ basis for input and output. Acting first by $V$ and then by $W$ gives $P_f F^{\mathsf T}$. Acting in the opposite order gives its transpose. The required identity is symmetry of $FP_f^{\mathsf T}$. On sixteen the map $f$ has symmetric block matrix $N=\begin{pmatrix}L&I\\I&M\end{pmatrix}$ since $ML=0$. On eight the matrix $L$ is symmetric, and the transposition $\sigma$ commutes with $R_8$. These prove the identity.

Starting on $N_{00}$, the two routes to the short space, expressed in the basis $v_{01}W$, give the remaining equation

$$
D F=F G F^{\mathsf T}\Lambda P_f.
$$

We prove it by evaluating $FGF^{\mathsf T}$.

**Sixteen.** Put $Q(x,C)=Q_L(x)+x\cdot C+Q_M(C)$ and let $Q'$ interchange $L,M$. The polar matrices are $N,N^{-1}$, and $Q'(Nz)=Q(z)$ by substitution. The normalized sign sum of $Q'$ is $+1$. For $k=0$ this is ordinary character cancellation. For $k=7$ put $w=y+C'$ in $Q'(y,C')$. The exponent becomes $Q_J(w)+y\cdot(I+J)w$. Since $I+J$ is invertible, only $w=0$ survives. Completing the square therefore gives

$$
(FGF^{\mathsf T})_{z,t}
 =\frac{(-1)^{r+Q(z+t)}}{16}
 =(\Lambda P_f F^{\mathsf T}D)_{z,t},
$$

using $\epsilon=r$. Multiplying by $\Lambda P_f$ gives the desired equation because $D\Lambda=(-1)^\epsilon I$ and $P_f F^{\mathsf T}P_f=F$.

**Eight.** Now $M=L^{-1}$ and $Q_M(Lx)=Q_L(x)$. The normalized sign sum of $Q_M$ is again $+1$. For $M=I$ the two factors are both $-1$. For $k=1191$ summing $(-1)^{[j\ne0]+i\cdot j}$ over $i$ forces $j=0$. Write $\delta_c=(-1)^{k\cdot c}$, $S=\operatorname{diag}(\delta)$, and $m$ for the majority sign. Direct expansion gives

$$
R_8 S R_8=m S P_\sigma R_8 S.
$$

Indeed the entry at $c,d$ is $\delta_c[c=d]-(\delta_c+\delta_d)/4+m/4$. Combining this with the four-bit square completion gives $FGF^{\mathsf T}=\Lambda P_f F^{\mathsf T}D$, since $(-1)^r m=(-1)^\epsilon$. Again this yields the equation.

Finally, the $N_{11}$ comparison gives equality on its matching short space by conjugation by $V$, which exchanges these two spaces and reverses the comparison. The $N_{00}$ comparison gives equality back on the other short space by transposition. Together they exhaust every doubly odd short input.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
