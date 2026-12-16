# Three disagreements in the same direction

*AI-generated classical proof proposal · 16 December 2026 · For independent review*

[Tensor calculation](TensorStars.md) · [Earlier argument with a comparison](EvenStars.md) · [Finite check](shared_even.py)

Keep the ternary hypotheses without a comparison. Suppose the tensor calculation has already shown $e_i(M)=s_i$ and $t_M=w_M$ on $T$, with $c=1$ and commuting cube matrices in every frame. We use the commutations of the calculated stars with $z$ and each $t_H$, and the point conjugation rule for $t_H$. We do **not** assume that the calculated stars commute with all point pairs on $E$.

**Conclusion.** The line signs $t_H=w_H$ hold on the whole space. This suffices for the three row tests. [The last leaf](LastLeaf.md) then gives equality of all the individual stars on $E$.

## 1. The common negative space

Use the notation of [EvenStars §1](EvenStars.md). For a line $H$ with anchor $o$, put

$$
A_H=\{v\in E:v t_H=-v\},\qquad W_H=\{v\in E:v w_H=-v\}.
$$

For $i$ a nonanchor on $H$, each $e_i(M)$ with $M$ through $i$ commutes with $x_H$, as does $s_i$. Since $x_H$ takes $A_H$ into $T$, the two operators agree on $A_H$.

For the anchor, choose any $b\in H\setminus\{o\}$. Every $e_o(M)$ with $M$ through $o$ commutes with $P_bH=p_{o,b}x_H$. This word takes $A_H$ into the positive space of $t_H$ on $T$, since $p_{o,b}$ preserves $A_H$. There $e_o(M)$ acts by $s_o=-\prod_{i\in H\setminus\{o\}}s_i$. On vectors from $A_H$ the three factors commute past $p_{o,b}x_H$ because they commute with point pairs on $E$ and with $x_H$ everywhere. Thus

$$
v e_o(M)=-v\prod_{i\in H\setminus\{o\}}s_i \qquad (v\in A_H).
$$

At point zero let $M$ run over $D-j$ for $j\in I=\{1,3,9\}$. These are the three lines where zero is a nonanchor. Write $h_M=e_0(M)s_0$, a product of commuting involutions. Define

$$
V_{M,\epsilon}=\{v\in E:v h_M=-v,\ v s_0=\epsilon v\},
\quad U_{0,\epsilon}=\bigcap_M V_{M,\epsilon},
\quad U_0=U_{0,+}\oplus U_{0,-}.
$$

The anchor formula just proved gives the key inclusion

$$
v(1+w_D)=v(1-h_M)\in U_0 \qquad(v\in A_D).
$$

Indeed the same vector occurs for every $M$ and lies in each negative space. Those spaces are stable under $s_0$. Thus **the projection of $A_D$ outside $W_D$ lies in the intersection of all three negative spaces**. This needs no invariance of $A_D$ under $s_0$.

As in [EvenStars §1](EvenStars.md), apply every step to the inverse-adjoint move as well. The given short coordinates are mutually orthogonal nondegenerate lines. Agreement on a coordinate for one choice means agreement on the corresponding coefficient for the other. A singleton in $A_H$ gives agreement for every point of $H$ and every one of its calculating lines, by the two transfer formulas above.

We also retain the exact equality
$$
\dim(A_D\cap E_{d,\chi})=\dim(W_D\cap E_{d,\chi})
$$
in every bin of [EvenStars §2](EvenStars.md). Its proof uses only the commuting cube matrices, tensor stars and the spectra of the given symbols. The function `multiplicities` verifies all 2,048 blocks. The full point projections preserve $A_D$ by the point conjugation rule on $t_D$.

## 2. Use only point pairs avoiding zero

Each $V_{M,\epsilon}$ is invariant under the three moves $x_N$ for $N=D-k$, $k\in I$, and under point pairs avoiding zero. Indeed $h_M$ commutes with these operators and fixes $T$ pointwise, so its negative space lies in $E$. The operator $s_0$ commutes with the moves and commutes with the point pairs on $E$. The same invariances hold on $U_{0,\epsilon}$.

For the test on $N=M$ we can additionally split $V_{M,\epsilon}$ by the two other given nonanchor signs on $M$. They commute with $x_M$ and $s_0$. They commute with $e_0(M)$ by the argument of [TensorStars §4](TensorStars.md), using $c=1$. The test on the intersection does not use this extra split.

Discard the reading of point zero. This identifies the two full characters $\chi,\chi\oplus4095$. On each $N$ normalize at a point $f$ outside $N$ and fix the nine outside bits. These bits are invariant under $x_N$ since the corresponding pairs are outside $N$. Use the tests of [EvenStars §3](EvenStars.md) as follows.

* For $a,b\in N\setminus\{0\}$, the operators $P_fP_a,P_fP_b$ are each conjugate to $P_fN$ on the indicated subspace. Their unequal readings must occur in both orders or in neither. The conjugating words use only the allowed point pairs and $x_N$, since the anchor of $N$ is nonzero.
* When $\epsilon=+1$ and $e_0(N)$ is negative, all four patterns up to complement on the three leaves $N\setminus\{0\}$ must occur in an occupied outside group. This uses only even words in the four-node diagram, which omits zero. For $V_{M,+}$ apply this on $M$ alone. For $U_{0,+}$ apply it on all three lines.

## 3. A finite deletion

The [checker](shared_even.py) starts with the known singletons on regular blocks. It keeps an upper bound for the short coordinates supporting $U_0$, with one extra symbol representing the symmetric summand.

1. Exclude every known singleton in every frame through zero, including the anchor frame, from all three negative spaces. This exclusion holds for coefficients by inverse adjoints.
2. Bound the support of each $V_{M,\epsilon}$ by applying both deletion tests repeatedly until stable. At each test delete the coordinates whose reduced character lacks a necessary partner in the relevant group. Keep the two signs separate and use the extra split on the defining line.
3. Intersect the three resulting coordinate bounds for each sign. Apply the tests for $U_{0,\epsilon}$, now without the extra split. Keep any exclusions from earlier rounds.
4. In a full bin $E_{d,\chi}$ with no surviving nonsingleton, the projection formula in §1 shows that $A_D$ in this bin is contained in the singleton part. Equality of dimensions gives the whole singleton part. Add these singletons to the known list and repeat.

| Known before | Remaining symbols for the intersection | Known after |
|---:|---:|---:|
| 30,912 | 18,721 | 40,884 |
| 40,884 | 3,162 | 46,716 |
| 46,716 | 411 | 48,570 |
| 48,570 | 222 | 48,834 |
| 48,834 | 150 | 48,888 |
| 48,888 | 45 | 49,074 |
| 49,074 | 3 | 49,125 |
| 49,125 | 3 | 49,125 |

The only possible support for $U_0$ is the triple $552,744,7336$. The sets of negative given star signs are $\{0,1\},\{0,3\},\{0,9\}$.

## 4. Three losses and one replacement

Let $U_i$ denote the corresponding common negative space at point $i$. Write $r=\dim U_i$ and $r'=\dim U'_i$ for the inverse-adjoint choice, both independent of $i$ by rotation. Each of the thirteen triples is disjoint from every other. For $i=1,3,9$ its three coordinates lie in $W_D$, since $\{i,i+a\}$ meets $D$ exactly once for $a\in I$.

The three spaces $U'_1,U'_3,U'_9$ lie in $W_D$ and are orthogonal to $A_D$. Indeed the discrepancies at those nonanchors fix $A_D$ pointwise by transfer, and their adjoints act negatively on the respective primed spaces. Since the form on $W_D$ is nondegenerate, the codimension of $A_D\cap W_D$ in $W_D$ is at least $3r'$. On the other hand the projection of $A_D$ outside $W_D$ lands in $U_0$. Since $\dim A_D=\dim W_D$, we get

$$
3r'\le \dim W_D-\dim(A_D\cap W_D)\le r .
$$

Interchanging the two moves gives $3r\le r'$, so both dimensions vanish. Consequently $A_D=W_D=A'_D$. The positive space of $t_D$ in $E$ is the orthogonal complement in $E$ of $A'_D$, giving $t_D=w_D$ on $E$. Rotation supplies all lines.

Run the verification in the same directory as `even_stars.py` with Python 3.10 or later and NumPy.

~~~sh
python3 -B shared_even.py
~~~
