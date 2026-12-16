# One bit operation determines the orientation

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

[Construction](FromFlag.md) · [Common basis calculation](CycleFreedom.md) · [Finite check](frame_test.py) · [What follows without membership](RowSigns.md)

The first step in recovering the 49,152 singleton cycles is to show that the second move takes the central sign $z$ of the bit group to a particular bit translation. Here we ask only that it take $z$ **somewhere in that group**. We use no star words or prescribed cycles. The wrong orientation fails a comparison between two spaces of dimension 24.

## Claim and scope

Use the ternary orthogonal space and rotation $U$ from [FromFlag.md](FromFlag.md), acting on the right. Write $g^h=h^{-1}gh$. Keep the given bit operations $\widehat Q$, including the point pairs $p_i$, stars $s_i$, and central sign $z$. The operator $z$ negates the tensor and fixes the other summands. Let $w=\widehat T_\Omega$, the translation by the all-ones word on the spin coordinates, acting on the short labels by the corresponding conjugation signs.

Let $x$ be a linear isometry satisfying these conditions.

* $(p_i x)^3=1$ for $i\in D=\{0,1,3,9\}$, including $p_0=1$. Off $D$ require $(p_i x)^2=1$.
* $x$ commutes with $s_i$ for $i=1,3,9$.
* For $y=x^U$ and $p=p_{12}$, require $x^{-1}p y=y^{-1}p x$.
* $z^x\in\widehat Q$.

Then $z^x=w$ and $z^{x^{-1}}=zw$. Only **one** line comparison is used here. With all twelve, we can therefore apply the [common basis calculation](CycleFreedom.md) from its block decomposition onward. Membership of $z^x$ in the bit group is an extra assumption. A [later proof proposal](CalculatedSign.md) uses all twelve line comparisons and the ordered product of thirteen star words to derive [the exact image](EvenStars.md). Bare incidence remains insufficient for the present argument.

## 1. Possible images of the central sign

Write $t=z^x$, $t'=z^{x^{-1}}$. For any affine point $f\notin D$, the involution $p_f$ inverts $x$, so $t'=t^{p_f}$. By the last hypothesis $t'$ is either $t$ or $zt$, since all bit commutators lie in $\{1,z\}$.

For $i=1,3,9$ put $g=p_i x$. Conjugation by $s_i$ sends $g$ to $zg$ by the signed point-star relation. Thus $g^3=(zg)^3=1$. Expanding the latter cube gives $z z^{g^{-1}} z^g=1$, so

$$
 (t')^{p_i}=z^{g^{-1}}=z z^g=zt.
$$

If $t'=t$, then $x^3=1$ gives $t=z$, impossible in this equation. Hence $t'=zt$, each infinity point operation $p_i$ commutes with $t$, and every affine $p_f$ conjugates $t$ to $zt$. The three infinity stars also commute with $t$ because they commute with both $z$ and $x$.

In the bit table, the infinity $p_i,s_i$ are translation and phase on their three bits. Each affine $p_f$ is a phase on one of the other nine bits. These commutations determine the translation part of $t$ to be exactly $\Omega$, whose row coefficients are the nine affine bits. Its phase mask $A$ uses only those nine bits. Hence

$$
 t=z^\delta w\,\widehat Z_A.
$$

Here $\delta$ is zero or one. Since $t$ is an involution, the mask has even cardinality.

## 2. Dimensions exclude every nonzero phase mask

Take simultaneous eigenspaces for the three infinity stars and all products of two affine point operations. These commute with $x$. Their characters are indexed by codewords $d$ modulo $\Omega$, since they read the three infinity coefficients and the affine coefficients up to simultaneous complementation. On a short symbol they read the translation part of the label modulo $\Omega$. On the tensor they read the spin index modulo $\Omega$.

At every $d$ there are three spaces $W_d,M_d,N_d$, each of dimension 24. Extra dimensions occur only at zero, which contains the pair symbols and symmetric space, and at the 759 octad classes, which contain the octad symbols. Outside these 760 classes the negative eigenspace of $z$ has dimension 48. Its conjugate $t$ must have the same negative dimension there.

If $A\cdot d=1$, the sign of $\widehat Z_A$ is negative on all three spaces. The sign of $w$ is negative on $W_d$, positive on $M_d$ and negative on $N_d$. Thus $t$ fixes $W_d$ and negates just one of the tensor spaces, for negative dimension 24. The dot product is well defined on classes because $A$ has even size. Any nonzero $A$ would be odd on 1,024 classes, exceeding the 760 exceptions. We conclude $A=0$.

It remains to decide between $t=w$ and $t=zw$.

## 3. Two traces exclude the opposite orientation

Suppose $t=zw$. The joint signs of $(z,t)$ on $W,M,N$ are then $(+,-),(-,-),(-,+)$ respectively. All other coordinates have signs $(+,+)$. Since $z^x=t$ and $t^x=zt$, the action takes $W_d$ to $N_d$ for each $d$. In particular this holds at zero despite the other coordinates there.

Use primes for the basis rotated by $U$. Put $r=t^U=z^y$. The operator $y$ takes $W'_0$ to $N'_0$. Write $t^p=z^c t$ and $r^p=z^k r$. Conjugating $z$ by the two equal words $x^{-1}p y$ and $y^{-1}p x$ gives

$$
 r^{1+c}t^y=t^{1+k}r^x.
$$

Now take $u\in N_0$ and $v\in N'_0$. The operator $t$ fixes $u$, and $r$ fixes $v$. Also $r$ commutes with $t^y$ since $z$ commutes with $t$. As these are orthogonal involutions, we obtain

$$
 (u r^x,v)=(u,v t^y).
$$

The operator $r^x$ preserves $N_0$ and acts there by an isometric conjugate of $r$ on $W_0$. Similarly $t^y$ preserves $N'_0$ and acts there by an isometric conjugate of $t$ on $W'_0$.

The matrix of inner products between the two $N$ spaces is invertible. Indeed their spin vectors have nonzero inner product. Under the spin rotation the vector $e_0-e_\Omega$ has entries $-1,1$ at $0,\Omega$ respectively, so the unnormalized inner product is $-2\ne0$ modulo three. The full inner-product matrix is therefore a nonzero scalar times $R^{\mathsf T}$, where $R$ is the 24-dimensional coordinate rotation.

The displayed equality now forces equal traces of the two restrictions. In matrix terms $A C=C B^{\mathsf T}$ with $C$ invertible gives $\operatorname{tr}A=\operatorname{tr}B$. But the two traces on the corresponding $W$ spaces are

$$
 \operatorname{tr}(w^U|_{W_0})=8,\qquad
 \operatorname{tr}(w^{U^{-1}}|_{W_0})=-8.
$$

Indeed $z$ acts trivially on all short symbols. Passing from $W'_0$ to the original coordinates replaces $t$ by $t^{U^{-1}}$. The symbols $W_{0,i}$ are singleton phases, so the conjugation sign reads the $i$th position of the translation word. The translation indices of $w^U$ and $w^{U^{-1}}$ are respectively 1656 and 522 in the [binary row convention](fromflag.py), giving words of weights 8 and 16. Their traces are different modulo three. This contradiction proves the claim.

The [small check](frame_test.py) verifies the exceptional count, the spin overlap and both traces from the given rotation and bit table, without using the second move. With Python 3.10 or later and NumPy run

~~~sh
python3 -B frame_test.py
~~~
