# A tricritical stress singles out an Ising stress

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proof proposal for independent review. Use a compact positive form in a strongly rational holomorphic VOA of central charge 24, of CFT type and with no weight-one states. The ambient data used here are the five weight-two moments of [TwoEnergies](TwoEnergies.md), the cubic bound four, and the Virasoro inputs cited below. Invariant form normalized by the vacuum. Write $x_i=x_{(i)}$ and $xy=x_1y$.

**Given any real stress $p$ of charge $7/10$, multiplication alone recovers a distinguished real Ising stress $e$ perpendicular to $p$.** The recovery uses the unique line at $p$-energy $3/2$. For a unit vector $x$ there,
$$
 e=\tfrac12(x^2-\tfrac{30}{7}p),\qquad ex=x/2.
$$
This gives a specific axis. The older second-variation argument obtained an unspecified axis by maximizing globally. No existence of $p$ is assumed beyond this conditional result.

## 1. Use the product of one state with itself

Put $c=7/10$, $h=3/2$, $H=p_1$, and $D=p_0$. Every eigenvector of $H$ perpendicular to $p$ on weight two is a highest vector for its Virasoro algebra. The [six allowed weights and moments through degree five](../AxisMoments/triangle_potts.py) give these dimensions on that perpendicular:
$$
\begin{array}{c|rrrrrr}
\text{energy}&0&3/80&1/10&7/16&3/5&3/2\\\hline
\text{dimension}&51054&91392&47634&4864&1938&1 .
\end{array}
$$
Here the zero dimension includes the complementary stress. Let $x$ be either real unit vector on the last line. The Virasoro fusion rule for this simple current with itself has only the vacuum channel, as in the [two-factor calculation](../WeightTwo/double-top/Local.md). Thus $x^2=(2h/c)p+b$, $Hb=0$. Put
$$
 A=2h^2/c=45/7,\qquad B=\|b\|^2,\qquad N=A+B.
$$
The key is that $B=1$.

For $z_k=x_{1-k}x$ introduce
$$
 R(k)=(x,[x_{1+k},[H,x_{1-k}]]x)
   =(z_k,(H-h)z_k)+(z_{-k},(H-h)z_{-k}).
$$
Adjunction gives the second formula. The energy commutator is $(Dx)_{2-k}+h x_{1-k}$. Hence $R$ is an even polynomial of degree at most four. In the mode commutator the leading term comes from $\binom{1+k}{4}(x_4Dx)_{-1}$ with $x_4 Dx=2h\mathbf1$, since $(Dx,T x)=2h$ for total translation $T$. Thus
$$
                     R(2)-4R(1)+3R(0)=h .
$$
Write $M=(z_2,H z_2)$. The entries are
$$
 R(0)=4A-2hN,\quad R(1)=3A-hN,\quad R(2)=M-h(2N+3).
$$
Indeed $z_{-1}=0$, $z_{-2}=\mathbf1$ and $z_1=T x^2/2$. Its two parts have energies three and zero and squared lengths $A,B$. Here zero $p$-energy gives zero $p$-translation by unitarity. Finally $\|z_2\|^2=2N+2$ by $[x_3,x_{-1}]=2(x^2)_1+I$ on weight two. We obtain
$$
                          M=4h(N+1).
$$

Compute $M$ a second way. Only energies zero, two and four occur in $z_2$ because it lies in copies of the vacuum module, and a level-three term would require a highest vector of ambient grade one. Write $L_n^p=p_{n+1}$. Since $L_2^p z_2=(H+h)x^2$, the energy-two part is $(2h/c)L_{-2}^p b$ and has squared norm $AB$. In the level-four vacuum space use $L_{-4}^p\mathbf1,(L_{-2}^p)^2\mathbf1$. Its Gram matrix and the pairings with $z_2$ are
$$
 G=\begin{pmatrix}5c&3c\\3c&c(8+c)/2\end{pmatrix},\qquad
 v=\binom{3h}{h(h+2)} .
$$
These follow by the Virasoro relations and $L_4^p z_2=3h\mathbf1$, from the energy commutator. The level-four component has squared norm $v^tG^{-1}v=66/7$. Therefore
$$
              2AB+4\cdot66/7=4h(A+B+1),\qquad B=1 .
$$

## 2. Equality in a positivity bound

On $C=\ker H$ the form $(b,uv)=(x^2,uv)$ is positive semidefinite by Norton. The unit of $C$ is $j'=(\omega-p)/2$, and $(b,j')=1/4$. Cauchy–Schwarz for this form gives
$$
                 1=(b,b)^2\le (b,j')(b^2,b)\le1
$$
by the full cubic ceiling. Hence $b^2=4b$ and $e=b/2$ has charge $1/2$. Multiplication by $b$ preserves the one-dimensional $3/2$ space since $pb=0$. There it acts by $(b,x^2)=1$. This proves the asserted product.

## 3. Consequences and limits

The two simple-current fusion switches imply that the Ising and tricritical parities agree on the entire theory, as in [the joint labels argument](../WeightTwo/double-top/Local.md). Indeed $x$ has energies $1/2,3/2$ and zero remaining energy. Its modes preserve that energy by zero remaining translation. Its field cannot annihilate any nonzero state identically, by associativity with a second $x$ and the vacuum coefficient. The fusion switches at the two factors must therefore have total shift integral. In the first factor the labels $0,1/2$ interchange and $1/16$ stays fixed. In the second, $0,3/2$ and $1/10,3/5$ interchange in pairs, and $3/80,7/16$ stay fixed. Thus the labels either both switch or both stay fixed.

The recovered $x$ is a peak line of the [Ising quartic](../AxisMoments/BabyMoments.md) for $e$, since $\|x^2\|^2-1=45/7$. Conversely each peak line gives back just such a $p$ and the same $e$ by [FourPeaks](../AxisMoments/FourPeaks.md). Thus the charge-$7/10$ stresses are parametrized by an Ising vector and a peak line there.

Perpendicularity to $p$ does not by itself prove perpendicularity to $e$. In particular the parity rule allows joint energies $0$ for $p$ and $1/2$ for $e$. For a unit $z$ there, the four-slot identity in BabyMoments even gives $\|zx\|^2=(z^2-2e,x^2-2e)=0$, consistent with the single line at $3/2$. This attempted shortcut does not work.
