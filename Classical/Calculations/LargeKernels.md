# The large kernels of squares are isolated lines and planes

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal, 15 December. Use the hypotheses of [Tricritical](Tricritical.md), including unitarity and the weight-two traces. Write $B$ for the full space and $P=\omega^\perp$ for the primaries. For a **nonzero real primary** $x$, ask how many directions are annihilated by multiplication by its square:
$$
                 n(x)=\dim\ker L_{x^2}.
$$
There is no stationarity assumption. The following classification is conditional on the indicated project inputs.

**Above 46,149 there are only two possible nullities.**

| $n(x)$ | Location of $x$ | $\|x^2\|^2$ if $\|x\|=1$ |
|---|---|---|
| 46,851 | Line spanned by the difference of two perpendicular Ising vectors | $8$ |
| 48,621 | Primary plane of an Ising triple of type 2A | $52/7$ |

Conversely every nonzero point of each of these lines and planes has the indicated nullity. On the primary unit sphere the indicated locus is a finite disjoint union of isolated points and circles, possibly empty. Each unordered pair in the first row contributes two points. Each triple contributes one circle.

**The smaller of the two large nullities is the one that immediately gives Moonshine.** It supplies a perpendicular pair by the first row. Seeking the largest nullity alone can select a different configuration. For example, it suffices to find a single primary unit vector with $n(x)\ge46150$ and $\|x^2\|^2>52/7$. The existence problem is still open.

## 1. A short charge budget

By [the support lemma](SelectionPI.md), there is a unique smallest stress $s$ supporting $x$, in the sense that $sx=2x$, and
$$
           \ker L_{x^2}=\ker L_s .
$$
In fact the unit of the kernel is $(\omega-s)/2$. If another stress $t$ supports $x$, then the idempotent $(\omega-t)/2$ lies in that kernel by Norton, and $t-s$ is a stress or zero. Conversely $x$ is in $A=B_2(s)$. Its primary condition implies $(x,s)=0$ since $(x,\omega-s)=0$ by invariance. Thus $\dim A\ge2$.

For $n(x)>46149$ the charge $c$ of $s$ is below $13/10$. Indeed if $c\ge13/10$, [the zero-energy bound](TwoEnergies.md) and monotonicity of $G$ there, in the notation of SelectionPI, give
$$
               n(x)\le G(24-13/10)=22751756/493<46150 .
$$
The case $s=\omega$ is already excluded by $n(x)>0$. Since $A$ has at least two dimensions, the centered cubic argument of [SmallSupport](SmallSupport.md) splits $s$ into two nonzero perpendicular stresses. Each costs at least $1/2$. By the unitary charge list, below $13/10$ the only possibilities for the pair are $(1/2,1/2)$ and $(1/2,7/10)$.

Conversely, in the algebra supported on **any** stress of either of these two total charges, every nonzero primary has that entire support. Otherwise the smaller support would itself split and the leftover would cost at least another $1/2$.

## 2. Two perpendicular Ising vectors

If $s=e+f$ is such a sum, then $G(1)=3413/1388<3$. The endpoint is exactly $\langle e,f\rangle$ and contains just these two Ising vectors, by solving the diagonal stress equation. The [joint dimensions](RowMotion.md) give $n(x)=46851$. The unit primary vectors are $\pm\sqrt2(e-f)$, whose squares equal $4s$ and have squared norm eight.

## 3. The distinguished partner of a tricritical stress

Let $p$ have charge $7/10$, let $e$ be its distinguished Ising partner, and let $z$ be the unit vector of $p$-energy $3/2$ in [Tricritical](Tricritical.md). We have $ez=z/2$ and $z^2=2e+(30/7)p$. These three vectors exhaust $B_2(e+p)$ since $G(6/5)=27261/8543<4$.

To compute the kernel use $C=\ker L_p$, of dimension 51,054. By the paired fusion switches, it contains no $e$-energy $1/16$. On the 4,371-dimensional space $X$ of $e$-energy $1/2$, the first and second traces of $L_p$ are $279(7/10)$ and $19(7/10)+17(7/10)^2$ by [the Ising traces](../AxisMoments/FourPeaks.md) and the scalar first moment in [BabyMoments](../AxisMoments/BabyMoments.md). Its possible energies are $0,1/10,3/5,3/2$ by parity. Removing $z$, the remaining second moment equals one tenth of the first. This excludes $3/5$. The multiplicities at $1/10,0$ are therefore 1,938 and 2,432. Thus
$$
 \dim\ker L_{e+p}=\dim C-1-\dim(C\cap X)=51054-1-2432=48621 .
$$

Write $s=e+p$ and take $y=(e-5s/12)/\sqrt{7/48}$. Then $y,z$ are an orthonormal basis of the primary plane. The products satisfy
$$
 y^2=(10/3)s+t y,\qquad yz=-t z,\qquad z^2=(10/3)s-t y,\qquad t=4/\sqrt{21}.
$$
Thus the unit square norm is $20/3+16/21=52/7$ independently of angle. The cubic is $t\cos(3\theta)$ on this circle. A charge-half stress in this algebra must have centered direction at one of the three maxima and each maximum yields one. These are the three vectors of the usual 2A triple, also given by [FourPeaks](../AxisMoments/FourPeaks.md). Conversely each such triple has this form by the [peak-line correspondence](../AxisMoments/BabyMoments.md).

## 4. Why another Ising choice cannot imitate the count

Suppose $s=p+f$ for another Ising vector $f$ perpendicular to $p$. In particular $f\in C$ so $\tau_e$ fixes $f$. The [fixed-pair table](../AxisMoments/FourPeaks.md) gives either a perpendicular pair $e,f$ or a 2A triple through them. Write $a$ for the stress on that pair or triple, of charge $1$ or $6/5$. It belongs to the algebra generated by $e,f$, since in the triple case the third vector equals $e+f-4ef$. Thus $pa=0$ by closure of $C$.

For any vector $u$ killed by both $e,f$, the subalgebra $\ker L_{u^2}$ contains both of them. Indeed $eu=0$ gives $L_{u^2}e=0$ by commuting with $e$ via Norton, and similarly for $f$. So this subalgebra contains $a$, and $au=0$ by the support lemma. It follows that
$$
   \ker L_s\cap\ker L_e\ \subseteq\ \ker L_{p+a}.
$$
Here the kernel of a sum of stresses is the intersection since both operators are positive. Intersecting $\ker L_s\subseteq C$ with $\ker L_e$ loses at most 2,433 dimensions by §3. The charge of $p+a$ is at least $17/10$, so
$$
              \dim\ker L_s\le2433+G(24-17/10)<40000 .
$$
This excludes the wrong partner. The disjointness of the primary lines and planes away from zero follows from the uniqueness of support. The charge-half axes form a compact discrete set by the absence of energy one in their spectrum, hence a finite set. This proves finiteness as well.

## A constraint still missing

The statement converts the search into a rank problem for $L_{x^2}$ on primary inputs. It gives **no lower bound** on the largest nullity on the primary sphere. The much easier construction of a singular square from a lone stress does not even give a primary input.
