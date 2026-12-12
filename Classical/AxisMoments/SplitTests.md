# Three tests of the geometry, and a test of the physics

[Equal divisions](EqualDivisions.md) · [The original two circles](PairControls.md) · [Arithmetic](check_moving.py)

**Classical draft · 12 December 2026.** AI-generated arguments for independent review.

| Example at a generic point | Tangent dimension | Counted dimension | Largest squared normal acceleration on a counted unit direction |
|---|---:|---:|---:|
| Real twelve-plane in Moonshine | 144 | 144 | 4 |
| Mixed family in Moonshine | 122 | 121 | 4 |
| Complex six-plane in a fixed-point theory | 72 | 72 | 2 |

The first two examples are different ways to divide energy **inside the same theory**. Both have enough geometry to force a charge-one circle. In the mixed example the proposed sign constructed from the original pair nevertheless fails. Existence of a symmetry and correctness of a formula for it are separate questions.

## A family at the boundary

Start with the lattice theory for $L=\sqrt6\,\mathbb Z^{24}$. Rotate each of twelve consecutive coordinate planes through a quarter turn and call the result $J$. Use the fixed subalgebra of the order-four lift. On each pair of rank-one theories send $a\otimes b$ to $\theta b\otimes a$ with $\theta$ the ordinary lift of inversion. These are unitary lattice operations. See the [unitary construction](https://arxiv.org/pdf/1308.2361#page=24).

No current is fixed. There is no lattice momentum at weight two by the minimum norm six. The single oscillators of degree two have no fixed vectors either. Thus weight two consists exactly of the quadratic oscillators $q(M)$ for real symmetric matrices commuting with $J$. These are the Hermitian matrices on $\mathbb C^{12}$, viewed as real operators. Their product is $MN+NM$, with metric $\operatorname{tr}_{\mathbb R}(MN)/2$. In particular a stress is a projection, and its charge is its **real** rank, necessarily even. No charge-one stress exists.

Equal divisions are the complex six-planes. Their tangent blocks are arbitrary complex matrices of size six, so the real dimension is 72. Multiplication from either side includes diagonal projections and off-diagonal swaps on the six positions. Commutators of these span all tangent directions in the sense of [the definition of $D$](EqualDivisions.md#what-to-measure). For a unit tangent with off-diagonal block of singular values $\sigma_i$ one has $2\sum_i\sigma_i^2=1$. Hence $\|x^2\|^2=8\sum_i\sigma_i^4\le2$ with equality at rank one. In the real twelve-plane example the form has an extra factor of one half and the corresponding maximum is four.

This example is unitary and has central charge 24. It is not holomorphic. For instance the fixed theory acts on the ambient lattice theory with nonzero weight-one states, impossible for a direct sum of copies of the vacuum module. Thus 72 is a real obstruction to lowering the threshold using just the local assumptions. The stronger global question is open.

### Rigidity at the boundary

Conversely suppose $\dim D=72$ and the maximum squared normal acceleration on counted directions is at most two. Every counted cell has charge at least two by the cell-square formula. At most six columns can meet $D$. Equality in the dimension count requires all rows to use six columns. Their charges must all be two. Each of the six rows has six cells of dimension two and no unused stress remains on either side.

Transport by reference row and column swaps identifies every cell with the same real plane. A fixed off-diagonal row block acts identically in each column by commutation, and its matrix $S$ satisfies $S^tS$ scalar by the corner calculation. The block space contains $I$ by the reference swaps and their anticommutators. Polarizing with $I$ makes $S+S^t$ scalar, so the space lies in the real span of $I$ and the quarter turn. It fills that span. Indeed choose arbitrary vectors $x,y$ of squared norm two in the two rows and the same column. Section 4 of [Equal divisions](EqualDivisions.md) gives $\|xy\|^2=2$. Thus $xy$ acts as a normalized swap, and $((xy)y,x)=2$ forces it to send $y$ to $x$.

The same holds for columns. Identify the common real plane with $\mathbb C$. The two sides now act on complex matrices of size six by Hermitian left and right multiplication, with transpose on the column coefficient when converting column action to right multiplication. The metric on the tangent matrices is twice the real Hilbert–Schmidt inner product, using the identification that gives the complex unit vector squared length two. The diagonal stresses and their swaps have exactly the Hermitian trace metric by their norms and polarization. Invariance and purity determine every remaining product. The resulting three spaces together have the table of the Hermitian matrices of order twelve, with diagonal sum $\omega$. This identifies a subalgebra of weight two. There may be states of other partial energies.

## A crossing in Moonshine

Use the [specific mixed plane](PairControls.md#the-mixed-pair). Write $U=\langle u,v\rangle$ for that plane and choose the remaining eleven two-planes generically. At the shared point $a$ the full linearization has dimension **146**. The 144 oscillator directions and the two shortest lines $X_\alpha,X_\beta$ are the only ones. Indeed the twisted action is invertible and a nonzero projection of any other shortest vector to $U^\perp$ lets us vary its complementary quadratic energy. No other shortest line is in $U$ since the two integer labels would have squares summing to 16.

There is an explicit description of all nearby solutions. The space

$$
S=q(\operatorname{Sym}H)+\mathbb R X_\alpha+\mathbb R X_\beta
$$

is closed under multiplication by the lattice formulas. The derivative of $w\mapsto w^2-2\omega$ on $S^\perp$ at $a$ is invertible. Apply the implicit function theorem to the $S^\perp$ projection. Its solution in the perpendicular variable is identically zero for nearby inputs from $S$. For $w=q(M)+rX_\alpha+sX_\beta$ the remaining equations are

$$
M^2=I-2r^2uu^t-2s^2vv^t,\quad
 r M_{uu}=s M_{vv}=0,\qquad \operatorname{tr} M=0 .
$$

Here $M_{uv}$ is near one. The equality $MM^2=M^2M$ forces $r^2=s^2$. If both vanish, the solution is an ordinary oscillator split. Otherwise $s=\pm r$ and $M$ preserves the plane $U$ since it preserves the eigenspaces of $M^2$. Its block on $U$ has zero diagonal and off-diagonal entry $d$ with $d^2=1-2r^2$. On the complement there is a free traceless symmetric involution.

Thus a 144-dimensional family and two 122-dimensional families meet along the same 121-dimensional set near $a$. There is no 146-dimensional local family. At a generic point of either mixed branch the complement gives $11^2=121$ counted directions by the real matrix calculation. The remaining tangent line has zero products with the complement tangents. Invariance therefore makes it an invariant line for all endpoint multiplications, so their commutators vanish on it. This gives the middle row of the table.

## The failed sign generates the whole table under the kernel test

For the mixed pair let $C=[L_a,L_b]$ as in [the original calculation](PairControls.md#why-the-total-reversed-count-is-identical). Its kernel contains the twisted states $U\otimes T_{=}$, with $T_{=}$ the common space where the two commuting group factors $G_\alpha,G_\beta$ have equal signs. Write $T_{\ne}$ for the opposite-sign space. These are spaces in the twisted construction, unrelated to the tangent space notation in the other note.

Use the [Golay coordinates of the original calculation](PairControls.md#a-small-witness-to-failure). Choose any octad meeting positions $1,2,3,4$ exactly once, and give it entries $2/\sqrt8$ with an even number of minus signs. Call this vector $x$. Its momentum line $X_x$ is in the kernel since its absolute labels are $(1,0)$ or $(0,1)$. The 320 such octads cover all 24 positions, as the [enumeration](check_moving.py) verifies. On any one octad the all-positive pattern and all two-sign changes span its coordinate space. Indeed subtracting gives every pair sum, and three pair sums recover any one coordinate. The signs are important. The unsigned octads alone satisfy a linear relation between the first four and the remaining coordinates.

On twisted vectors the earlier formula gives

$$
L_{X_x}^2=(I+12xx^t)\otimes I/128 .
$$

Each $x$ projects nontrivially to $U$. Multiplying twice and subtracting the identity term gives $x\otimes T_{=}$ in the product closure. These $x$ span $H$. One more multiplication gives $H\otimes T_{\ne}$, since $I-2xx^t$ is invertible and $G_x$ flips just one of the two characters.

Products of twisted states now span the entire even space. Its action on twisted states is faithful. The matrices $G_x$ for distinct shortest lines are trace-orthogonal and traceless by the nondegenerate commutator pairing modulo two. Indeed unequal lines have different nonzero classes modulo $2\Lambda$ by the minimum norm, choosing the closer sign. The oscillator action $M\mapsto M/2+\operatorname{tr}(M)I/16$ is injective. By invariance a vector perpendicular to every product of twisted states would act by zero. This proves that the closure has **196,884** dimensions. The same proof applies to any tangent within the mixed family paired with its current point. On $U\otimes T_{=}$ the complementary traceless quadratics vanish and the two first-plane actions commute. On each displayed momentum line all relevant actions are diagonal.

By contrast the original real oscillator pair gives precisely **98,580** dimensions. Thus the product-closure test rejects the failed formula even before any trace comparison.

## Why preserving every oscillator division does not select one bit

Use the known lattice realization of Moonshine and its compatible conformal nets. Every member of the real oscillator family, all its variations and all their products belong to the even zero-momentum oscillator algebra $M(1)^+$. For every positive integer $m$ we have inclusions

$$
M(1)^+\subset V_{m\Lambda}^{+}\subset V_\Lambda^{+}\subset V^\natural .
$$

All these subtheories preserve that entire family. Their indices in Moonshine differ. The characters of $\Lambda/m\Lambda$ act faithfully on $V_\Lambda$ by momentum phases, with inversion acting on this character group by negation. Their joint fixed algebra is $V_{m\Lambda}^{+}$. The order is $2m^{24}$. Use the [fixed-point correspondence, Proposition 7.6](https://arxiv.org/pdf/1503.01260#page=58) and the [finite group index, Theorem 3.8](https://arxiv.org/pdf/1608.00253#page=16). The intermediate $V_\Lambda^{+}$ has index two in both ambient theories, by inversion in the lattice theory and by the grading sign in Moonshine. Multiplicativity gives

$$
[\mathcal A_{V^\natural}:\mathcal A_{V_{m\Lambda}^{+}}]=2m^{24}.
$$

These are local inclusion indices. The character group acts on the lattice theory. There is no need to extend it to Moonshine. For the strongly local realizations see [Gui, Theorem 5.7](https://arxiv.org/pdf/1812.04470#page=72) and [Carpi, Kawahigashi, Longo and Weiner, Theorem 8.15](https://arxiv.org/pdf/1503.01260#page=65).

The [vacuum mutual information loss](TwoStates.md#what-the-literature-changes) in bits is consequently $1+24\log_2 m$. For any fixed cutoff $h$, take $2m^2>h$. The retained states then agree exactly with the even oscillator algebra through that cutoff because the first possible nonzero momentum has energy $2m^2$. The losses are still unbounded. This defeats a rule based just on preserving the family or those low grades. It does not rule out a physical condition that also constrains the charged states.

**What would suffice in the reference example?** Add all weight-two states on which the two orders of *every* pair of oscillator multiplications agree. These include all shortest momentum lines, and no twisted states, by the oscillator commutator formula. Together with the quadratics they generate $V_\Lambda^{+}$ by [the momentum generation argument](../Notes/FiniteSize.md#two-controls). This supplies exactly one bit. Why physical principles should require these additional states remains open.
