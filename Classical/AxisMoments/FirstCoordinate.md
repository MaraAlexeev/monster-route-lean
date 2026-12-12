# Where could the first coordinate come from?

**[Follow-up results](FirstCoordinateSearch.md)**. The exchange question in this plan has a conditional answer on the full theory via the Ising actions. The starting point remains open. See the [sharp inequality](SquareZeroBound.md) and [isolated stresses](IsolatedCoordinates.md).

**Literature review, results and research plan · 12 December 2026**

Classical, AI-generated mathematics for human review. The existence question remains open.

## The idea in a minute

One way to understand a symmetry is to find two descriptions of the same object and check that exchanging them preserves all its rules.

Here is a proposed reason to expect several descriptions. Start by isolating one unit of energy in a theory with 24 units. If a particular measurement of multiplication is positive, three trace equations select **23 directions**. Each requires one of the remaining units. Equality leaves no room for an error in the equations that turn these directions into separate coordinates.

The result is a way of choosing lines in a 24-dimensional space. At some lines there are **three different families** of choices. Multiplication forces the families to agree on a whole frame of 24 axes. On their combined 852-dimensional space, cycling the families preserves all products. Outside it, additional states single out the Leech lattice and constrain which choices of signs can work. The [classical construction of triality](../Notes/ThreePieces.md) explains how a compatible choice can carry an inherited lattice state into a twisted sector.

**Two gaps at the start of this round.** We have yet to show that every candidate admits the initial split with a positive measurement. And although the classical lattice construction produces the symmetry, this direct argument stops short of showing which permutations extend to every state using the remaining multiplication laws alone. It does not give a new unconditional proof of Moonshine uniqueness.

## What to read

| Question | Proposed result |
|---|---|
| [Why 23 more directions?](OneToTwentyFour.md) | A weight-four primary and three traces force the entire symmetric matrix table. The starting stress can be a saddle. |
| [Which directions?](CoordinateQuartic.md) | A quartic in the multiplication table detects one or three mutually perpendicular 23-spaces. The proof describes the actual families of nearby solutions. |
| [Why do the families meet?](SharedFrames.md) | A cubic with positive trace forces a perpendicular partner. The three families share exactly 24 axes. The same method counts 8,292,375 frames in each family. |
| [Where does the Leech lattice enter?](LeechFromProducts.md) | Simultaneous eigenvectors determine a configuration of 196,560 points. One can read off the angles, a binary code and the precise coordinate sign restriction. |
| [What can fail?](#the-failed-product-that-points-to-a-third-family) | Two pairs have exactly the same squares. One product is zero. The other has norm one. Both reveal useful geometry. |

The [earlier charge-one proposal](../Notes/One.md) pursued a broader hypothesis with considerably more machinery. The [earlier description of the intersections](../Notes/HairAxisGeometry.md) used an oscillator and the lattice. The contribution under study here is a direct way to derive the coordinates, their intersections and the lattice from the given products and ambient trace laws. The numerical counts in the lattice example are classical. We make no claim of priority.

## What the literature changes

**Starting from coordinates.** [Chu and Lin, Theorems 1.2–1.3](https://arxiv.org/pdf/1508.02963#page=3) study the geometry of semi-conformal vectors in a Heisenberg VOA. In our problem there are no weight-one currents to supply the initial coordinate space. Their description gives a useful model for what to recover from weight two.

**Starting from one unit of charge.** [Shun Xu's September 2026 preprint](https://arxiv.org/abs/2609.29489) classifies strongly rational VOAs with central and effective central charge one, including three exceptional rotation groups. Applying that theorem to a subalgebra requires checking its hypotheses. In particular, strong rationality of the ambient theory alone supplies no such check here. The new route uses finite-grade equations to recover a matrix table whenever there is a pure primary at weight four.

**How to distinguish directions.** [Dong and Nagatomo, Theorem 4.4](https://arxiv.org/pdf/math/9806051#page=17) give polynomial relations for the even rank-one oscillator. [Abe, Dong and Li](https://arxiv.org/abs/math/0310425) determine the fusion rules for the oscillator and lattice fixed algebras. These supply tests for the formulas. The proof here derives its relations before identifying such an algebra. [Matsuo, §§4.1–4.2](https://arxiv.org/pdf/math/0007169#page=16) gives trace identities and the familiar multiplicities for a sum of two Ising vectors. In the new calculation the 23 directions form a simultaneous eigenspace. There can be other vectors of energy one.

**Three choices at a special direction.** [Dong and Griess, §4](https://arxiv.org/pdf/q-alg/9710017#page=10) treat the rank-one lattice of squared generator length eight and its three-way symmetry. This is a local model for why one direction can admit three descriptions. Our calculation uses the cubic on the pure weight-four space to obtain the three choices.

**A shortcut through sphere packing.** [Bannai and Sloane](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/uniqueness-of-certain-spherical-codes/DC891B62D2C6DE939B3FAAD16EF91B75) prove uniqueness of the 196,560-point kissing configuration in 24 dimensions. Once the multiplication has supplied the angles, this theorem identifies the configuration immediately. [Harvey and Moore, Appendix B](https://arxiv.org/pdf/1712.07986#page=24) give the conventional code description used in a physics application. Our second calculation derives the binary congruences as a check.

I found no argument in these sources that forces the starting point below from the ambient hypotheses.

## The failed product that points to a third family

The [earlier test](TwoVectorTest.md) starts with two unit vectors whose squares act like partially overlapping coordinate planes. It additionally asks that their product attain a length bound. Can we deduce equality from the two squares and their actions on the other state?

**No, even inside Moonshine.** Use [the lattice products](https://arxiv.org/pdf/1202.6107#page=4) with the [normalization of this project](PairControls.md#the-three-parts-of-weight-two). For orthogonal shortest vectors $\alpha,\beta$ write $u=\alpha/2$, $v=\beta/2$, $w=(u+v)/\sqrt2$, $t=(u-v)/\sqrt2$. Choose a unit $s$ perpendicular to them. Let $e_i$ be the coordinate stress and $F_{ij}$ the symmetric off-diagonal unit on two perpendicular directions. Let $m_\gamma$ be the normalized even momentum state of a shortest line. Set

$$
x=F_{ws},\qquad y=F_{wt},\qquad y'=(m_\alpha+m_\beta)/\sqrt2 .
$$

Then $m_\alpha^2=4e_u$, $m_\beta^2=4e_v$, $m_\alpha m_\beta=0$. The matrix $A$ acts on $m_\gamma$ by $(\gamma,A\gamma)/2$. Thus

$$
x^2=2(e_w+e_s),\qquad y^2=(y')^2=2(e_w+e_t).
$$

For $b=y$ or $y'$ these give $(x^2)^2=4x^2$, $(b^2)^2=4b^2$, $x^2 b=2b$ and $b^2 x=2x$. Yet $xy=F_{st}$ and $xy'=0$. Closing the second pair under multiplication gives only the span of $e_w,e_s,e_t,x,y'$, of dimension five. The six-dimensional matrix table cannot be inside that span.

Both pairs single out the same $e_w=(x^2 b^2)/8$. The product of $y$ and $y'$ is twice $(m_\alpha-m_\beta)/\sqrt2$. The three directions at $e_w$ are precisely the [three rotations](SharedFrames.md#3-two-further-rotations) from distinct families. The failure occurs because $x$ and $y'$ are edges in different families going to different positions. It gives a useful control for any proposal to select compatible coordinates.

## Next round

Use the [same VOA hypotheses](OneToTwentyFour.md#statement-and-a-test-using-only-multiplication). In weight two write $e^2=2e$, $\|e\|^2=1/2$, $ex=x$ and $\|x\|=1$. The measurement to force is

$$
\mathcal A_e(x)=\|x^2\|^2-\tfrac54\|e(x^2)-4e\|^2-\tfrac83>0.
$$

1. **Put most effort into existence.** Try to prove that the real algebraic set of charge-one stresses has positive dimension. A single real analytic arc suffices by [curve selection and the quartic](CoordinateQuartic.md#the-actual-families-of-solutions). Start by testing whether identities among products in grades three and four obstruct isolated real solutions. Keep separate the possibilities of an empty set, isolated points and genuine arcs. The [seven-direction example](FlatDirections.md#a-counterexample-when-holomorphicity-is-dropped) rules out counting infinitesimal directions alone.
2. **Use a different starting variable.** Look for a complex weight-two state with square zero. Writing it as $a+ib$ gives $a^2=b^2=w$ and $ab=0$. Pair with $\omega$ to see that $a,b$ are orthogonal with equal norm, then normalize them to be unit. A concrete target is $w^2=4w$. Indeed $s=w/2$ is then a charge-two stress and $sa=2a$, $sb=2b$ by saturation of the energy bound. Since $(w,a)=(b,ab)=0$, $e=(s+a)/2$ is a charge-one stress and $x=b$ passes the test with value $4/3$. Conversely a matrix plane gives $a$ as the difference of its two diagonal units and $b$ as its off-diagonal unit. Start with the complex square-zero variety and test whether its real norm constraints can force the target. Existence of the square-zero vector alone would not settle the scale. Use the [equal-division controls](PairControls.md) and the failed product above to eliminate tests which require a chosen pair to have maximal interaction. An identity that works only after a coordinate table is supplied will not settle existence.
3. **Test extension of the extra symmetries.** With a shared frame fixed, permutations preserve the 852-dimensional subalgebra. Check their action next on the 98,280 common lines and their products, then on the remaining 98,304 dimensions. The [one-coordinate sign obstruction](SharedFrames.md#7-why-the-rest-of-the-theory-matters) must fail any proposed extension test. The [code restriction](LeechFromProducts.md#3-a-sharp-restriction-on-signs) supplies concrete candidates. Permuting the lines is insufficient unless the values of the products also agree.
4. **Try to falsify the short route.** First check the two-descendant argument and the exceptional 69-dimensional case in [the main proof](OneToTwentyFour.md). Independently check the [mixed norm formula](CoordinateQuartic.md#a-mode-proof-of-the-norm-formula) with a nonzero energy-one component and the bijection in [the frame count](SharedFrames.md#6-counting-the-frames). If any step fails, retain the earlier conditional results and identify the first additional hypothesis required.

## A first check on the square-zero approach

The square-zero equation alone fails to fix the scale, even in the intended solution. In two perpendicular matrix planes take $a_i$ to be the difference of diagonal units and $b_i$ the off-diagonal unit. Put $z_i=a_i+\mathrm i b_i$. The two squares and their mutual product vanish over the complex numbers. For $0<t<1$ put

$$
z=\sqrt t\,z_1+\sqrt{1-t}\,z_2,\qquad
 w=(\operatorname{Re} z)^2=2t s_1+2(1-t)s_2,
$$

where $s_i$ is the sum of the two diagonal units of its plane. Then $z^2=0$, $w^2=8t^2s_1+8(1-t)^2s_2$ and $\|w\|^2=4(t^2+(1-t)^2)$. At equal weights $w^2=2w$. At unequal interior weights $w^2$ is not proportional to $w$, even when $\|w\|^2$ is arbitrarily close to four. This suggests studying extrema on the square-zero set. The missing step is to show that an extremum there exists at the required scale and satisfies the full vector equation.

## Review and reproduction

Independent AI reviews checked the scope of the mode and trace inputs, the exceptional case, the projection to 23 dimensions, and the frame and lattice counts. One review corrected a factor of two in a contradiction. The corrected comparison is 4 versus 8. These are proposed arguments for independent human review. The calculations below are arithmetic checks only. From the repository root run

~~~sh
python3 -B Classical/AxisMoments/flat_directions.py
python3 -B Classical/AxisMoments/one_to_twenty_four.py
~~~

The scripts use the Python standard library. The [new script](one_to_twenty_four.py) checks descendant coefficients, moment inversions, quartic identities, frame and code counts, and the two explicit pairs. It does not enumerate Moonshine states, prove the VOA identities or construct a qualifying point in an unknown theory. No part of this round used Lean.

[Licenses and reuse](../../LICENSING.md)
