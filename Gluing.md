# How to make the multiplications agree

*Part of [the comparison argument](Comparison.md). The scalar normalization theorem and the construction from projective fields are checked in Lean. Producing the fields in the required Moonshine cases remains open in this project.*

## The idea in ordinary language

Suppose you know how to multiply pieces, except that each multiplication comes with an unknown scale factor. You can double one answer or halve another. You have to make those choices once and live with them. If a longer calculation uses the same multiplication three times, your choice affects all three occurrences.

There is a useful way to picture the problem. Write two whole numbers on each piece. Multiplication adds the labels. A multiplication by one of the two basic pieces is then a step east or a step north on squared paper. The question becomes whether going east and then north gives the same correction as going north and then east.

Two things could go wrong. You might get different answers on opposite routes around one little square. Or the labels might repeat, so that walking straight ahead for long enough brings you back to the same label with the wrong scale. The proof handles these problems separately. First work on the whole sheet of squared paper. Then use the freedom left over to make the corrections repeat exactly when the labels do.

This is useful for the Monster because two extra directions let us compare pieces of Moonshine by reflection. The reflection needs a single algebra in which both pieces live. Here we prove how to assemble that algebra once the individual operations and their compatibility laws are known.

## Statement

Let $G$ be a quotient of $\mathbb Z^2$ by a subgroup with two independent generators. The coefficient group $H$ may be any abelian group. We write it additively. In the application $H=\mathbb C^\times$, so adding two coefficients means multiplying two nonzero complex numbers.

Let $(F,O)$ be a normalized abelian 3-cocycle on $G$ in the [convention used here](VOAProof/CocycleDescent.lean). Assume $O(x,x)=0$ for every $x$.

**Theorem.** There is a function $c:G^2\to H$, zero if either argument is zero, satisfying

$$
c(x,y)+c(x+y,z)=F(x,y,z)+c(y,z)+c(x,y+z),
$$

$$
c(x,y)-c(y,x)=O(x,y).
$$

This is a special case of the Eilenberg–Mac Lane trace theorem. We give a direct proof suited to the two lattices and to cyclic groups. For the relation to intertwining operators see [Carnahan, *Building vertex algebras from parts*, Remark 2.2.6 and Lemma 2.2.7](https://arxiv.org/pdf/1408.5215#page=20). Our $F$ represents his $F$ and our $O$ represents the inverse of his $\Omega$. This convention fixes which way to rescale a product.

## Proof

### 1. Integrate along a grid

Write $u=(1,0)$ and $v=(0,1)$. If the east and north increments $f,g$ satisfy

$$f(x)+g(x+u)=g(x)+f(x+v),$$

there is a potential with those increments and value zero at the origin. Sum $f$ along the horizontal axis, then $g$ up or down each column. The error in the desired horizontal increment is constant up each column by the displayed identity. It vanishes on the axis. [GridPrimitive](VOAProof/GridPrimitive.lean) includes negative coordinates.

### 2. Fix the first square

Pull $F,O$ back to the grid, keeping the same letters. Set $c(x,u)=0$ and $c(x,v)=A(x)$, where $A$ vanishes on the vertical axis and

$$A(x+u)-A(x)=O(u,v)+F(x,u,v)-F(x,v,u).$$

This is an ordinary recursion along each row. For each fixed $x$, start $c(x,0)$ at zero. For $t=u,v$ prescribe

$$c(x,y+t)-c(x,y)=c(x+y,t)-c(y,t)-F(x,y,t).$$

The two prescriptions agree around every square. Substitute the recursion for $A$ and the discrepancy is the difference of the pentagon identities on $(x,y,u,v)$ and $(x,y,v,u)$. Step 1 gives $c$. At $y=0$ the prescribed generator values are recovered.

For arbitrary $z$, take the difference of the two sides of the first equation of the theorem. The pentagon on $(x,y,z,t)$ says the difference is unchanged on replacing $z$ by $z+t$. It vanishes at $z=0$, hence everywhere. This proves the first equation. See [GridAssociator](VOAProof/GridAssociator.lean).

### 3. Three diagonal checks

Put $D(x,y)=O(x,y)-c(x,y)+c(y,x)$. Substituting the first equation into the two hexagons shows that $D$ is additive in each variable. Its diagonal vanishes at $u,v,u+v$. The constant $O(u,v)$ in the recursion for $A$ was chosen precisely to give $D(u,v)=0$. Expanding $D(u+v,u+v)$ now gives $D(v,u)=0$. These four entries determine the whole form. See [GridBraiding](VOAProof/GridBraiding.lean).

### 4. Make the answer periodic

Let $a,b$ generate the period subgroup freely. On each of its cosets, prescribe increments $c(x,a)$ and $c(x,b)$ in the two period directions. They agree around each period square by the first equation and $c(a,b)=c(b,a)$. Every cocycle term with a period argument reduces to a unit term downstairs.

Step 1 gives a potential $p$ on each coset. Choose $p(0)=0$. Replace $c(x,y)$ by

$$c(x,y)+p(x)+p(y)-p(x+y).$$

This preserves both equations. The new function vanishes when its second argument is $a$ or $b$. The first equation makes it periodic in the second variable. The second equation makes it periodic in the first as well. It therefore descends to $G$. This proves the theorem. See [PeriodCorrection](VOAProof/PeriodCorrection.lean) and [CocycleDescent](VOAProof/CocycleDescent.lean).

For the subgroup in the [two-circle construction](Comparison.md), the periods in the two generator coordinates are exactly $(n,0)$ and $(0,2n)$. The quadratic weight formula makes the diagonal phase trivial. A cyclic group alone uses periods $(n,0)$ and $(0,1)$. See [GluePeriods](VOAProof/GluePeriods.lean) and [GlueTrace](VOAProof/GlueTrace.lean).

## From the scalars to a vertex operator algebra

Assume integral fields with the sector projections and exchange law in [ProjectiveFields](VOAProof/ProjectiveFields.lean). For fields from sectors $i,j$ acting on sector $k$, the two orders of multiplication agree after clearing the pole and including the exchange factor

$$B(i,j,k)=F(i,j,k)-F(j,i,k)-O(i,j).$$

Rescale the operation of sector $i$ on sector $j$ by $c(i,j)$. The two equations of the theorem give

$$c(j,k)+c(i,j+k)+B(i,j,k)=c(i,k)+c(j,i+k).$$

Thus the two corrected orders agree after clearing the pole. This is ordinary locality. Every field in sector zero acts exactly as before, since $c(0,j)=0$.

[GluedLocality](VOAProof/GluedLocality.lean) proves locality for arbitrary sums of sectors. With the grading, vacuum and conformal laws in [GluedGrading](VOAProof/GluedGrading.lean), [GluedVOA](VOAProof/GluedVOA.lean) constructs an actual LeanVOA vertex operator algebra. It checks truncation, creation, translation, the Virasoro relations and the other defining laws. In particular the construction preserves the neutral actions needed in the comparison.

## What reaches Moonshine

[CircleSummands](VOAProof/CircleSummands.lean) specifies the individual copies and two opposite states **before** gluing. Their nonzero second pole survives rescaling. With the Fricke weight, [GluedReflection](VOAProof/GluedReflection.lean) constructs the reflection and identifies the destination up to conformal isomorphism. This argument needs no rationality or holomorphicity theorem for the auxiliary algebra.

The [weight theorem](VOAProof/NoZero.lean) supplies the Fricke weight whenever the first twist has no current. If it has a current, the [return criterion](VOAProof/ReturnCriterion.lean) identifies the destination as Leech. What remains for reflection is to construct the projective fields and specified copies. The full route also needs the Leech identifications and the independent group comparison.
