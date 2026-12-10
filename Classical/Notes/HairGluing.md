# Recovering all distances by gluing quadratic forms

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private proof for review. See the [independent model check](HairGlueReview.md) and the [stronger rigidity question](HairMetricRigidity.md).

Take the actual Moonshine sheets of [HairDistances](HairDistances.md). Keep the finite set $`X`$ of meeting points, the subsets belonging to the individual sheets, and the distances **within** each subset. Forget the distances between points that have no common sheet.

**Claim.** These data recover the whole distance table by linear algebra. In particular their permutation group is the Monster. They also recover the distances between arbitrary points on the continuous sheets, given their locations in the sheets.

Here is the main dimension statement. Take all real functions on $`X`$ that on each sheet are restrictions of quadratic forms evaluated on unit representatives. This space has dimension **196884**. Every such function is restriction of a unique linear functional on the real weight-two space.

The proof concerns the actual gluing pattern. It uses the known Moonshine construction to prove the dimension and identify the answer. The recovery algorithm itself uses neither that construction nor a group action. There is no assertion about arbitrary abstract gluings with the same local counts or about incidence with all within-sheet geometry forgotten.

## 1. The space to be bounded

Write $`V`$ for the real weight-two space. Use the following inputs from [the meeting description](HairAxisGeometry.md), [the triality construction](LeechReason.md), and [the local group and lattice calculations](GlobalGeometry.md).

* The sheets are indexed by conjugates of the sign $`z`$. At $`z`$ the sheet spans a space $`A_z`$ of dimension 300, identified with the real symmetric matrices by $`uu^t\mapsto e(u)`$ for unit $`u`$. The fixed space $`V^z`$ is $`A_z`$ together with one line $`B_\lambda`$ for every shortest Leech line $`\{\pm\lambda\}`$. Thus $`\dim V^z=98580`$.
* The extraspecial group $`Q_z`$ above the binary lattice $`\Lambda/2\Lambda`$ fixes $`A_z`$ pointwise. On $`B_\lambda`$ it acts by $`(-1)^{(v,\lambda)}`$ for a lift of $`v`$. These characters are distinct and nontrivial by unimodularity and the minimum. Commutators in $`Q_z`$ use the same binary pairing.
* Two sheets are adjacent if they meet. The neighbors at $`z`$ are the two lifts $`t,zt`$ over each frame class $`b`$ of norm eight. These three sheets share the 24 coordinate stresses of that frame. Call the three nonidentity signs of $`K=\langle z,t\rangle`$ a line of signs. This terminology refers to the binary group. In lattice coordinates a line will still mean a pair of opposite directions.
* The adjacency graph is connected. For instance the stabilizer of $`z`$ and a triality taking $`z`$ to a neighbor generate the group, and both preserve the component of $`z`$. See [Crossings](Crossings.md) and the generation reference in [LeechReason](LeechReason.md).

Form $`R`$ by taking a **separate** symmetric matrix space for every sheet and imposing only equality of the rank-one projectors at identified points. There is a natural map


```math
p:R\longrightarrow V.
```


It is equivariant. A symmetry acts on each sheet span by its actual linear map to the image sheet span, and respects the displayed identifications. Each individual summand embeds in $`R`$ since its composite to $`V`$ is injective. We also write $`A_z`$ for its image in $`R`$, specifying the ambient space when needed.

Meeting projectors span each summand. In standard Leech coordinates suppress the denominator $`\sqrt8`$. There are the coordinate lines $`8e_i`$, and on any four positions all vectors with entries $`\pm4`$ and zeros elsewhere have norm eight and lie in the lattice. Averaging their projectors with the product of two specified signs isolates the corresponding off-diagonal entry. This proves the assertion and identifies $`R^*`$ with precisely the functions in the claim.

We will show that $`p`$ is an isomorphism. In particular the use of the actual representation below to test images never assumes that a relation there already holds in $`R`$.

## 2. One frame gives an exact small space

In $`R`$ put


```math
D_b=A_z+A_t+A_{zt},\qquad E_z=\sum_b D_b.
```


Each $`D_b`$ has dimension at most $`24+3\cdot276=852`$ because the diagonal is shared. Its image has exactly this dimension. Indeed in the root neighbor the three off-diagonal terms at positions $`i,j`$ are products $`x_i x_j,y_i y_j,w_i w_j`$ of three orthogonal current types. The first is the original mixed oscillator. The other two span exactly the two even momentum lines for


```math
\lambda=4(e_i+e_j),\quad 4(e_i-e_j)
```


in suppressed coordinates. **Each** of the two products has a nonzero component on **both** lines, since each transverse current combines both opposite root states with nonzero coefficients. This is the two-position calculation in [GlobalGeometry §3](GlobalGeometry.md).

Consequently $`p`$ is injective on $`D_b`$, and its image is $`A_z`$ plus the 552 shortest lines of two-coordinate type in frame $`b`$. Say $`b`$ carries those labels. The whole $`Q_z`$ preserves $`D_b`$, since it may exchange the two lifts. Thus **already in $`R`$** this space splits into $`A_z`$ and one line of each of those 552 characters. The averaging operator


```math
P_\lambda=|Q_z|^{-1}\sum_{g\in Q_z}\chi_\lambda(g)g
```


is the same operator on $`R`$ for all frames. We must identify the lines $`P_\lambda D_b`$ for different frames carrying the same $`\lambda`$.

## 3. A tetrad gives seven mutually adjacent signs

Keep the coordinate frame $`b=[8e_i]`$. Choose any tetrad $`T`$ of four positions and let


```math
c=\left[4\sum_{i\in T}\epsilon_i e_i\right],
                    \qquad \epsilon_i=\pm1.
```


Changing one sign adds $`b`$. Both $`c`$ and $`c+b`$ are frame classes distinct from $`b`$. Let $`u`$ be either lift over $`c`$. Since $`(b,c)`$ is even, $`u`$ commutes with $`K`$. We claim that **all seven** nonidentity signs of $`\langle K,u\rangle`$ are pairwise adjacent.

Here are the chart details behind this assertion. In the notation of [LeechReason](LeechReason.md), the common subalgebra of the Klein group is $`U=V_L^+`$ in the root neighbor $`V_N`$. Its pointwise stabilizer in Moonshine is exactly $`K`$. Indeed the four simultaneous eigenspaces are distinct simple $`U`$-modules, so a pointwise stabilizer acts by scalars. Nonzero products between the pieces make these scalars a character. All four characters already occur in $`K`$.

On $`U`$, the restriction of $`u`$ is the lattice character from the displayed representative of $`c`$. This same formula extends to $`N=L\cup(\alpha_1+L)`$, with $`\alpha_i=4e_i`$ in suppressed coordinates. Its pairings with every $`\alpha_i`$ are $`0`$ or $`\pm2`$ in actual units. Hence the character fixes all root currents, commutes with their zero modes and commutes with the simultaneous rotation on $`U`$.

Let $`r`$ be a Moonshine triality lifting that rotation, cycling $`z,t,zt`$. It follows that


```math
r^{-1}ur\in uK,\qquad r^{-2}ur^2\in uK.
```


In particular in the chart of $`t`$ transported by $`r`$, the sign $`u`$ has frame label $`c`$ or $`c+b`$ in the **same indexed coordinates**. The same holds for $`zt`$ and for every member of $`uK`$. All three members of the original line are therefore adjacent to all four outsiders. Two outsiders have product a nonidentity member of $`K`$, and adjacency to that member completes their line. This proves the claim.

In the transported chart of $`t`$, the meeting of $`t`$ and $`u`$ includes a point supported exactly on $`T`$, with all four entries of absolute value $`1/2`$ on the unit sphere. Indeed either parity of the tetrad signs has such representatives. Regard this point as a vector $`v`$ of $`R`$. It belongs to $`A_t\subset D_b`$ and to $`A_u\subset D_c`$ by the imposed equality. For any pair $`i,j`$ inside $`T`$, the corresponding transverse product in $`p(v)`$ has nonzero coefficient. No other position pair contributes to its two momentum labels. Thus for either such $`\lambda`$,


```math
0\ne P_\lambda v\in P_\lambda D_b\cap P_\lambda D_c.
```


Both lines coincide. This is the only identification needed for the first dimension bound.

## 4. Connectivity while keeping a shortest label

Fix a shortest line $`\lambda`$. A frame carrying it is equivalent to a perpendicular shortest partner line $`\mu`$. The correspondence sends $`\mu`$ to $`[\lambda+\mu]`$. Indeed $`\lambda+\mu`$ and $`\lambda-\mu`$ have norm eight and belong to this same frame. Conversely writing $`\lambda`$ on a coordinate pair determines its other shortest line on that pair uniquely, and the sum gives the frame. Every shortest line occurs, for example by lattice transitivity.

Use the usual sextet operation. Every tetrad determines a partition into six tetrads such that each two form a Golay octad. In each tetrad apply $`I-J/2`$ with $`J`$ all ones, and additionally negate one block. This preserves the lattice. Its new frame has a signed tetrad representative on **every** block. We can first orient coordinates by a Golay flip. The needed facts and references are in [GlobalGeometry §3](GlobalGeometry.md) and [Fairbairn §2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r18/pdf/#page=4). In particular Golay flips allow arbitrary prescriptions on up to seven positions by dual distance eight.

Start in any carrying frame with $`\lambda`$ on positions 1 and 2. A change by a sextet keeping these two positions together is allowed by §3, using that very block as $`T`$. The line stays two-coordinate in the new frame, since the block matrix fixes differences and takes sums to minus complementary sums. We may relabel after each change.

Given any target partner $`\mu`$, make it two-coordinate as follows.

* If its numerators are all odd, choose a tetrad containing positions 1 and 2. Orient so that the sum there is 2 modulo 4. Changing one of its signs toggles this condition. The sextet operation makes these four entries even and hence the whole vector even by uniform parity.
* An even shortest vector is two-coordinate or has eight entries $`\pm2`$ on an octad $`O`$, with even minus parity. In the latter case $`O`$ contains both positions 1 and 2 or neither, by perpendicularity. If it contains both, take a tetrad in $`O`$ containing them. If it contains neither, take the octad through 1, 2 and any three positions of $`O`$. Its intersection with $`O`$ has size four, by the Steiner property and the possible octad intersections. Use this intersection as tetrad. In either case the sextet divides $`O`$ into two tetrads and keeps 1 and 2 together in one of its blocks. This follows since the five octads through a tetrad supply precisely its five complementary blocks.
* Orient signs so the first half of $`O`$ has odd minus parity. The other half then does too since Golay flips meet $`O`$ evenly. The block matrix takes each half to a single entry $`\pm4`$ up to position. Thus $`\mu`$ is now two-coordinate.

At this point either $`\mu`$ is already the other line on the same pair or it is on a disjoint pair. In the latter case $`[\lambda+\mu]`$ is exactly a signed tetrad change covered by §3. This connects all carrying frames while identifying the character line at every step.

By §2, $`E_z`$ is therefore spanned by $`A_z`$ and at most one line for every shortest label. All occur independently in the actual image. We obtain


```math
p:E_z\xrightarrow{\ \sim\ }V^z.
```


Write $`s_z`$ for its inverse with values in $`R`$.

## 5. Adjacent sections agree

For adjacent $`z,t`$ the two sections coincide on $`V^z\cap V^t`$. To see this, we show that the image of $`E_z\cap E_t`$ already contains that entire space.

Use the frame $`b`$ over which $`t`$ lies. On $`V^z`$, the sign $`t`$ is the momentum character of $`8e_i`$ in suppressed coordinates. It fixes $`A_z`$ and exactly the even-numerator shortest labels, the two-coordinate and octad types. The common $`D_b`$ accounts for $`A_z`$ and the two-coordinate labels.

Every octad label becomes two-coordinate in a single new sextet frame by the second and third steps of §4, now without any prescribed pair. Call that frame $`c`$. It has a signed tetrad representative. By §3 both lifts over $`c`$ are also neighbors of $`t`$. Consequently **all of** $`D_c`$ lies in $`E_z\cap E_t`$, and its image contains the desired line. This proves agreement.

## 6. A line of signs now supplies the entire space

For any line of signs $`K`$ choose a simultaneous eigenbasis of $`V`$. Every basis vector is fixed by some nonidentity member of $`K`$, since a binary character on a group of order four has nontrivial kernel. Equivalently the joint eigenspaces split $`V`$ into the common fixed part and three other parts each fixed by exactly one of the three signs. Thus there is a unique linear section $`s_K:V\to R`$ extending the three sections. On the common part they agree by §5.

For the rank-three group in §3 the same argument supplies one section extending all seven. Indeed on each joint eigenspace choose any fixing sign, with independence by pairwise agreement. Each single-sign fixed space is itself the sum of its fixed joint eigenspaces. Consequently all the lines in this group give **the identical map** $`V\to R`$.

The lines through $`z`$ are indexed by frames. Each sextet change connects two such lines inside a rank-three group from §3. All frames are connected by these changes. For a direct proof, pick a shortest label carried by the target frame. The odd and octad reductions of §4 without a prescribed pair make it two-coordinate in at most two changes. Now use §4 keeping this label to reach the target in at most three more changes. Hence all lines through $`z`$ give the same section. The same holds at every sheet.

Connectedness of the sheet graph now identifies **all** line sections with one map $`s:V\to R`$. Its image contains every $`A_z`$ and so is all of $`R`$. Since $`ps=1`$, this proves the asserted isomorphism and the function-space dimension.

## 7. Recover the metric without naming any sign

On each sheet form the matrix with entries $`1-d(x,y)^2`$. This is the Gram matrix of the unit projectors for the trace pairing. Its column space is exactly the restrictions of quadratic forms there. Impose membership in these column spaces on a single real function on $`X`$. Denote the resulting space by $`F`$.

In $`\mathbb R^X`$ with counting measure form the orthogonal projector $`\Pi`$ onto $`F\cap\mathbf1^\perp`$. This has rank 196883. The centered points $`a_x=e_x-\omega/24`$ have mean zero, also seen by summing first on the frames. The column space just obtained consists of $`x\mapsto (a_x,v)`$ for primary vectors $`v`$, by the isomorphism and the constant function from $`\omega`$.

The operator $`\sum_x a_x\otimes a_x`$ on the primary space is a positive scalar by irreducibility, since it is symmetric and invariant. Its trace is $`|X|\,23/48`$. Hence the centered Gram matrix and distances are


```math
G=\frac{|X|(23/48)}{196883}\,\Pi,\qquad
      d(x,y)^2=G_{xx}+G_{yy}-2G_{xy}.
```


This proves the recovery prescription. No optimization over possible ambient metrics is needed. The formula selects the actual invariant metric. By itself the projector argument makes no uniqueness claim for arbitrary Euclidean completions.

For a further point of a continuous sheet, express its projector linearly in the meeting projectors of that sheet using the same local Gram calculation. The coefficients sum to one by the trace. Thus the centered vector has the same expansion, giving distances to all other points by bilinearity.

Finally any permutation respecting the sheet subsets and their internal distances preserves $`\Pi`$. It therefore preserves all distances, so belongs to the Monster by [HairDistances](HairDistances.md). The converse holds by construction. The linear system is finite but extremely large.
