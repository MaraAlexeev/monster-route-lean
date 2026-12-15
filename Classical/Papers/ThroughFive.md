# Why consistency through weight five cannot distinguish Moonshine

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

## Abstract

The multiplication on the first nontrivial space of a Moonshine candidate satisfies four trace identities. How soon can the full theory impose another condition? We show that every positive real table satisfying these identities passes the [reconstruction tests](Recursion.md) through weight five. The proof counts copies of one cubic tensor in the squared norm of a proposed identity. If the count is at most twelve, the four trace identities already fix the answer. One term appears to exceed this limit. A cancellation with coefficient 156 brings it back within range.

## 1. What the result says

Fix a commutative algebra $B$ of real dimension $196884$, with unit $j=\omega/2$, positive invariant metric, $(j,j)=3$ and the [four ordered trace laws](Capacity.md). Let $P=j^\perp$ and $F_x y$ be the projection of $xy$ onto $P$ for $x,y\in P$. The only variable tensor is

$$
 f(x,y,z)=(F_x y,z),\qquad xy=F_x y+(x,y)j/3.
$$

**Theorem.** For every such table the Gram matrices in the reconstruction are positive semidefinite through weight five. The prescribed spanning maps are surjective and the required zero modes descend and are self-adjoint through that weight. In particular all tests of [the reconstruction paper, §§2–4](Recursion.md) with constructed grade at most five pass.

The statement concerns a definite list of tests. It does not assert that every consequence of the VOA axioms involving low-weight vectors has been exhausted. For instance a calculation between two weight-five states can pass through weight six. Nor do we assert the existence of a second table.

Here is the distinction between the input and the proof. We take an **arbitrary** table obeying the four laws. To prove an identity about it we sometimes evaluate a scalar for the known Moonshine algebra. This is justified only where we first show that the scalar is the same for every allowed table.

## 2. When a calculation transfers

Count one vertex for each use of $f$. Contracting indices with the metric costs no vertices. In this convention the inner product and the scalar part of multiplication are free. A scalar built by contracting at most twelve copies of $f$ has a value independent of the table. We use here the [short-diagram lemma and its integer check](../AxisMoments/FifthFromRanks.md).

Recall the argument. A closed contraction is a graph with three edges incident to each vertex. Loops, double edges, triangles and squares reduce by the four trace formulas. A graph with girth at least six would need at least fourteen vertices, by counting vertices out to distance two from the ends of an edge. In a remaining pentagon the five outer neighbors are distinct. Two must be adjacent, since otherwise at most two vertices would have to receive ten edges. Permute the attachments to get a square. The proved alternating remainder in the fifth trace relates the two graphs up to sign and shorter graphs.

**The test for an identity.** Take the squared Euclidean norm of its error. For example, an operator with four cubic vertices in each coefficient and two external indices restricted by projectors of degree two gives at most

$$
 4+4+2+2=12
$$

vertices. Each external projector occurs only once in this count by idempotence. If the error vanishes for Moonshine then its squared norm is zero for every table, so the identity transfers. This applies to coordinate tensors of arbitrary rank, provided the indicated count holds.

## 3. The spaces needed through weight five

In the reference VOA take physical modes $a[m]=a_{1+m}$ and $T=L_{-1}$. Use orthogonal copies of the following spaces for Virasoro primaries. All matrix spaces carry the ordered Hilbert–Schmidt metric.

| Weight | Space | Dimension |
|---|---|---:|
| 0 | Vacuum line | 1 |
| 2 | $P$ | 196,883 |
| 3 | $U=\mathcal L$ | 21,296,876 |
| 4 | $G$ | 842,609,326 |
| 5 | $N=\Lambda^2 P\ominus U$ | 19,360,062,527 |

Here $U$ and $G$ are respectively the skew and symmetric matrix spaces in [the projective model](Quadrics.md). Put $K_0(H)=\sum_i F_{e_i}HF_{e_i}$ in an orthonormal basis of $P$, $m^*x=F_x$, and let $\operatorname{Alt},\operatorname{Sym}$ be the two transpose projections. We use

$$
\begin{aligned}
 Q=\Pi_U&=(K_0+I/3)\operatorname{Alt}/282,\qquad
 \Pi_N=\operatorname{Alt}-Q,\\
 54\Pi_G H&=(K_0+7I/3)H-\tfrac8{41}m^*mH-\tfrac5{213}\operatorname{tr}(H)I_P
 \qquad(H=H^t).
\end{aligned}
$$

In the second line first take the symmetric part if needed. Each of these projectors uses at most two copies of $f$. The formulas follow immediately on the six [orthogonal blocks](Quadrics.md) and make sense for every candidate.

Take the same finite Virasoro descendant spaces over these labels as in the reference, with the numerical Gram matrices at charge 24. The primary labels have the indicated multiplicities by the [character and pair calculation](../Notes/Orbifold-next.md#the-span-through-weight-four). This gives positive coordinate spaces without assuming the existence of an extension. We define a single weight-two mode on them by taking its reference formula below and inserting the candidate cubic. No change of basis to Moonshine is involved.

The isometric identifications of the three matrix labels with the reference primaries are the restrictions of the pair maps

$$
 H\longmapsto \frac{1}{c_h}\sum_{a,b} H_{ab}\,a[2-h]b,
 \quad (c_3,c_4,c_5)=(\sqrt{564},\sqrt{54},2),
$$

where $a,b$ range over an orthonormal basis of $P$. On these particular subspaces the pair states are already primary. For the first two this is [the action calculation, §3](PhysicalAction.md). For the last see [the skew calculation in weight five](../Notes/Orbifold-next.md#weight-five). The orthogonal complements in the tensor square have zero pairing with the corresponding primary space, by the same Gram formulas.

First count a matrix entry between two primary vectors, leaving each projector off until that label is summed. The conformal part of an input acts by Virasoro matrices. For $x\in P$ the costs are as follows.

| Labels | Formula or reason | Copies of $f$ at most |
|---|---|---:|
| Vacuum and any label | Vacuum and creation laws | 0 |
| $P,P$ | $(xy,z)$ | 1 |
| $P$ and a matrix label | The pair maps just displayed and their adjoints | 0 |
| $U,U$ and $G,G$ | Compressed $F_x H+H F_x$ with factors $141/52$ and $3$ by [the action theorem](PhysicalAction.md) | 1 |
| $U,G$ | The commutator with $F_x$ from [the Jacobi calculation, §4](Jacobi.md) | 1 |
| $U,N$ and $G,N$ | The two mixed formulas in §4 below | 1 |
| $N,N$ | The formula in §4 | 3 |

The same count holds between descendants. Move the Virasoro operators through the single mode by commutation until they reach primaries or leave numerical Gram entries. This changes only the mode index and numerical factors since $[L_k,x[m]]=(k-m)x[k+m]$. Equivalently this rule defines the descendant entries on the abstract spaces in a fixed descendant basis. The only vacuum relation one needs in these grades is generated by $T\mathbf1=0$. The reference formulas define mutually adjoint modes, as is also seen directly by reversing these commutations.

## 4. The exceptional block

Write $L_a$ for multiplication by $a$ and $d=\dim P$. For skew matrices $H,K$ and $x\in P$ define, with $a,b,c,d'$ ranging over an orthonormal primary basis,

$$
\begin{aligned}
 A_x(H,K)&=\sum H_{ab}K_{cd'}(xa,c)(b,d'),\\
 J_x(H,K)&=\sum H_{ab}K_{cd'}(x(ac),bd'),\\
 J_{0,x}(H,K)&=\sum H_{ab}K_{cd'}(F_x F_a c,F_b d').
\end{aligned}
$$

Here $J$ uses the full products. Both scalar intermediate terms give $A/3$ by simultaneous reversal of the two skew pairs, and the double-scalar term vanishes. Hence $J=J_0+2A/3$. All three tensors are symmetric in $H,K$.

Use $x[m]=x_{1+m}$. First work in the known Moonshine VOA. For $H\in N$ put

$$
 \psi_H=\sum H_{ab}a[-3]b .
$$

These states are primary, with $(\psi_H,\psi_K)=4(H,K)$. Indeed the skew weight-three map kills $N$. The skew weight-four map factors through its derivative, and the weight-five formula follows from [Capacity §§1–3](Capacity.md). They exhaust the weight-five primaries by the [dimension count](../Notes/Orbifold-next.md). In particular $\sum H_{ab}a[-2]b=\sum H_{ab}a[-1]b=0$.

The mixed adjacent identities give

$$
\begin{aligned}
 x[1]\psi_H&=\sum H_{ab}\big((xa)[-2]b-a[-2]\,(xb)\big),\\
 x[2]\psi_H&=\sum H_{ab}\big(2(xa)[-1]b-a[-1]\,(xb)+(x,b)Ta\big),\qquad T=\omega[-1].
\end{aligned}
$$

The terms with leftmost $x[0]$ have vanished by the preceding two zeros. Testing against weight-four or weight-three primaries only uses the raw symmetric or alternating pair coordinates, respectively. In particular these two mode blocks each use **at most one** primary cubic before endpoint projection.

For $H,K\in N$, the adjacent relation at $(0,-3)$ on $B$ gives

$$
 (x[0]\psi_H,\psi_K)=8A_x(H,K)-\sum H_{ab}(x[-1]b,a[2]\psi_K).
$$

The two surviving products of a weight-two input with $x$ in the two $[-3]$ terms each give $4A$. The $x[-1]\sum H_{ab}a[-2]b$ term vanishes. Inserting the preceding $a[2]$ formula gives the sum being subtracted as $J-2A$. To see this, use

$$
 (x[-1]b,u[-1]v)=(xb,uv)+(xu,bv)-(xv,bu),\qquad
 (x[-1]b,Tc)=2(xb,c).
$$

Every product with two successive multiplications contracted against $H$ or $K$ vanishes, since $\sum H_{ab}L_aL_b=0$ and likewise for $K$. This follows by skewness and the commutator formula $[L_a,L_b]|_P=(K_0+I/3)(ab^t-ba^t)$, with both sides killing the scalar direction. The surviving terms from $2(ac)[-1]d'$ and $-c[-1]\,(ad')$ are $2J$ and $-J$ after swapping $c,d'$ in the second one. The term $(a,d')Tc$ gives $-2A$ by reversing $a,b$. Thus in the isometric coordinates $H\mapsto\psi_H/2$ the zero-mode block is

$$
 \boxed{(x[0]\psi_H/2,\psi_K/2)=(10A_x(H,K)-J_x(H,K))/4.}
$$

## 5. Cancelling the extra vertices

**Claim.** On $N\times U$ one has $J=156 A$. On $N\times N$ the two tensors are linearly independent.

The Gram of $A,J_0$, summed over orthonormal bases of $P,N,\mathcal L$ and divided by $d$, is

$$
 \begin{pmatrix}
 1432709330/6627&667642547780/19881\\
 667642547780/19881&311121427265480/59643
 \end{pmatrix}.
$$

Its determinant is zero and the ratio of the off-diagonal to the upper left is $466/3$. Thus $\|J-156A\|^2=0$. When the second skew slot ranges over $N$ instead, the determinant is $19345872497530932072720/2209>0$.

The [exact contraction and arithmetic certificate](../Calculations/Extremal/Cross156.md) use at most ten vertices. They also test the second claim. The distinction between the two domains is essential in the next step.

Consider specifically the map $V_3\to V_5$

$$
 D_{x,y}(0,-2)=x[0]y[-2]-y[-2]x[0]-x[-1]y[-1]+y[-1]x[-1]-(xy)[-2].
$$

By bilinearity it suffices to take each of $x,y$ primary or equal to $j$. For $x=j$ the weight-five zero mode is the numerical operator $5I/2$. For $y=j$ the image of $y[-2]$ consists of descendants, so it has no $N$ component. Now consider $x,y$ primary.

The source labels are the vacuum, $P,\mathcal L$ and the target permits all five labels.

| Term | Intermediate grade | Cost before endpoint projections |
|---|---|---|
| $x[0]y[-2]$ | 5 | $1+2+1$ except for $N$ to $N$, treated below |
| $-y[-2]x[0]$ | 3 | $1+2+1$ |
| $-x[-1]y[-1]$ | 4 | $1+2+1$ |
| $y[-1]x[-1]$ | 4 | $1+2+1$ |
| $-(xy)[-2]$ | none | $1+1$ |

In the first term with both intermediate and final labels $N$, fix the final $K\in N$ and let $H$ be a skew representative of the unprojected $y[-2]$ output of cost at most one. Taking its skew part costs no vertices. The orthogonal projection is $\Pi_N=\operatorname{Alt}-Q$. By the claim and symmetry in $H,K$,

$$
 (10A_x-J_x)(\Pi_N H,K)=(156A_x-J_x)(H,K)-146A_x(\Pi_N H,K).
$$

The first summand costs at most $3+1$, the second at most $1+2+1$. The factor $1/4$ in the isometric block is numerical. Simply treating $J$ as a scalar multiple of $A$ on $N\times N$ would be false by the control above.

Thus every entry of the tested difference costs at most four cubic vertices before endpoint projection. In the squared Hilbert–Schmidt norm the two copies require one projector for each external primary label by idempotence. Summing over orthonormal $x,y$ costs only metric contractions. **The total is at most $4+4+2+2=12$ vertices.** The closed scalar therefore has the same value as in the reference VOA, namely zero. Positivity of the chosen coordinate metrics forces the identity on the proposed table. No higher graph value is required. This verifies the weight-five adjacent test described here and makes no assertion about compositions of two $N$ zero modes at later grades.


## 6. Recovering the recursion

We now identify the positive coordinate spaces with the successive Gram quotients. Three points need checking.

**Mixed commutators.** Suppose $m,n\ge1$ and the peak weight in $a[m]b[-n]$ is at most five. Both outer grades are at most four. The intermediate grade of the shifted term $a[m-1]b[1-n]$ is at most four as well. An intermediate $N$ in the first product therefore joins two ordinary blocks. None of these terms uses the $N,N$ block. Each composition costs at most $1+2+1$ before external projection. Hence the identity

$$
 [a[m],b[-n]]-[a[m-1],b[1-n]]
 =(ab)[m-n]+\binom m2\delta_{m,n}(a,b)I
$$

transfers by §2. The same argument covers (A) of the reconstruction paper at lower grades and translation $[a[0],T]=a[-1]$ through grade five. In the latter, $TV_4$ has no primary $N$ component. The only remaining instance of (A) was treated in §5.

**Spanning.** Derivatives and $L_{-2}=\omega[-2]$ give all the required descendants in grades four and five. Indeed each negative Virasoro mode of index $-k$ for $k\ge3$ is a multiple of $[T,L_{1-k}]$. The primary pieces $U,G,N$ come from the three pair maps in §3. The assertions that these pair maps give precisely the indicated copies are single-mode tensor identities with at most two projected endpoints, hence transfer too. At grade five the third map uses $a[-3]$. The relation $a[-3]=[T,a[-2]]$ on $B$ transfers by the same count. This proves the required smaller span $TV_{h-1}+B[-2]V_{h-2}$ for $h=4,5$.

**Identification.** On the formal symbols at grade $h$ send $a[-m]u$ to its value in the positive coordinate space. The map is onto by spanning. By the mixed commutators its pullback metric is exactly the recursive Gram matrix. Thus the latter is positive semidefinite and its radical is precisely the kernel. This identifies each quotient and its creation and lowering maps. The grade-three zero modes are the prescribed ones by the action formula. At grades four and five, (A) and translation identify the two prescriptions for the zero modes on the spanning symbols. Since the coordinate operators are self-adjoint and $L_0$ is the grading operator, the symmetry and grading tests follow. This completes the induction through five.

A [direct calculation at grade four](../Calculations/Extremal/FourthTest.md) gives an independent check of the symmetry equation there.

## 7. The next place to look

The result removes a possible shortcut to uniqueness. If a competing table satisfies the four laws, recomputing the tests above cannot exclude it.

The next untested Gram matrix is the one at weight six. For example the mixed commutator with $m=n=1$ on weight five uses a commutator of two zero modes **on weight five itself**. One can no longer invoke the argument excluding two successive uses of the exceptional block. A useful next calculation is to isolate the remaining contractions there and determine whether any of them can vary among four-law tables. Failure of a vertex count alone would prove nothing about their values.
