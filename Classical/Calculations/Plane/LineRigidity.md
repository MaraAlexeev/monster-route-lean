# When two lines commute

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

[The construction](FromFlag.md) · [The earlier conditional proof](Forced.md) · [Files and verification](README.md)

**Question.** Must the second move convert the indicated sign changes into the right translations? In the earlier proof we assumed that the conjugated operators acted compatibly on the three spaces. Here we replace that assumption by a relation between two lines of the projective plane. In the incidence Coxeter group **any two lines commute**.

There is a qualification. A simultaneous change of basis preserves every word relation. We find exactly six independent signs if the small cycles are retained. The plane determines a common action up to this ambiguity. It cannot distinguish the 64 matrices in the given coordinates.

## 1. What is given and what follows

Keep the ternary vector space, the rotation $U$, and the point and star operations $p_i,s_i$ from [FromFlag.md](FromFlag.md). Use right actions $g^u=u^{-1}gu$. The form is the trace product on the symmetric matrices $A$, with the remaining displayed basis vectors orthonormal. In particular a symmetric off-diagonal unit has norm squared two. Use the following hypotheses on a linear isometry $x$.

1. $x^3=1$. It fixes the 24 diagonal units. On the singleton and tensor coordinates it cycles
$$
 \left(W_{d,i},\ (-1)^{P(d)}M_{d,i},\ (-1)^{d(i)}N_{d,i}\right).
$$
2. $(p_i x)^3=1$ at the four points on $L_0$, and $(p_i x)^2=1$ at the other nine. It commutes with $s_i$ for $i=1,3,9$.
3. For $1\le j\le12$ put $y=x^{U^j}$ and $p=p_{-j}$, with indices modulo thirteen. Require
$$
 x^{-1}p y=y^{-1}p x. \qquad (*)
$$

To see the last relation draw the two flags $P_0,L_0$ and $P_{-j},L_j$. The words represented by $x,p,y$ are $P_0L_0,P_0P_{-j},P_{-j}L_j$. Cancelling the repeated points leaves $L_0L_j$ on the left and $L_jL_0$ on the right. The star commutations in 2 are local too. The star at an infinity point is the central involution of the four-node $D_4$ diagram on the other three points and $L_0$, which includes $P_0$. See [the star calculation](Signs.md).

**Proposed theorem.** Every such $x$ equals $G^{-1}XG$ for an isometry $G$ commuting with $U$ and all the given Pauli operations, where $X$ is the explicit second move. In particular, after this one simultaneous change of coordinates, all twelve conjugated bit flips have the signed actions of [SignLift.md](SignLift.md). Neither the octad matrices nor the pair cycles are prescribed here.

If we also specify the usual pair cycles $A_{ij}\to B_{ij}+C_{ij}\to B_{ij}-C_{ij}\to A_{ij}$, there are **exactly 64 choices** of $x$. The change of basis can then be taken to be a sign change on some of six thirteen-element orbits in the octads. Literal equality of all the signed coefficients is false even if every further word relation is imposed.

The proof uses finite linear algebra and incidence checks. It does not use a group identification, simplicity, a list of group orders or a Monster package. The bit table, the choice of spaces, the rotation on them and the cycles in hypothesis 1 remain substantial input. The abstract incidence graph alone has many representations.

## 2. The reference solution

The explicit $X$ satisfies the local requirements by [FromFlag.md](FromFlag.md), [Forced.md](Forced.md) and [the signed checks](Signs.md). The new [line check](line_check.py) tests $(X^{-1}p_k U^k XU^{-k})^2=1$ at $k=1,2$ on all 196,884 coordinates for each value. This is $(*)$ for $j=-k$.

For efficiency use the six points off both lines. Choose one of the six and pair it with the other five. Products of the corresponding point operations are commuting diagonal signs. Their 32 common eigenspaces separate the probes as in [PointWord.md](PointWord.md). The checker tests constancy on the octads and equality on each triple at both ends. The rotation intertwines the two lists of point operations by construction, including on the tensor block by $gS=S\phi(g)$. The intervening $p_k$ preserves the first list since all point operations commute. Thus each side preserves the initial eigenspaces. A sum of one unused basis vector from each can be tested simultaneously. The largest space has dimension 8,468 in both runs. [Execution record](line-verification.txt)

Conjugate by $U^k$ to reverse the pair of lines, since $p_k^{U^k}=p_{-k}$. Multiplication of both point and line indices by three preserves the flag rules and conjugates the rotation to its cube. On the code it permutes the rows, on the short labels it respects the positive representatives and on the tensor it permutes the bit strings and positions. Uniqueness of the two orthogonal lifts of odd order gives the claimed conjugacy on the entire space. The cycles and octad sum are invariant under relabelling. The residues $\pm3^a k$ with $a=0,1,2$ and $k=1,2$ are all the nonzero residues modulo thirteen.

## 3. Comparing the visible entries

The local point and star equations separate the octads from one another and from the combined symmetric and pair space, as in [Forced.md, §2](Forced.md). On each octad put $J_{EE}=(-1)^{|E|/2}$. An affine point acts by $\pm J$. Thus $Jx$ is a symmetric orthogonal matrix. For the reference solution $JX=H$ is the normalized Fourier matrix with entries $(-1)^{|E\cap F|}/8$.

Call a short label **visible** if some power of $U$ takes it to a singleton, ignoring the sign. Otherwise call it **hidden**. An octad has 64 labels. Among the 759 octads, the numbers with 0, 1, 2 and 4 hidden labels are 648, 90, 12 and 9. There are 150 hidden octad labels and six hidden pair labels.

We claim that $x$ and $X$ agree in every octad entry whose row and column are both visible. Here are the two uses of line commutation.

**First use.** Conjugate the sign $z$ negating the tensor block by both sides of $(*)$. Let $w=z^x$ and $r=z^y$. The given cycles imply $w=\widehat{T_\Omega}$ and $r=w^{U^j}$, the same for either solution. On an octad symbol $E$ which becomes a singleton under $U^{-j}$, $w$ is positive and $r$ negative. The [two-line calculation](Partial.md) determines the action of $r^x$ there because on the other side it uses only the prescribed cycles. It therefore agrees with $r^X$. Conjugating the diagonal character $r$ through the reference Fourier matrix translates by $A$, the restriction of the translation part of $r$ to the octad. The two columns $E,E+A$ have prescribed ratios, and equality with the reference matrix propagates from one to the other. Symmetry of $Jx$ does the same for rows.

**Second use.** Consider one pair of indices $E,F$ on an octad. If $EU^j$ is a singleton, input its corresponding $M$ coordinate in $(*)$ and read the output at $FU^j$. The left side reads $x_{E,F}$ times a known sign. If $FU^j$ is also a singleton, the right side is prescribed. If it is an octad symbol, the right side needs only entries from that new octad whose row rotates back to a singleton. [The coefficient calculation](Corners.md) derives these statements.

The [coverage check](cover.py) joins the linked indices from the first use. There are 1,296 components, 150 of them hidden singletons in this graph. Among unordered pairs of visible components on one octad, including repeated components, 1,824 have representatives visible on the same turn. The remaining 24 use only first-round entries on their right sides. This proves the claim. There is also a [separate numerical check](corners.py) of those 1,848 coefficients.

## 4. From a large corner to a full octad

Put $K=Jx$. In visible and hidden order write
$$
 H=\begin{pmatrix}A_0&B\\ B^{\mathsf T}&C\end{pmatrix},
 \qquad K=\begin{pmatrix}A_0&B'\\ {B'}^{\mathsf T}&C'\end{pmatrix}.
$$
The common corner was proved above. The columns of $B$ are independent. Otherwise a nonzero function supported on at most four indices would have Fourier transform supported on at most four indices. The span of its translates would have dimension at most four, since translation acts by signs on its Fourier transform. A basis of at most four translates could cover at most sixteen positions. Yet the union of supports of all translates covers all 64.

By orthogonality $BB^{\mathsf T}=B'{B'}^{\mathsf T}$. Since $B$ has full column rank, both rectangular blocks have the same image and $B'=BO$ with $O$ orthogonal. Use a left inverse of $B$ on the left and its transpose on the right. This avoids any assumption that $B^{\mathsf T}B$ is invertible. The mixed block of $K^2=1$ gives $C'=O^{\mathsf T}CO$.

For $D=J$ and for each $D=p_i J$ at an infinity point, the cube relation gives $KDK=DKD$. Comparing the visible corners with the corresponding identity for $H$ gives
$$
 B O D_{\rm hid}O^{\mathsf T}B^{\mathsf T}=B D_{\rm hid}B^{\mathsf T}.
$$
Thus $O$ commutes with all four hidden restrictions. The [separation check](align.py) shows that their characters distinguish the hidden labels on every octad. So $O$ is diagonal with signs, and $x$ on the octad is $D_0 X D_0$ with $D_0$ given by signs on the hidden indices alone. This includes octads with no hidden indices, where equality already holds.

## 5. One more line makes the signs consistent

Write $H_0$ for the 156 hidden labels, and $\epsilon_i$ for the signs just found on the 150 octad labels. For now put $\epsilon_i=1$ on the six pair labels. Use $j=1$ and $Y=X^U$. Because both sides of $(*)$ are inverse isometries, the relation says precisely
$$
 (a x^{-1}p,\ b y^{-1})=(a y^{-1}p,\ b x^{-1}).
$$

Take visible octad symbols $a,b$ whose predecessors under $U$ are also octad symbols. Both stay outside $H_0$ under the rotation. Subtract the same equation for $X$. On the left the difference is
$$
 \sum_{h\in H_0}
  (\epsilon_h\epsilon_{hU^{-1}}-1)\,p(h)
   (aX^{-1},h)(bY^{-1},h),
$$
where $p(h)$ is the sign of $p$ at $h$. On the right the expression is the same with $a,b$ exchanged. The formula uses no unknown pair action, since the input of each inverse, in its own frame, is an octad. A nonzero term requires both $h$ and its predecessor to be octad symbols.

Take a transported octad and an original octad with just one hidden label $h$ in their intersection. Choose $a$ in the original octad with an octad predecessor and $b$ in the transported one whose original octad has no hidden label. Then the right side is zero. The left side has just the term at $h$ and both Fourier entries are nonzero. Hence $\epsilon_h=\epsilon_{hU^{-1}}$.

The [intersection check](align.py) finds 138 such edges between octad labels. On each of the six entirely octad orbits there are twelve consecutive links connecting all thirteen labels. On each of six more orbits there are eleven links connecting all twelve octad labels, with one pair label omitted. Assign that pair the same sign as the other twelve. Now the resulting sign change commutes with $U$ and all Pauli operations. Conjugate by it. The octads henceforth agree exactly with $X$.

**Shorter finish if the pair cycles are given.** Keep the six pair signs fixed at $+1$. There are six further links with $h$ a pair. For each, use its symmetric off-diagonal unit as $a$. The projection of $aX^{-1}$ on the target label is nonzero. The same subtraction applies because both actions on the pair cycles are known. The reverse side still vanishes since $bX^{-1}$ misses $H_0$. These 144 links leave only six free signs. [OrbitSigns.md](OrbitSigns.md) identifies their orbits with unordered pairs of lines and gives the converse. All 64 choices occur and are distinct. This proves the fixed-pair version.

## 6. Recovering the pairs when their cycles are omitted

At each coordinate pair use $b=B+C$ and $c=B-C$. For 273 of the 276 pairs, both labels become singletons on some common turn $U^{-j}$. Choose that $j$ and set $t=b p y$. This is a known tensor vector and equals $b p Y_j$ where $Y_j=X^{U^j}$. For the reference solution $(*)$ gives $tX^{-1}p=cY_j^{-1}$. Both results are unchanged on replacing $X,Y_j$ by $x,y$, since the first input is tensor and $cU^{-j}$ is a combination of singletons. Thus $t x^{-1}p y=c$, and $(*)$ gives $b x=c$.

Put $a'=c x=b x^{-1}$. It is orthogonal to every visible pair vector $b,c$ by the two expressions and isometry. Each infinity point operator $q$ has the same scalar sign on $b,c$, so $b(qx)^2=a'$. The cube law says $(a'q)x=b$, and therefore $a'q=a'$. Each of the six hidden pair symbols has some negative infinity sign, so $a'$ has no component there either. Hence $a'\in A$.

For a hidden pair input $u$, only the six hidden pair components and $A$ can occur in $u x^{-1}$, by orthogonality to the known triples. Use $j=1$. The six hidden pair symbols belong to six distinct transported octads. In each choose $v$ which is also an original octad symbol. In
$$
 (u x^{-1}p,\ v y^{-1})=(u y^{-1}p,\ v x^{-1})
$$
the right side is now known, and $v y^{-1}$ is supported on just that transported octad. It has a nonzero entry on the one selected hidden pair. This determines every pair coefficient of $u x^{-1}$ and gives the reference values. The choices are verified in [align.py](align.py).

Thus at any remaining pair $c x^{-1}=b+\eta$ for some $\eta\in A$. An affine point interchanges $b,c$, fixes $A$ and inverts $x$, giving $b x=c+\eta$. Composing with $x^{-1}$ gives $\eta x^{-1}=-\eta$, impossible for a nonzero vector since $x^3=1$. So $b x=c$ for every pair. The same infinity argument puts all $a'=c x$ in $A$.

## 7. A common choice of symmetric coordinates

The $a'$ form an orthogonal basis of the off-diagonal space because the diagonal units are fixed. [PairGram.md](PairGram.md) compares all inner products between the rotated bases, using $(*)$ once more. There is a subtlety here. In characteristic three, the trace-zero space has a one-dimensional radical. The [rank certificate](pair_gram.py) shows that the putative identification respects every linear relation, even on that line. The resulting isometry extends to $A$ and commutes with $U$. It takes the reference pair cycles to the recovered ones and commutes with the Pauli action.

Together with §5 this proves the proposed theorem. If the diagonal condition is omitted as well, [the final example in the Gram argument](PairGram.md) gives inequivalent actions satisfying every word identity of the reference action. The main open question is why one should select the particular singleton and tensor cycles and the fixed diagonal at the outset.
