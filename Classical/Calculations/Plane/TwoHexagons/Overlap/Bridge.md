# Eleven comparisons for the generated construction

[Overview](README.md) · [Two overlaps](Four.md) · [Limit on shortcuts](Limits.md)

**Proposed theorem.** Work in the [marked geometry](../OneDrawing/ShortReturns.md#starting-data) with the prescribed common turn. First [check the signs on the old marks](Old.md), or take the bilinear ordering as given. The motion on the two new spaces is initially arbitrary subject to orthogonality. Eleven pairs of routes suffice to exhibit, inside the candidate operations, a subgroup conjugate to the reference group of ordinary moves and the turn. This subgroup uses selected words for the signed relabelings, one given fold, the display half-turns, and the turn. To prove equality for a list of independently supplied folds we have to check the other folds too.

We count **pairs of routes**, each tested on a whole grid. A route can be a long word. The [bound of 39](../OneDrawing/ShortReturns.md) concerns a different list. We make no claim that eleven is minimal.

## Measurement

Write $M=U\oplus W_0$ for the old space and $W=W_1\oplus W_2$ for the new space. The half-turns $h,z$ have signs $(-,+,-)$ and $(+,-,-)$ on the three $W_i$ and fix $U$. By matching $T^i x$ with $\tau^i x$ for $x\in W_0$, $i=1,2$, we may identify the given turn $T$ with the reference turn $\tau$. This leaves the old coordinates fixed and says nothing about the ordinary motions on $W$.

For two routes $L,K$ agreeing on $U$, take each of the [49,152 grid points](../OneDrawing/Sixteen.md) $x=a+b$ with $a\in U$, $b\in W_0$ unit. Compare $Lx$ with $Kx$ and $Khx$. Require inner products below one for distinct points. Abbreviate the test by $L\sim_0 K$. The two readings sum to two. Hence $Lb=\pm Kb$. The grid vectors $b$ span $W_0$ and are connected by nonzero inner products, so the test is equivalent to agreement up to **one common sign** on $W_0$.

For ordinary words agreeing on $M$, write $L\sim K$ if they agree on $W$ up to a single sign, equivalently up to $z$ on the full space. This stronger comparison is stable under multiplication and conjugation by ordinary words. Step 3 realizes it with two grid tests.

## 1. Recover the signed relabelings with four grid tests

Let $B$ be the [reference group](../Slots24/Partners.md#2-transfer-the-old-action-to-the-new-spaces) of even switches, their turned versions, selected permutation lifts, and $h,z$. An even label satisfies $b(m,v)=0$ for the lattice pairing, with $m=[8e_1]$. The [two-generator calculation](../Slots24/TwoGenerators.md) gives $B=\langle a,c,h,z\rangle$ where
$$
a=G_\pi,\qquad c=X_{2t}Y_{2e}G_\sigma
$$
for the two octads given there. The [reference identities](../Slots24/Partners.md#2-transfer-the-old-action-to-the-new-spaces) give $\tau^{-1}B\tau=B$. They also show that $B$ has no nontrivial sign character trivial on $h,z$. Indeed the sum of an even label around the 23-cycle is zero or $m$. This kills such characters on even switches and their turned versions. The odd powers 23 and 21 for $\pi$ and $\pi\sigma$ kill them on the permutation lifts.

Choose ordinary words $A,C$ matching $a,c$ **on the old space only**. For $g=A,C$ with reference counterpart $g_*$, and for $i=1,-1$, choose an ordinary word $r_{g,i}$ matching $\tau^{-i}g_*\tau^i$ on $M$. Test
$$
g T^i\sim_0 T^i r_{g,i}.
$$
The routes agree on $U$. The right side uses $r_{g,i}$ only on the old space. So $g$ agrees with $g_*$ on each new half up to a possibly different sign.

**Use each letter an even number of times.** All of $B$ preserves the halves separately. In a word with even counts of both $A$ and $C$, including inverses, both sign errors cancel. We can use $h,z$ freely. The reference images of these words form a normal subgroup of $B$ with elementary abelian quotient of rank at most two. A nontrivial quotient would give a sign character trivial on $h,z$. So these images fill $B$. This gives exact words for all of $B$ without knowing the errors. One can search the finite reference group recording both parities. We claim no efficiency bound for this search.

## 2. One comparison gives the missing exchange

Choose an ordinary word $u$ whose coordinate action takes $m$ to an odd label $q$. Apply the folds on $1239,1234,1235$ in that order. After two steps $8e_1$ has become
$$
(6,-2,-2,2,\ 0,0,0,0,\ 2,-2,-2,-2,\ 0^{12}).
$$
The sum on $1235$ is two. Hence the third fold gives an odd row, so $b(m,q)=1$. As the image of $m$, its quadratic value is zero. Only the coordinate action of $u$ is used to choose it. With just $A,C,F$ available, realize each of these three coordinate folds by conjugating $F$ by a word in $A,C$ with the desired permutation coordinates, using the projection of $B$ from step 1.

Put $R=uhu^{-1}$. It is an involution with old action $X_q$, regardless of the action of $u$ on $W$. Put $p=[\mathbf1-4e_1]$. Use an exact word $E$ from step 1 for $X_{p+q}$, an even switch. Then $P=ER$ matches the reference mirror $X_p$ on $M$. Test
$$
PT\sim_0 T^{-1}P.
$$
The reference mirror reverses $\tau$, so this determines $P$ on $W_1$ up to sign. Removing $E$ gives $R=\pm X_q$ there. The reference switch $X_q$ exchanges $W_1,W_2$ since it anticommutes on $W$ with $h$. Both $R$ and $X_q$ square to one. They must agree up to the **same** sign on $W_2$ by taking inverses. Thus we have the mirror up to $z$ and, with $B$, all ordinary reference operations whose coordinates are signed permutations. Indeed $B$ covers the signed permutation coordinates and all even switch corrections, and $R$ supplies the odd coset.

## 3. Two views determine an ordinary equality

Suppose the ordinary words $L,K$ agree on $M$. Use the same $u$ as above. Test
$$
LT\sim_0 KT,\qquad LuT\sim_0 KuT.
$$
These tests say that $K^{-1}L$ acts by a scalar sign on each of $W_1$ and $uW_1$. Those are the positive eigenspaces on $W$ of $h$ and $R$. The two involutions anticommute there. For a unit vector $v\in uW_1$, $hv$ belongs to the opposite eigenspace of $R$, so $\langle v,hv\rangle=0$. Therefore
$$
\left\|\frac{v+hv}{2}\right\|^2
=\left\|\frac{v-hv}{2}\right\|^2=\frac12.
$$
The two spaces have zero intersection and together span $W$. They are also nonorthogonal, so both scalar signs agree. We have proved $L\sim K$. Using $RT$ instead of $uT$ would give two perpendicular halves and would miss this last step.

## 4. Check one fold with six grid tests

Take the lift $F$ of the fold on the first consecutive block and write $S$ for a reference lift with the same old action. Use the two [explicit overlaps](Four.md) $D_1,D_2$. Compare
$$
F^2\sim S^2,\qquad F D_i F^{-1}\sim S D_i S^{-1}\quad(i=1,2).
$$
Use **only the certified words from steps 1 and 2** for the $D_i$ and all right sides. Each has signed permutation coordinates, and its old target is computable without any unknown action on $W$. Changing its certified lift by $z$ has no effect. The three comparisons take two views each. By the [single-fold calculation](Four.md), $F$ agrees with $S$ up to $z$, possibly after one change of coordinates fixing $M$ and acting by $P_m\otimes I$ on $W$. This change preserves the signed permutation operations up to $z$ and replaces $\tau$ by $h\tau$. Either turn generates the same group together with $h$.

That costs $4+1+6=11$ grid comparisons. Permutations move the distinguished four positions to every tetrad, which determines its partition. Hence conjugating this one fold and correcting by available switches supplies the reference action over **every** fold. The reference itself passes, since its comparisons are equalities up to the permitted signs. All of this concerns the chosen construction. It does not verify the relations of the eighteen switches from the plane.

## Which operations are covered?

* **If we construct the other folds by relabeling**, the eleven tests suffice for the subgroup just exhibited. The auxiliary words used during the tests need not all lie in this subgroup as individual letters.
* **If the independently supplied generators are $A,C,F,h,z,T$** with the specified old actions, two more grid comparisons suffice for the whole group. Take the exact even-count substitutes $\widehat A,\widehat C$ from step 1. Compare $g uT\sim_0\widehat g uT$ for $g=A,C$. Step 1 already determines each $g$ up to a sign on each half. A vector in $uW_1$ has nonzero components on both, so the signs coincide. This gives a bound of thirteen.
* **If all 10,626 folds are supplied independently**, compare each remaining fold to its constructed counterpart with the same old action using step 3. We get $11+2(10{,}626-1)=21{,}261$ grid comparisons after the old check. The first fold is covered by step 4. The constructed counterparts are words in the supplied generators, and the full group contains $z$. These two inclusions give equality. The [reflection example](Limits.md) explains why just checking a representative fold cannot work in this setting.

Throughout, the old tests precede the count. The method trades route length for fewer route pairs. It supplies no implication from the bare incidence diagram to the required angle bounds.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
