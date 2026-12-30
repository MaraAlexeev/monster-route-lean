# Four triangles on one drawing

*Proof for review. The symmetry of the signed moves is an extra hypothesis.*

Take the starting octad $O=12345678$. In the December 29 numbering let $A$ be the move distinguished by $1239$ and $g$ the move distinguished by $9,10,11,12$. In each row the distinguished block is bold.

| Move | Six blocks |
|---|---|
| $A$ | **1239** · (4,10,11,12) · (5,14,19,24) · (6,16,17,23) · (7,15,20,21) · (8,13,18,22) |
| $g$ | 1234 · 5678 · **(9,10,11,12)** · (13,14,15,16) · (17,18,19,20) · (21,22,23,24) |

**Do $A$, then $g$, then undo $A$.** As coordinate operations these two moves commute. On positions 5 through 8 and 13 through 24, the two ordinary reflections operate on the rows and columns of a four-by-four array. On the remaining eight positions, $A$ divides them as $1239$ and (4,10,11,12). Substitution in the four-entry rule gives the same product in both orders. The return acts on the starting octad as $g$, which preserves the starting rays by the row rules and the support of its two blocks there. This says nothing yet about the signs on the two marks.

Use $i-j$ and $i+j$ for the edge rays $4(e_i-e_j)$ and $4(e_i+e_j)$. Brackets give the minus set of a row of eight entries of magnitude two on the starting octad. By the three edges of $ijk$ we mean the three difference edges.

| Card | Starting triangle | What the return does to the three rays | Bit tested |
|---|---|---|---|
| 1 | Three edges of 123 | Fixes all three | $a$ |
| 2 | Three edges of 567 | Fixes all three | $d$ |
| 3 | $2-4$, [2356], [3456] | Fixes all three | $c$ |
| 4 | $2+5$, [ ], [25] | Exchanges the edge and [25] | $e$ |
| 5 | $1+2$, $1+4$, $2-4$ | Gives $3+4$, $2+3$, $2-4$ | $b+b'+c$ |

Compare the product of the three signs arriving on the image triangle with the product there in the initial drawing. For the first four cards one can equivalently compare $A$ with $A$ followed by $g$ on their shared triangle. The sign product on the starting triangle and the signs of $A$ then cancel.

**Claim.** Under the symmetry assumptions below, passing all five cards is equivalent to passing every return. When the lift of $g$ squares to a switch on the marked rays, the first four suffice. This includes involutory lifts. One can instead check that the single three-move return takes the initial list into its 256-list orbit. This last statement asks for orbit membership. An angle comparison against just the initial point is weaker.

## The signed hypothesis

Use bits, with addition for multiplication of signs. Start with a reference family of lifts known to pass all returns for this starting switch orbit. The positive transport convention with the initial signs positive is one example. For each elementary move $s$, let $f_s(r)$ be its sign relative to the reference, on input ray $r$. Both lifts act on the rays by $s$. Use the actual inverse for a reversed step. Denote by $V$ the ordinary switch space on all rays, consisting of $r\mapsto y\cdot r/8\bmod 2$ for legal lattice rows $y$. The coordinate operations preserve $V$ by substitution.

Here is a precise sufficient symmetry assumption on the *relative* signs.

1. The class of $f_s$ modulo $V$ depends only on its sextet. Relabeling by a code-preserving permutation transports this class.
2. For a fixed sextet, if a legal set $h$ meets each block evenly, negating the coordinates in $h$ preserves this class.

**One template suffices in addition to signed relabeling.** For this variant, begin with equivariance of the relative classes under code-preserving coordinate permutations, keeping the distinguished block as part of each label. In the sextet of $g$ take $T=(9,10,11,12)$, $T'=(13,14,15,16)$, and let $h$ negate the octad $(9,10,13,14,17,18,21,22)$. It suffices to add
$$
r\longmapsto f_{s_T}(hr)+f_{s_{T'}}(r)\quad\in V,
$$
where $s_T$ denotes the move distinguished by $T$. This compares the two ways to implement $s_T h=(s_T h s_{T'})s_{T'}$ when the monomial factors match the reference modulo switches. The proof at the end derives both assumptions from this one template and signed relabeling. The template is an identity on the whole marked action modulo switches, which can involve many ray values. It is extra to the scalar tests.

Equivalently, the triangle products of the relative signs agree under these operations. The kernel argument below justifies that wording. Neither condition follows from the coordinate maps alone. For instance, one can change a single signed incidence in an individual lift.

One way to supply the hypotheses is to have signed monomial actions agreeing with the reference modulo switches and to require the corresponding signed identities modulo switches. Changing the distinguished block introduces a block-pair negation, relabeling is conjugation, and $s h=h' s$ for the block-even negation has $h'=s h s$ monomial. On a block with two negative positions conjugating the diagonal by $I-J/2$ swaps the two positions of each sign, up to signs. These identities must hold on the marked space modulo switches. It is enough to verify the two displayed conditions directly if there is no separate choice of monomial lifts.

## What the six bits mean

For every sextet the relative sign function, after adding an ordinary switch, has the following form. The same six bits work for all sextets.

| Input ray | Bit |
|---|---|
| Edge inside one block | $a$ |
| Edge between blocks | $b$ |
| Row on two full blocks, odd minus count on each | $b'$ |
| Row on two full blocks, even minus count on each | $c$ |
| Octad row on four pairs | $d$ |
| Octad row on a triple and five singletons | $e$ |
| Odd row | $0$ |

The proof that this table follows from the signed hypothesis is given below. The table is also a shorter local hypothesis when it follows directly from a proposed rule for the marks.

For a word followed on a triangle, add the three entries at each step. Switches contribute zero. At the last step $A^{-1}$ the signs are read at its *output* triangle as signs of the forward $A$. The four-entry row rule gives the following table. A letter repeated twice cancels, and $u$ denotes an odd row with entry zero.

| Card | Enter $A$ | Enter $g$ | Leave $A^{-1}$ |
|---|---|---|---|
| 1 | $aaa$ | $aaa$ | $aaa$ |
| 2 | $bbb$ | $ddd$ | $bbb$ |
| 3 | $bee$ | $cuu$ | $bee$ |
| 4 | $bee$ | $euu$ | $bee$ |
| 5 | $abb$ | $b'b c$ | $abb$ |

A capital B in the replay denotes the bit $b'$. For instance, the two coordinates of $2-4$ are in different $A$ blocks. The image is a row on $1234$ and (9,10,11,12), with an even number of minus signs in each. Both starting octad rows in that card have odd images. The fifth card uses $1+2$, which $A$ takes to $3+9$ up to sign, across two $g$ blocks.

If the lift of $g$ squares to a switch, the triangle sums for $g$ on a triangle and its image agree. To see this for the relative signs, the reference square also has zero triangle sums because the reference passes all returns. Indeed, take an arrival carrying a starting triangle to the triangle to be tested, apply the square, and undo the arrival. The arrival signs cancel since the square fixes every ray. Such arrivals exist by the triangle reduction in the December 29 note. Take three difference edges on three different blocks. One sum is $b$ and its image sum is $b'$. Thus $b=b'$ without the last card.

After the tests, $a=c=d=e=0$ and $b=b'$. There is a reason why the last free bit cannot hurt. Write $q(r)$ for the indicator that the ray is an octad row and $m(r)$ for its oddness. For any elementary move $s$, the surviving table with $b=b'=1$ equals

$$
q(r)+q(sr)+m(r)+m(sr).
$$

Indeed $q+m$ is the indicator of a nonedge. The only changes between edges and nonedges are cross-block edges exchanging with the two-full-block rows of odd block parity. Along any word the expression telescopes. On the starting drawing $q+m$ is the sign reversal of all octad rows and no edges, which is an actual switch there. Every omitted switch remains a switch after transport. Hence every return preserves the initial orbit. Necessity follows because a return preserving the orbit preserves every triangle product, and the reference does so too.

The number of tests is sharp for scalar triangle comparisons under these two assumptions alone. Starting with the positive reference, any six-bit table gives signed moves satisfying the assumptions and using actual inverse maps. Its only harmless assignments are the two just found. Every triangle comparison gives one linear bit, so at least five are needed. For the involutory version, impose $b=b'$ and add $e\,m(r)$ to every move's table. This does not change triangle sums and makes every lift involutory. On the two odd classes the new value is $e$, which matches the triple-and-five-singleton class it can exchange with. The signs in this involutory family are invariant under every block-even negation $h$. Thus paired moves in one sextet and the words $s h s$ realize the prescribed monomials with positive signs, using paired moves for each octad in a decomposition of the diagonal. These five free parameters leave one harmless bit, requiring four tests. Stronger assumptions may restrict this family further.

## Why switches are exactly the kernel

The following elementary details also fix the conventions for the proof of the six-bit table. Let $C$ be the binary Golay code, $\mathbf1$ the all-ones word, and $L=C/\langle\mathbf1\rangle$. The odd rays are
$$
u_i(z)=(-1)^z(\mathbf1-4e_i),\qquad z\in L.
$$
A coordinate sign change adds its codeword to $z$.

Suppose a bit on each ray sums to zero on every root triangle. On difference edges the bit is $x_i+x_j$ by the triangles through a vertex. On sum edges it is $x_i+x_j+t$ by the triangles with two sum edges. In each octad, starting from the all-positive row and flipping four disjoint pairs returns to the original ray. The four sum-edge bits must add to zero, so $x$ meets every octad evenly. Octads span $C$, whence $x\in C$ by self-duality. To see spanning, a weight-twelve word meets an octad through five of its positions in exactly six, giving another octad by addition. The full set and the complements of octads split into octads in a sextet.

Subtract the switches of $2x$ and, if necessary, $\mathbf1-4e_1$ to clear the edges. Two-position flips leave a constant bit $b(X)$ on the rows of each octad $X$. The difference of $u_i(z)$ and $u_j(z)$ is an edge, so the odd bit is $w(z)$ independent of $i$. For $i$ outside $X$ the difference of $u_i(z)$ and $u_i(z+X)$ is a row on $X$. Consequently
$$
w(z)+w(z+X)=b(X).
$$
Since octads span the code, $w(z)+w(0)$ is a linear functional $b$ on $L$. Every such functional has the form $k\cdot z$ with $k$ of even weight. The switch of $4k$ realizes $b(X)$ on octads and $b(z)$ plus a constant on odd rays. Adding the switch of $8e_1$ toggles the constant. This proves the kernel statement and the following useful fact. A switch zero on edges has exactly the form $b(X)$ on octads and $b(z)+t$ on odd rays.

## Removing the sign changes one at a time

Fix a sextet. Write $D$ for the index-two subspace of $L$ meeting every block evenly. Intersections all have the same parity since any two blocks form an octad. A single block is not legal, so the parity is nontrivial. Write $h r$ for coordinate negation by $h\in D$. Write $f$ for a relative sign function satisfying the hypotheses.

For each $h$, the difference $f(hr)+f(r)$ is a switch. It is zero on edges whose two endpoints are on the same side of $h$. By the edge formula its value on all crossing edges is one constant. This constant is the same for every nonzero $h$, since any two nontrivial cuts have some pair that both separate. Subtracting the switch of $\mathbf1-4e_1$ if needed makes every such difference zero on the edges.

The preceding kernel description now writes the difference on octads as $b_h(X)$, and on odd rays as $b_h(z)+t_h$, with $b_h$ a linear functional on $L$. Successive sign changes give $b_{h+k}=b_h+b_k$. Applying one twice on odd rays gives $b_h(h)=0$. The bilinear expression $B(h,z)=b_h(z)$ therefore extends uniquely to an alternating form on $L$ since $D$ has codimension one. Indeed it is symmetric on $D$ by polarization and one more basis vector needs only its zero self-pairing.

If $X,Y$ are disjoint octads and $X\in D$, then $B(X,Y)=0$ since negating $X$ fixes all rays supported on $Y$. If neither is in $D$, the complement of their union is a block-even octad disjoint from $Y$, and gives the same pairing by alternation. Thus $B$ vanishes on every disjoint pair.

### The small incidence lemma

Every such form has
$$
B(X,Y)=|x\cap X\cap Y|\pmod 2
$$
for some $x\in C$, and the same formula holds on the entire code.

Fix an octad $X$. All legal sets disjoint from $X$ are generated by the disjoint octads. The only further possible nonempty set is the complement of $X$, since a word of weight twelve there would leave a legal four-set. Thus $B(X,Y)$ depends linearly only on $Y\cap X$. Every even subset of $X$ occurs as an intersection, by self-duality and the absence of a smaller nonempty legal subset in $X$.

For a pair $p\subset X$ the resulting value on $p$ agrees for any two octads meeting exactly in $p$, by symmetry of $B$. These comparisons connect all 77 octads through $p$. In fact 60 others meet $X$ in four positions, by choosing the other two inside $X$ and one of four other octads through the four-set. Of the 16 meeting $X$ exactly in $p$, six contain any specified position outside $X$, since $21-\binom62=6$. If $Y$ meets $X$ in four positions, these 16 octads have 24 incidences with the four positions of $Y$ outside $X$. Each gives zero or two incidences. Therefore four meet both $X$ and $Y$ exactly in $p$.

We have a single value on each pair. The three pair values on any triple sum to zero by linearity inside a containing octad. Hence the values are $x_i+x_j$. On each octad their sum over a pairing vanishes by alternation, so $x$ meets each octad evenly and belongs to $C$. This proves the formula, by spanning.

### Finishing the normalization

Subtract the switch of $2x$. Its change under $h$ is the switch of $4\mathbf1_{x\cap h}$, whose octad functional is exactly $b_h$. All that remains under each $h$ is a constant on the odd rays. These constants add under successive changes, so they define a linear functional on $D$. Extend it to $L$ and subtract the corresponding edge-zero switch. Now $f$ is invariant under $D$ on individual rays.

A switch invariant under $D$ must vanish on the edges. Indeed its common sum-edge bit must be zero, since block-even signs can exchange the two signs of an edge. Its remaining edge part is $x_i+x_j$ with $x\in C$. Invariance on the octad rows forces $|x\cap h\cap X|$ even for every $h\in D$ and every octad $X$. The alternating form given by this triple intersection then vanishes on all of $L$ by codimension one. Taking two octads meeting just in any specified pair gives $x_i+x_j=0$.

For a coordinate permutation $\sigma$ preserving this sextet, $f(\sigma r)+f(r)$ is now a $D$-invariant switch, hence independent of $i$ on $u_i(z)$. But $f(u_i(z))$ itself depends only on $i$ and the common block parity of $z$, by $D$-invariance. For each parity this gives a coloring of 24 vertices that every such permutation either preserves or reverses. The translations described below can fix a whole block while moving any chosen vertex to any other in a second block. This forces constant color in each block. All block permutations occur, so the colors are constant altogether. Thus the difference switch is zero on all odd rays, and hence zero everywhere by the edge-zero description. This proves actual permutation invariance.

## Counting the eight types without a group table

In each block label vertices by the four elements of $\mathbb F_2^2$. Choose zero in each block by taking an octad with odd block counts and using the single or missing vertex. Such an octad exists since octads span the code. In the block-even code record the sum of the labels selected in each block. This is blank for zero or four positions, and names an opposite-edge pair for two. The kernel consists of the 32 even unions of blocks. Hence there are 64 six-slot patterns. A nonzero one needs at least four occupied slots, since by complementing an even number of blocks one can leave just the pairs, adjusting parity at one occupied block. Any three symbols thus determine the pattern, and every choice of three occurs. To reconstruct a block-even word from a pattern take the specified pairs through zero and complement any even number of blocks. The parity of complements follows from orthogonality to the chosen odd-count octad and the even number of occupied slots.

For completeness, after relabeling the three nonzero vertices independently in each slot the pattern has the form
$$
(x,y,z,x+y+z,x+\alpha y+\beta z,x+\beta y+\alpha z).
$$
Indeed every coefficient in the last three slots is an invertible binary two-by-two matrix, so normalize the fourth slot and the $x$ coefficients. Any two of $I,\alpha,\beta$ have invertible difference by the three-slot rule. Thus $\alpha,\beta$ are the two distinct order-three elements of $\mathrm{GL}_2(2)$. In the last slot their positions must be interchanged. They are conjugate, so either order gives the same code up to relabeling. This derivation works for any ordering of any sextet. It proves transitivity on ordered sextets and supplies the simultaneous cycling of the three nonzero axis names.

Translation within the blocks by any allowed six-slot pattern preserves the code. On an even word it toggles the choice of pair in exactly the slots where both patterns are nonzero and different, an even number by comparing the weights of their sum and the summands. On the chosen odd-count octad the change is the canonical selection of pairs through zero for the translating pattern. This proves the asserted translation property.

Edges now give two types, and odd rays give two types by the parity of $z$. For an octad consisting of two full blocks the allowed signs can be varied arbitrarily with fixed parity in each block, by the three-slot rule and whole-block complements. This gives two more types. For a four-pair support choose its two blank blocks, then its pattern, using the simultaneous cycle for the three possibilities. Translations vary any three of the occupied pair choices independently, giving all eight allowed choices. The triple-and-five-singleton supports are also transitive, since translations vary their six single or missing vertices by the full 64-pattern space.

This proves the template assertion. Keep $T,T'$ fixed in that order. By the preceding transitivity the template holds with $h$ replaced by every four-pair octad using both those blocks. Comparing any two such equations makes the class for $s_T$ invariant under the difference of their negations. These differences span the block-even code. Indeed, changing two of the four pairs to their opposites gives any desired block-pair union, since any two blocks together with $T,T'$ fit in a four-block support. For each support the three nonzero patterns sum to zero, so differences give all three modulo whole-block pairs. Number $T,T'$ as slots four and five in the six-slot formula. The patterns with just one of $x,y,z$ nonzero use both slots, have weight four, and span all the patterns. Invariance passes to products. Thus all block-even negations act trivially on the class, and the template gives equality of the two distinguished-block classes. Ordered-sextet transitivity gives both conclusions everywhere.

On either of these last two supports every even choice of signs is available from $D$. To check this, the annihilator of the block-even subcode in the ambient binary space is $C+\langle H\rangle$ for one block $H$. A word in the extra coset supported in the octad would have weight four, since the coset is doubly even and the octad itself is legal. The only weight-four words in this coset are the six blocks, by uniqueness of the sextet through $H$. Neither support contains a block. This proves the eight-type assertion.

Finally the two invariant switches $m(r)$ and $m(sr)$ clear both odd classes. For $u_i(z)$ with even block counts of $z$, the image under $s$ is odd. For odd counts it is even, by the sum modulo four in any block. The two switch columns on these two classes are thus independent. The remaining six bits are exactly those stated. Choose one such representative at a single sextet. Relabel it, using the same table at every distinguished block. By the signed hypothesis each actual relative sign function differs from this representative by a switch.

[Independent coordinate check](one_return.py) · [Recorded output](one_return.txt)

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
