# Why 24 bits cannot carry the puzzle

**Proposed lower bounds for review.** Every permutation model distinguishing two generators in the eighteen-switch presentation has **at least 16,779,263 states**. This is 2,047 more than $2^{24}$. Every linear model distinguishing two generators over a field of characteristic other than two has dimension at least 196,584. These claims concern actions, including nonlinear puzzle moves on arbitrary subsets of binary words. A certificate of noncollapse need not be such an action.

The inputs are the affine completion in [Affine inverse](../AffineInverse.md) and elementary fork identities in [Directions](../../SETDimension/Directions.md) ``1–4. Below I supply the missing parallel cases for the affine diagram, where four of the projective lines are absent in the dual notation. The calculation uses just the affine drawing and a binary orbit count. It uses no Monster identification, field representation of the Monster, group order or neighborhood count. A strictly smaller proof of noncollapse remains open.

## The affine calculation

Call the twelve line switches $p_i$ and the nine point switches $M$. Write $i\in M$ when line $i$ passes through point $M$. Lines commute with lines and points with points. For $a,b,c,d\in M$ distinct put

$$
s_d=(Mp_ap_bp_c)^3,\quad Y_{ab}=(p_ap_b)^M,\quad [u,v]=u^{-1}u^v.
$$

The affine comparisons make $s_d$ independent of the choice of $M$ on $d$. In particular $s_d$ commutes with each point on $d$. By the four-node fork, $s_d=[p_bp_c,Y_{ab}]$. Thus $[s_d,p_i]=1$ whenever $i\ne d$ by choosing $M$ on $d$ off $i$.

For $i$ missing $M$ define $r(i,a)$ to be the two other lines through $i\cap a$ when that intersection exists. If $i$ and $a$ are parallel take only their third parallel. Write $p_R=\prod_{j\in R}p_j$. When both intersections exist the two-fork identity of Directions `1 gives

$$
[s_i,Y_{ab}]=p_{r(i,a)}p_{r(i,b)}.
$$

Indeed both joins in that proof occur in the affine diagram. To commute $s_i$ with $s_d$ for $d\ne i$, choose $M$ on $d$ off $i$, then choose $a,b$ among the other lines avoiding the one parallel to $i$. The formula shows that $s_i$ and $s_i^{Y_{ab}}$ both commute with $p_bp_c$, giving the assertion by the fork commutator.

The affine four-leaf fork of Directions `3 now applies. Its signed coordinate calculation gives a common involution or identity $z=[s_i,p_i]$ centralizing every line and star, and $z^M=z w_M$ where $w_M=\prod_{j\in M}s_j$. Commonality first holds for intersecting lines, hence for all by connectivity. In particular $Y_{ab}$ centralizes $z$ since $p_ap_b$ commutes with $zw_M$.

If $z=1$, all $w_M=1$. Multiplying over the three points on $i$ gives $s_i$ times the product of all stars outside its parallel class. Thus all stars of a class agree, making each central since the three parallels cover the plane. The $D_5$ argument of Directions `3 applies immediately. Take a point $N$ on one retained leaf away from $M$. It misses the other leaves, so centrality of $s_d$ identifies those two line switches. A point incident with only one then gives equality on an edge and the connected diagram collapses. Hence $z\ne1$ in every model under consideration.

## The triangle repairs the missing fork

Fix $M$ and a line $i$ missing $M$. Let $a$ be its parallel through $M$. Define the error

$$
E(M,i)=[s_i,Y_{ab}]\,p_{r(i,a)}p_{r(i,b)}
$$

using any other $b$ through $M$.

* It does not depend on $b$. For another choice $c$, use $Y_{ab}=Y_{bc}Y_{ac}$ and the known fork identity for $b,c$. The extra factors miss $M$, so commute with $Y_{ac}$.
* It commutes with every line. Indeed $Y_{ab}$ exchanges $p_a,p_b$, sends $p_c$ to $p_cp_ap_b s_d$ and $p_d$ to $p_dp_ap_b s_c$, and fixes the other lines, by the four-node fork. Thus $s_i^{Y_{ab}}$ has exactly the same commutators with the lines as $s_i$, using $z^{Y_{ab}}=z$.
* It commutes with every point $N$ on $i$. Choose $b$ missing $N$. Then $N$ commutes with $Y_{ab},s_i$ and all three correction factors.

Take such an $N$ and name the four lines at $M$ by $a,b,c,h$ with $c=MN$. At $N$ take $i,c,e,d$ with $e$ parallel to $h$. Let $Y=Y_{ab}$ and $Z=Y_{ed}$ using centers $M,N$ respectively. These commute, since each selected pair misses the opposite center. Compute $p_c^{YZ}=p_c^{ZY}$ using the line formula above and cancel the common left factors. The result is

$$
s_i s_h^Z=s_h s_i^Y,\qquad [s_h,Z]=[s_i,Y].
$$

The correction triples coincide. For example take $M=(0,0), N=(1,0)$, $i$ vertical and $b$ of slope one. They are the lines $x=2,\ y=1,\ y=2-x$ on either side. Such coordinates always exist. Hence

$$
E(M,i)=E(N,h).
$$

Here $h$ can be either line through $M$ missing $N$ and not parallel to $i$. For fixed $i$ and $M,M'$ off it with $MM'$ not parallel to $i$, take $h=MM'$ and choose $N$ on $i$ off $h$. Both flags link to $(N,h)$. The two rows of three points off $i$ are therefore connected. All nonparallel lines link and thus all 72 errors agree. The common error $E$ commutes with every line and point. It is an involution or identity, since $[s_i,Y_{ab}]$ is now a central element times a line product commuting with $s_i$, yet conjugating by $s_i$ inverts it.

Replace every generator by its product with $E$. The stars, $Y$ and $z$ remain unchanged. The correction in the parallel case has odd length three, the ordinary one has even length four. Thus **all** fork identities now hold exactly. The replacement gives another action on the same set or vector space, preserving every defining relation and every distinction between generators. We need no assertion about its kernel.

## Twelve letters and twelve stars

On the positive space of $z$ the lines and stars commute. Let $A,B$ be their twelve signs each, writing one for minus. For $a,b,c,d$ at $M$, the pullback under $Y_{ab}$ is

$$
A'=A+(A_a+A_b)1_M+B_c e_d+B_d e_c.
$$

For $B'$ add $\sum_{j\in M} B_j$ to bits $a,b$ and leave $c,d$ alone. For each $i$ missing $M$ add the sum of the $A$ bits on $r(i,a)$ and $r(i,b)$ to $B_i$. For $a,b$ this uses $s_a^{Y_{ab}}=s_a z w_M$ and likewise for $b$ by the fork and the common commutator. The paired formulas also preserve the binary quadratic form $A\cdot B$.

The file [affine.cpp](affine.cpp) takes eleven of the 54 available words and counts the following orbits. For a fixed point $M$ take the negative count under $w_M$.

| Orbit | Size | Negative | Contribution |
|---|---:|---:|---:|
| Zero | 1 | 0 | 1 |
| Short singular | 98,280 | 49,152 | 196,584 |
| Other nonzero singular | 8,292,375 | 4,145,152 | 16,582,679 |
| Nonsingular | 8,386,560 | 4,194,304 | 16,775,168 |

The multiplicities are constant on each row. We count dimensions as integers, even in odd characteristic. On the negative space of $z$ a line through $M$ interchanges the two signs of $w_M$. Since $zw_M$ and $z$ are conjugate, the negative dimension of $z$ equals twice the negative count from the positive space, with multiplicities. This proves the contribution column. A nonzero negative space forces a nonzero character contribution on the positive side, giving the linear lower bound.

## The nonlinear obstruction

Use the real permutation space. The subgroup $Q$ generated by the lines, stars and $z$ has order $2^{25}$. Collect a word in that order, then its commutators with the stars and lines recover the 24 exponents, since $z\ne1$. The quotient by $z$ is a binary 24-space with nonsingular alternating commutator pairing.

Pick a state moved by $z$. Its $Q$-stabilizer misses $z$, hence has isotropic image $L$ of dimension at most twelve in this quotient. The $z$-pairs in its $Q$-orbit are exactly a translation action on the quotient by $L$. In the positive space on this orbit every character in the annihilator of $L$ occurs, by taking signed sums over these pairs. This is a subspace of the character labels of dimension at least twelve.

Such a subspace has a nonzero singular vector. Otherwise for three independent vectors the first pairs to one with each of the other two and also with their sum, impossible. It cannot have only short nonzero vectors. Indeed move a nonzero one to the fixed short label $x=3$ using the orbit table. The other 4,094 nonzero vectors of any twelve-dimensional subspace containing $x$ must all lie in the list of short $y$ such that $x+y$ is short. Among the 4,600 entries of the entire list only 4,103,200 ordered pairs have short sum. A subspace would require $4094\cdot4093=16,756,742$. The same binary checker counts the pairs.

If the nonsingular orbit occurs, the nonzero singular vector forces an additional contribution of at least 196,584. Otherwise the other singular orbit is forced on the moved set. That orbit alone with multiplicity one is impossible. Indeed the words $Y$ preserve the moved set, so its positive space already contains all 8,292,375 characters. On the moved set positive and negative dimensions are equal by pairing the states, yet the entire negative dimension would be only 8,290,304. Thus a second contribution of at least 196,584 is needed. This gives the stated bound.

## A bound on simple instructions for longer words

If states are encoded in $n$ bits, take the real span of the individual output bits of **all words**, including the empty word. Precomposing by a switch permutes the family of functions. It distinguishes the switches because the original coordinate functions separate states. Thus this span has dimension at least 196,584. If all outputs had multilinear real polynomial degree at most $d$ on valid states, their dimension would be at most $\sum_{j=0}^d\binom nj$. At 25 bits some word therefore has a bit of degree at least six. At 32 bits some word requires degree at least five. Even at 100 bits some word requires degree at least four. This does not limit the degree of the individual generators or the length of a rule describing them.

Run with assertions enabled.

~~~sh
c++ -O3 -std=c++17 affine.cpp -o affine
./affine
python3 -B triangles.py
~~~

See [the replay output](affine.txt). The [Python file](triangles.py) separately checks the 72 flags. Our aim is to replace the [large matrix witness](../Switches.md) with a short construction or a direct consistency argument. Neither the binary transformations of the signs nor their orbits furnish the original generators.

*AI-generated by GPT-6 (agent variant unverified) · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
