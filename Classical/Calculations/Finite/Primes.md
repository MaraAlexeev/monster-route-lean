# An arithmetic order recipe and an obstruction to combining the symmetries

AI-generated note for review. **The recipe computes the entire Monster order from elliptic curves and dimension twelve. It leaves open the existence of one simple group carrying the symmetries.** [Run the independent integer check](primes.py) with `python3 -B primes.py`. It uses no input list of primes.

## Two short tests

Let $S_p$ be the set of geometric supersingular $j$-invariants in characteristic $p$. Keep a prime exactly when Frobenius fixes every member. [Ogg, pp. 6–7](https://www.numdam.org/article/SDPP_1974-1975__16_1_A4_0.pdf#page=7) identifies the number of exchanged pairs with the genus of $X_0(p)^+$. There is a direct polynomial test for odd $p$. Set

$$
 H=\sum_{i=0}^{(p-1)/2}\binom{(p-1)/2}{i}^2 x^i,
 \qquad N=256(1-x+x^2)^3,\quad D=x^2(1-x)^2.
$$

Keep $p$ if $H$ divides $N^pD-ND^p$ over $\mathbf F_p$. Indeed $H$ has precisely the distinct [supersingular Legendre parameters](https://www.math.mcgill.ca/darmon/courses/16-17/mf/blog.html), none at a pole, and $j=N/D$. At $2$ the unique supersingular invariant is zero.

Two shortcuts fail. By [Kronecker's congruence](https://www2.math.kyushu-u.ac.jp/~mkaneko/papers/06supersingular_j_invariants.pdf#page=6), the classical modular polynomial on the diagonal reduces to $-(X^p-X)^2$ for **every** prime. This alone cannot pick out the supersingular locus. Moreover $|S_p|<p$ by the count below. Even an unlabelled graph on these vertices cannot exhibit an order-$p$ vertex permutation. Additional structure is indispensable.

For each retained prime output the exponent
$$
 e_p=M_p(12)+
 \begin{cases}
 24/(p-1),& |S_p|=1,\\
 1,& |S_p|>1,
 \end{cases}
 \qquad
 M_p(12)=\sum_{i\ge0}\left\lfloor\frac{12}{p^i(p-1)}\right\rfloor .
$$
The first term is the [sharp Minkowski bound](https://arxiv.org/pdf/1011.0346#page=4) on the $p$-valuation of a finite rational matrix group in dimension twelve, sharp separately at each prime. If $r=\lfloor12/(p-1)\rfloor$, the bound $r+v_p(r!)$ is attained by permuting $r$ cyclotomic blocks, each with its own order-$p$ rotation.

| Prime | 2 | 3 | 5 | 7 | 11 | 13 | 17,19,23,29,31,41,47,59,71 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minkowski | 22 | 8 | 3 | 2 | 1 | 1 | 0 |
| Extra | 24 | 12 | 6 | 4 | 1 | 2 | 1 |
| Total | 46 | 20 | 9 | 6 | 2 | 3 | 1 |

The last row matches the [ATLAS order](https://brauer.maths.qmul.ac.uk/Atlas/spor/M/). Equivalently add $v_p((m_p/2)!)$ to the split rows of [Duncan–Swisher, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/2602.09135#page=2), where $m_p$ is the least geometric automorphism group order among the supersingular curves. This adds exactly $10$ and $2$ at the two exceptional primes and zero elsewhere. This numerical reformulation does not prove that those permutations occur inside the Monster.

## A genuine local action

Exactly the singleton primes satisfy $p-1\mid12$. For each one the Leech lattice $\Lambda$ admits a fixed-point-free order-$p$ isometry $g$, with characteristic polynomial $\Phi_p^{24/(p-1)}$. See [Kondo, Table I, pp. 355–356](https://www.jstage.jst.go.jp/article/jmath1948/37/2/37_2_337/_pdf#page=19). On the real torus $(\Lambda\otimes\mathbf R)/\Lambda$, translations fixed by $g$ and lattice isometries commuting with it generate a finite group of order
$$
 |\det(1-g)|\,|C_{\mathrm{Co}_0}(g)|=p^{24/(p-1)}\,|C_{\mathrm{Co}_0}(g)|.
$$
The centralizer orders are twice the [ATLAS Conway group entries](https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/Co1/) for $1A,3A,5A,7A,13A$ respectively. At $2$ use $g=-I$. At odd primes an odd-order lift is unique, so centralizers lift. Their valuations are just the five corresponding Minkowski entries. Thus the exponents really count local symmetries. The translations in the five constructions are different.

## Why the dimension-twelve shortcut fails

No finite subgroup of $\mathrm{GL}_{12}(\mathbf Q)$ has order divisible by both $49$ and $13$. Average a rational positive form $Q$. For every fixed-point-free odd-prime-order $g$, the matrix $Q(g-g^{-1})$ is nonsingular alternating, so its determinant is a square. Consequently $\det Q$ has square class $p^{12/(p-1)}$, since $\det(g-g^{-1})=\det(1-g^2)=p^{12/(p-1)}$. An order-$13$ element forces class $13$. An order-$49$ subgroup must be elementary abelian because $\varphi(49)=42$. Its faithful rational representation needs two six-dimensional nontrivial character orbits with distinct kernel lines. Outside both lines an element acts fixed-point-freely and forces square class $7^2$, a contradiction.

## Independent cutoff for the script

For $p>3$ the geometric count is $\lfloor p/12\rfloor+[p\equiv3\pmod4]+[p\equiv2\pmod3]$. The rational count is half the number of reduced positive binary forms of discriminant $-4p$, including imprimitive forms, by [Deuring’s class number formula](https://oops.uni-oldenburg.de/2736/1/deliso15.pdf#page=51). A reduced form $[a,2k,c]$ has $a\le X=2\sqrt{p/3}$ and $k^2\equiv-p\pmod a$, with one representative per residue in $-a<2k\le a$. There are at most $\tau(a)$ roots by Chinese remaindering, since $a<p$, with at most $1,2,4$ roots at powers $2,4,2^j$ for $j\ge3$ respectively. Hence the rational count is at most $X(1+\log X)/2$. This is below $(p-1)/12$ for $p\ge4096$, by checking the endpoint and monotonicity of $(1+\log X)/X$. The geometric count is at least $(p-1)/12$. This proves the finite cutoff before comparison with any group.
