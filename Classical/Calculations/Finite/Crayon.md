# Two moves, one dot and the fifteen primes

*AI-generated calculation for independent review, 15 December 2026*

**Claim within the existing Monster model.** Take Norton's Singer cycle $U$ and triality $X$ in [Seysen's implementation](https://mmgroup.readthedocs.io/en/latest/api.html#mmgroup.bimm.Norton_generators). These two moves suffice to generate the Monster. A single nonzero coordinate among 196,884 ternary coordinates detects every Ogg prime. The following calculations use right actions.

## A reproducible move

Use [mmgroup 1.0.8](https://pypi.org/project/mmgroup/1.0.8/) and NumPy. Here is the entire generation witness.

~~~python
from mmgroup import MM0, MMV
U = MM0([('y',0x52),('x',0x1801),('d',0x70f),('p',154721763),
         ('l',2),('p',1460160),('l',2)])
X = MM0('t',1)
v = MMV(3)('A',1,0)
for moves, n in [([X],3), ([U],13), ([U,X,U,U,X,U,U,U,X,X],59)]:
    w = v
    for k in range(1,n+1):
        for g in moves:
            w = w*g
        assert (w == v) == (k == n)
~~~

The marked coordinate has value one and all other positions zero. The first $X$ gives $B_{10}-C_{10}$, with minus one drawn as the third colour. Moves mix colours linearly, permuting whole colourings. The board gives visible finiteness. [Seysen §§7–9](https://arxiv.org/pdf/2002.10921#page=18) supplies the matrix rules behind the named atoms. This imports substantial machinery.

The third sequence is $UXU^2XU^3X^{-1}$. A first return of length $p$ implies that $p$ divides the element order. This is all we need. No proper subgroup of the Monster has order divisible by both 13 and 59, by [Dietrich–Lee–Popiel, Table 1](https://arxiv.org/pdf/2304.14646#page=2) and [Dietrich–Lee–Pisani–Popiel, Theorem 1.1](https://arxiv.org/abs/2411.12230). The only maximal subgroup type with a factor 59 is $59{:}29$. Thus the lifts generate. The trit representation is faithful since it is nontrivial and the Monster is simple. [Höhn–Seysen, Theorems 5.1 and 5.6](https://arxiv.org/pdf/2508.01037#page=24) give the order and simplicity by separate arguments. The board does not establish these theorems or irreducibility in characteristic three.

## An elliptic label for the two moves

In $\mathbb F_9=\mathbb F_3[i]$ with $i^2=-1$, the curve $E:y^2=x^3+ix+1$ has thirteen points. Take $P=(0,1)$. The line $y=1$ cuts $P,3P,9P$. Indeed $3P=(1+i,1)$ and the three intersections sum to zero. Adjoin the origin $O$ to obtain the labels $D=\{0,1,3,9\}$. The twelve nonzero ordered differences are all distinct. Thus the translates give the cyclic incidence plane with $P_r$ on $L_s$ when $r+s\in D$. In [Norton's conventions](https://mmgroup.readthedocs.io/en/latest/api.html#mmgroup.bimm.P3_BiMM), $U$ sends $(r,s)$ to $(r-1,s+1)$ and $X$ is the first component of $P_0 L_0$.

This labels the generators. The curve does not specify their lifts. For example the curve automorphism $(x,y)\mapsto(x+1+i,y)$ acts as multiplication by three. Together with translation it generates only a group of order 39. The deflation of all free twelve-gons also requires care. It presents the **Bimonster** and relies on deep recognition, as [Simons explains on p. 340](https://www2.kenyon.edu/Depts/Math/Aydin/Teach/Fall25/335/Monster.pdf#page=7). The order test uses the existing matrix model.

## Which first exponents give all fifteen primes?

For $a,r,s\in\mathbb Z/13$ put $W_a(r,s)=U^a X U^r X U^s X$. At $a=1$ these eleven cells suffice.

| $(r,s)$ | 0,0 | 0,1 | 0,2 | 0,5 | 0,8 | 0,10 | 2,3 | 2,4 | 4,12 | 6,11 | 12,10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| First return | 13 | 119 | 66 | 95 | 94 | 41 | 29 | 92 | 59 | 71 | 62 |

Their prime divisors are exactly $2,3,5,7,11,13,17,19,23,29,31,41,47,59,71$. Eleven cells are minimal because eleven of these primes are at least 11 and every measured period is at most $119<11\cdot13$. No affine line over $\mathbb F_{13}$ displays more than twelve primes. Seven unordered pairs of lines work, including $r=-1$ together with $s=3r-1$. At $(2,10)$ and $(8,4)$ the dot returns in 6 steps although the word has order 12. All other entries at $a=1$ agree.

| First exponent $a$ | Missing primes among all 169 words |
|---|---|
| 0 | 23, 29, 31, 59, 71 |
| 1, 3, 9 | None |
| 2, 6, 5 | 41 |
| 4, 12, 10 | 29 |
| 7, 8, 11 | 41 |

The result holds both for element orders and for prime divisors of first returns of the fixed dot. Indeed $H=$ MM('p',43549632) satisfies $H^{-1}UH=U^3$ and $H^{-1}XH=X$. This reduces the **orders** to five tables. For each prime $q$ in these orders we also directly verified a word of order $n$ moving the dot under its $(n/q)$th power on each board. This handles the fact that $H$ moves the dot. Replacing $X$ everywhere by $X^{-1}$ negates the winning exponents to $\{4,10,12\}$, the intersections with $y=-1$. This follows by cyclically rotating the inverse of $W_{-a}(-s,-r)$. The inverse case also passed the dot tests.

**Interpretation.** The three exponents agree exactly with the nonzero incident labels at line zero. These comparisons were found by searching short alternating words for a 59 witness, then changing the last sign to obtain a 41 witness and scanning the resulting family. This is an observed finite identity. [Ogg's theorem](https://www.numdam.org/article/SDPP_1974-1975__16_1_A4_0.pdf#page=8) identifies the primes for which every supersingular $j$ is rational over the prime field. The calculation supplies no explanation of that theorem or of prime exponents in the group order. For exponents of primes above 3 see [Duncan–Swisher](https://arxiv.org/abs/2602.09135). A useful next lemma would explain intrinsically why the occurrence of both 29 and 41 in this family detects precisely these three nonzero incident labels.

## Checks and prior existence

* [crayon.py](crayon.py) checks the eleven witnesses by repeated vector actions. Add --plane --all for the Norton comparison and [all 169 periods](trits.txt). The core test has no search, random vector or order query.
* [sensitivity.py](sensitivity.py) recomputes 845 group orders and compares the saved tables for $a=0,1,2,4,7$. It checks $H$, both signs, the line counts and all prime witnesses. See the [log](sensitivity-log.txt). Use --read to trust the saved orders. The program relies on mmgroup's existing algorithms.
* [elliptic.py](elliptic.py) uses standard Python. It checks the curve and the fifteen-prime comparison up to 119 via [Deuring's Legendre polynomial](https://web.math.utk.edu/~finotti/papers/sspol.pdf#page=1). It handles 2 separately as the classical $j=0$ case. At 59 the rational supersingular values are $0,15,17,28,47,48$.
* There is no claim of priority for $(3,13)$ generation. The [ordinary character table](https://arxiv.org/abs/2412.12182) already implies many such pairs by Frobenius class multiplication. [known_pairs.py](known_pairs.py) uses the project's existing CTblLib data and parser. For a fixed target of class 59A it counts $4069414413972891780173568$ factorizations of type $(3A,13B)$. Every one generates by the same maximal-subgroup criterion. Our particular generators have product order 70, as a separate group-order check confirms.
