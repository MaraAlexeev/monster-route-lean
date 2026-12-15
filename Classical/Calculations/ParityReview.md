# Independent review of the 24-frame parity argument

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

**Verdict.** The argument works for every real symmetric cubic, with multiplication defined by the inner product. It also works with one extra prescribed alternating 5-form required to vanish on the frame. I checked the counts by hand and by enumeration.

## Counts and the flag

An unrooted trivalent tree with three, four or five leaves has respectively one vertex, two adjacent vertices or a path of three vertices internally. Symmetry gives exactly the indexing below. The last column gives counts for a specified set of odd labels, by its size.

| Entries | Total | Nonempty odd support | Odd at label 1 | Multiplicities by size |
|---|---:|---:|---:|---|
| Symmetric triples | 2,600 | 2,600 | 277 | 1, 3 give 24, 1 |
| Unordered pairs of symmetric pairs | 45,150 | 44,574 | 6,371 | 0, 2, 4 give 576, 46, 3 |
| Middle label and unordered pair of pairs | 1,083,600 | 1,083,600 | 185,312 | 1, 3, 5 give 1,634, 201, 15 |

For label 1 the cubic count is $1+\binom{24}{2}$. Among 300 symmetric pairs, 23 are odd there, so the quartic count is $23\cdot277$. For quintics the count is $(45150-6371)+23\cdot6371$. A quartic with fixed two odd labels has two choices of a tripled label or a doubled third label with two pairings each. The quintic support counts follow by toggling the middle label.

Write $x_i=w_1(\ell_i)$ for the tautological lines and $E_d=\prod_{|S|=d}\sum_{i\in S}x_i$. Each scalar evaluation on unit representatives changes by exactly its sign character, so defines a section of $\bigotimes_{i\in S}\ell_i$. Distinct entries of the same character require separate copies. Their sum bundle has top class

$$
E_1^{1658}E_2^{46}E_3^{202}E_4^3E_5^{15}.
$$

This is nonzero as a polynomial over $\mathbb F_2$. Its degree in each variable is 191,960. Choosing the lines successively as real projectivizations of orthogonal complements gives a cohomology basis with $0\le a_i\le n-i$ by iterating the projective bundle formula. Here $n-24=196859$. Every monomial of the product lies in the basis. A common zero follows since a nowhere-zero section would split off a trivial line, killing the top class.

## Shorter proof and an extra alternating tensor

Use $(\mathbb{RP}^{n-1})^{24}$ and include the 276 pairwise inner products as equations. This adds a factor $E_2$. The only cohomology relations are $x_i^n=0$, so the preceding argument works inside any prescribed 191,984-dimensional subspace. Restrict the scalar evaluations themselves, keeping intermediate products in the original algebra.

To add an arbitrary fixed alternating 5-form, include one equation per five-set, multiplying by $E_5$. Now the degree in each variable is $D=191960+23+\binom{23}{4}=200838$. Exactly

$$
B=47+22\cdot202+\binom{22}{2}\cdot3+\binom{22}{3}\cdot16=29824
$$

factors contain both $x_1,x_2$. The part of highest total degree in those two variables is

$$
(x_1x_2)^{D-B}(x_1+x_2)^B Q(x_3,\dots,x_{24}),
$$

where $Q$ is the product of all factors meeting neither label. It is nonzero and each of its variable degrees is at most $D-B=171014$. The coefficient of $x_1^{16384}x_2^{13440}$ in the binomial is odd, by factoring off the highest binary power of $B$. The resulting first two exponents are 187,398 and 184,454. These terms survive independent truncation, even at $n=187399$. This version covers a possible alternating remainder in the fifth trace if the remaining terms obey the given tree and metric laws.

## Consequences and limit

Let $H$ be the frame span, $P$ the span of products of two vectors in $H$. Cubics give $H\perp P$. Quartics make the off-diagonal products mutually orthogonal and orthogonal to every square of a frame vector. Quintics give $L_H P\perp P$. In particular for $u,v\in H$ one has

$$
(u^2,v^2)-\|uv\|^2
=\sum_{i<j}(u_i v_j-u_j v_i)^2\big((e_i^2,e_j^2)-\|e_ie_j\|^2\big).
$$

Each independent sign change acts isometrically on $H\oplus P$ and respects products of two inputs from $H$. No global symmetry follows. Take an orthonormal basis $b_i$ with $b_i b_j=0$ for $i\ne j$ and $b_i^2=c_i b_i$ for distinct positive $c_i$. This even satisfies Norton with equality. The primitive idempotents $b_i/c_i$ have distinct norms, so the orthogonal automorphism group is trivial. The frame gives no universal positive lower bound for a square norm, since the tensor can be scaled arbitrarily.
