# Three values force the endpoint

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

**Claim.** Put $N=196882$, $t=m^2$ and $0\le m\le 92/\sqrt{564}$. Suppose a multiset of $N$ real numbers with at most three distinct values has power sums

$$
(S_0,\ldots,S_5)=\left(N,-m,\frac{13858}3-t,\ 899m-m^3,\
\frac{644}3t+\frac{2050}9-t^2,\
\frac{175}3m^3+\frac{1075}9m-m^5\right).
$$

Then $m=92/\sqrt{564}$. The proof uses exact integer calculations. Its key step is to **eliminate $t$ before reducing modulo primes**, so the argument needs no rationality assumption on $m$ or the three values.

## Recover the multiplicities as the roots of a cubic

Let $H=(S_{i+j})_{0\le i,j\le 2}$. Direct expansion gives

$$
\det H=\frac{92}{3}(2343t+6724)(526604-8319t)>0
\qquad (0\le t\le 2116/141).
$$

Each distinct value contributes a rank-one matrix to $H$. Hence there are exactly three distinct values $x_i$ with positive integer multiplicities $n_i$. Write $P(X)=\prod_i(X-x_i)=X^3+aX^2+bX+c$. Summing $X^kP(X)$ over the multiset for $k=0,1,2$ determines $P$ by

$$
(c,b,a)^{\mathsf T}=-H^{-1}(S_3,S_4,S_5)^{\mathsf T}.
$$

Now set

$$
Q(X)=N(X^2+aX+b)+S_1(X+a)+S_2
=\sum_i n_i\,\frac{P(X)}{X-x_i}.
$$

The equality follows by polynomial division. In particular $Q(x_i)=n_i P'(x_i)$. Since $P$ is monic,

$$
\operatorname{Res}_X(P,wP'-Q)=\prod_i P'(x_i)\prod_i(w-n_i).
$$

Define three integer polynomials $D,U,V$ by expansion of the left side after clearing denominators,

$$
-7555707(8319t-526604)^4\operatorname{Res}_X(P,wP'-Q)
=D(t)(w^3-Nw^2)+U(t)w-V(t).
$$

The displayed factor never vanishes in the given interval. The exact expansion in the accompanying script uses $m^2=t$ and gives degrees $7,7,6$ for $D,U,V$ respectively. At a solution $D(t)\ne0$ by distinctness. Thus, writing $E=n_1n_2+n_1n_3+n_2n_3$ and $F=n_1n_2n_3$, we have

$$
U(t)-E D(t)=V(t)-F D(t)=0.
$$

## Sieve the integer multiplicities

The integer polynomial

$$
R(e,f)=\operatorname{Res}_t(U-eD,V-fD)
$$

has total degree seven. The common real root above forces $R(E,F)=0$ as an integer. This gives a necessary test over every finite residue ring, regardless of how the resultant behaves under specialization.

Start with $C=\{1,\ldots,N-2\}$. For each prime $p$ from 61 through 137, perform this finite calculation.

1. Enumerate $0\le r\le s<p$. Put $q=(N-r-s)\bmod p$ in $[0,p-1]$ and skip $q<s$.
2. If $R(rs+rq+sq,rsq)\equiv0\pmod p$, include all three residues $r,s,q$ in a set $A_p$.
3. Keep precisely the members $n$ of $C$ with $n\bmod p\in A_p$.

Every actual multiplicity survives. Sorting the three residues of an actual solution gives one of the enumerated triples, even when some residues coincide.

| $p$ | Residue count | Candidates remaining |
|---:|---:|---:|
|61|29|93602|
|67|38|53082|
|71|25|18667|
|73|38|9721|
|79|37|4551|
|83|34|1892|
|89|35|751|
|97|51|381|
|101|49|184|
|103|48|86|
|107|42|38|
|109|36|19|
|113|43|12|
|127|61|7|
|131|51|5|
|137|62|4|

The final set is $\{4371,63365,96255,96256\}$. Only $(4371,96255,96256)$ sums to $N$ up to permutation, even allowing repetitions. Hence $(E,F)=(10106586861,40497845114880)$. The primitive polynomial gcd of $U-ED$ and $V-FD$ is $141t-2116$. Consequently $m=46/\sqrt{141}=92/\sqrt{564}$.

Conversely, taking $d=\sqrt{141}$, the values $-1/d,\ 1/(2d),\ 11/d$ with respective multiplicities $96255,\ 96256,\ 4371$ give the required six moments at this endpoint.

[The exact verification script](three_reproof.py) constructs both resultants from the moments and verifies the sieve, gcd and endpoint. From the project root run

~~~sh
python3 -B three_reproof.py
~~~
