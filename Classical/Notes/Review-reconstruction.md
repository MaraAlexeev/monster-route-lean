# Private referee report on reconstruction

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

I reviewed the 9 December draft of Orbifold-next.md with the Zhu algebra generation argument. **The extension theorem survives. Replace the appeal to the printed fifth coefficient by the alternating calculation below.** With the normalization of [Matsuo, arXiv v1, equation (2.2) and Corollary 4.1](https://arxiv.org/pdf/math/0007169), I obtain **26** for the alternating trace. The preprint prints 52. A nonzero test inside the Moonshine module distinguishes the two. My numerical criticism concerns this version and normalization only. I have not checked later printings.

I found no earlier obstruction. I used the standard modularity and Virasoro determinant inputs and Matsuo's first four trace identities, including the scope stated in Remark 4.3. Below I check generation, the span, the five-point step and the induction. The theorem takes an isomorphism of the two finite algebras as input. Existence of that isomorphism remains a separate problem. I did no Lean work or public distribution.

## Generation

A positive ordinary primary is also square-bracket primary of the same weight. At central charge 24 the one-dimensional modular representation is trivial since $`T`$ acts trivially. The vacuum and absent weight-one terms give the cusp condition. The real Kac zeros here cause no positive-weight singulars. The resulting orthogonal splitting works over the complex bilinear form. In particular the traces and the vacuum Casimir projections in the draft are justified. For any homogeneous $`w`$ of weight $`h`$, skew symmetry and adjunction give the useful exact identity


```math
\operatorname{tr}_B o(w)=(-1)^h(\kappa_h,w).
```


Indeed all positive translation terms in skew symmetry vanish against the quasi-primary dual test states of weight two. The remaining mode of a weight-two state transposes to mode $`3-h`$. The same reasoning applies to the primary block with $`\lambda_h`$.

I recomputed the vacuum projections independently. For a partition $`p=(p_1,\ldots,p_t)`$ without ones write $`v_p=L(-p_1)\cdots L(-p_t)\mathbf1`$. Pair $`\lambda_k`$ with $`v_p`$ by starting with 196883 and multiplying by $`m+h-2`$ for each successive part $`m`$, reducing the current $`h`$ from its initial value $`k`$ by $`m`$ each time. Solve the vacuum Gram system at charge 24. This gives


```math
\begin{aligned}
\lambda_4&=8319v_4+(30503/12)v_{2,2},\\
\lambda_5&=5546v_5+(30503/12)v_{3,2},\\
\lambda_6&=3492v_6+(15623/12)v_{4,2}+(1271/2)v_{3,3}+124v_{2,2,2}.
\end{aligned}
```


Adding $`L(2-k)\omega/12`$ recovers the draft's full-$`B`$ values. In $`A(U)`$ for $`U=\langle B\rangle`$, both versions satisfy the shifted circle relation of degrees $`6,5,4`$ with coefficients $`1,2,1`$. On the first nonzero grade $`h`$ of $`V/U`$, the Virasoro reduction in the draft gives $`124h^3-434h^2+374h`$ in either calculation. For $`h\ge3`$ this is strictly positive. In particular one needs no assumption on the radical of $`U`$ or on rationality of its module category. This avoids a possible ambiguity when invoking [Tuite and Van, Proposition 4.4](https://arxiv.org/pdf/1401.5229) directly.

## The span and the forms

I get the stated dimensions by subtracting the vacuum partition counts and the unrestricted positive Verma counts from $`J`$. The weight-three primary adjustment is killed by $`L(1),L(2)`$ and its zero mode is $`[L_a,L_b]`$. Pairing the two commutators with the prescribed $`-\operatorname{tr}/2`$ gives $`(166+116)C`$ as a bilinear form, with no extra factor of two. The trace calculation gives rank 21296876. This proves surjectivity onto the primary space and injectivity of its zero-mode action together.

For weight four, $`[a_3,c_{-1}]|_B=[L_a,L_c]+2L_{ac}+(a,c)I`$. Moving the remaining $`c_{-1}a_3`$ term gives the second metric contraction. On symmetric product-zero tensors this leaves the Gram operator $`K+2I`$. Both $`L(1)`$ and $`L(2)`$ kill their images. The identities for $`KX`$ force it to have zero row and column along $`u`$ and to be perpendicular to $`I_P,D(P)`$ when $`X\in T`$. Thus the quartic trace computes an actual square on $`T`$. The product term gives $`50K`$ and the metric term gives $`104I`$. I obtain


```math
\dim T=19381359402,\quad \operatorname{tr}_T K=6738184800,\quad
 \dim T_{52}=842609326.
```


In subtracting the four compression traces one can combine them as $`4620+900d`$. Since the restriction to $`T`$ is self-adjoint with distinct polynomial roots and $`T`$ is nondegenerate, its two eigenspaces are orthogonal and nondegenerate. On $`T_{52}`$ the Gram form is 54 times the tensor form. This gives the full primary dimension, without an inference about the rank of an arbitrary isotropic image.

The optional calculation also works. The commutator is $`[a_4,c_{-2}]|_B=[L_a,L_c]+3L_{ac}+4(a,c)I`$ and $`a_4B=0`$. The product contribution on alternating tensors factors through $`C`$. The remaining tensor form is nondegenerate on the kernel, of dimension 19360062527. One should keep the tensor metric here distinct from the half-trace metric used in the definition of $`C`$.

## A replacement for the fifth trace step

All alternations below divide by $`5!`$. Take $`a_1,\ldots,a_5\in P`$. Alternation of the scalar vacuum function kills pair poles of order at least two by symmetry of the metric and product and absence of weight one. The degree argument of the draft gives


```math
\operatorname{Alt} F(z)=Q/\Delta(z),\qquad
 Q=\operatorname{Alt}(a_1)_3(a_2)_2(a_3)_1(a_4)_0a_5
```


with the vacuum identified with 1. The sign is positive for $`\Delta=\prod_{i<j}(z_i-z_j)`$ by the successive leading monomial. I claim


```math
\operatorname{Alt}\operatorname{tr}_B L_{a_1}\cdots L_{a_5}=26Q.
```


This identity in a single theory immediately settles the five-point comparison. The following derivation uses no assumed quintic trace formula.

There are two ways to finish the derivation. For a short paper proof, stop the Ward calculation as soon as it gives a universal scalar multiplying $`Q`$. The Casimir coefficients depend only on the charge and dimension. The explicit Moonshine example below then fixes the scalar for every theory. For a proof independent of the Moonshine construction, use the finite Ward calculation through its numerical end. I checked both.

### The ordinary star product on the weight-two space

Use the actual state $`a*b=a_{-1}b+2a_0b+a_1b`$ for $`a\in P`$. For homogeneous $`b`$ of weight $`r`$ the following operator identity holds on $`B`$,


```math
o(a*b)=L_a o(b)+a_{-1}b_{r+1}+b_{r-3}a_3 .
```


Expand the normal product for $`a_{-1}b`$ and combine with $`[a_0,b_r]+[a_1,b_{r-1}]`$ from the other two terms. The possible residual $`a_0b_r`$ and $`b_{r-2}a_2`$ factor through $`V_1`$. Both displayed corrections factor through the vacuum.

Let $`S=a_1*(a_2*(a_3*(a_4*a_5)))`$, where subscripts on the five letters label states. Expand $`\operatorname{tr}_B o(S)`$ from the outside inward. At step $`i>1`$, the preceding operator is $`A=L_{a_1}\cdots L_{a_{i-1}}`$. The first rank-one correction involves $`Aa_i`$ and hence a symmetric pair. The second involves $`A^*a_i`$ and again has a symmetric pair. Both disappear under alternation.

At the outermost step, write $`b=\sum b^{(r)}`$ for the four-letter star product. The first correction sums to the vacuum component of $`Y(b,1)a_1`$, equivalently of $`Y(a_1,-1)b`$ by skew symmetry. The second sums to $`(a_1,b^{(2)})`$ by creation, grading and $`L(1)a_1=0`$. These two terms are evaluations of the five-point function at first coordinate $`-1`$ and at infinity with the usual fourth-power factor, respectively. Set the fifth point to zero and the middle three to $`x,y,z`$. Take ordered constant terms after multiplying by $`(1+x)^2(1+y)^2(1+z)^2`$ for their three star operations. In the first case substituting $`Q/\Delta`$ cancels one factor $`1+x,1+y,1+z`$ each, leaving numerator degree at most three against the degree-six Vandermonde on $`x,y,z,0`$. In the second case the leading power in $`x`$ of the inverse four-point Vandermonde is $`x^{-3}`$, and the multiplier has $`x`$-degree two. Both constant terms vanish. This establishes


```math
\operatorname{Alt}\operatorname{tr}_B o(S)
 =\operatorname{Alt}\operatorname{tr}_B L_{a_1}\cdots L_{a_5}.
```


In particular there is no appeal to the false assertion that ordinary Zhu multiplication automatically acts multiplicatively on $`V_2`$.

### A finite Ward calculation

Set $`x_5=0`$ and take constant terms in the order $`|x_1|>\cdots>|x_4|>0`$. Write $`W=\prod_{i=1}^4(1+x_i)^2`$. For $`m>0`$ let


```math
D_m=\sum_{i=1}^4 (x_i^{m+1}\partial_i+2(m+1)x_i^m).
```


The fifth primary is killed by positive Virasoro modes at the origin. Moving the positive modes against the four fields in the vacuum matrix coefficient therefore gives


```math
\operatorname{Alt}(v_p,S)=Q\,\operatorname{CT}\big[W D_{p_1}\cdots D_{p_t}(1/\Delta)\big].
```


The rightmost differential acts first. For calculation, write $`D_m(f/\Delta)`$ with denominator $`\Delta`$. The numerator is


```math
\sum_{i=1}^4 x_i^{m+1}\partial_i f+
 \left[2(m+1)\sum_{i=1}^4 x_i^m-
 \sum_{1\le i<j\le5}\sum_{\ell=0}^m x_i^{m-\ell}x_j^\ell\right]f.
```


Expand $`\kappa_h`$ by the Gram recipe above. Use the trace formula $`(-1)^h(\kappa_h,S_h)`$ and the displayed constant term. The signed contributions multiplying $`Q`$ at heights 0 and 1 vanish. At heights 2 through 10 in order they are


```math
0,\ -98442,\ 973332,\ -3897500,\ 8345512,\ -10427092,\
 7650922,\ -3065806,\ 519100.
```


They sum to 26. There are no higher weights in $`S`$. Reproducible exact arithmetic is included below.

## Nonzero test of the normalization

Use the standard [Frenkel–Lepowsky–Meurman construction](https://shop.elsevier.com/books/vertex-operator-algebras-and-the-monster/frenkel/978-0-12-267065-7) of Moonshine. In the 24-dimensional complex Heisenberg space $`H`$, take the five symmetric traceless matrices supported on the first three coordinates


```math
A_i=\operatorname{diag}(1,-1,0),\ \operatorname{diag}(0,1,-1),\
 E_{12}+E_{21},\ E_{23}+E_{32},\ E_{31}+E_{13}
```


in that order, and the primary states $`a_i=\tfrac12 h(-1)^t A_i h(-1)\mathbf1`$ in an orthonormal basis. Put $`s=\operatorname{Alt}\operatorname{tr}_H A_1\cdots A_5=-1/4`$.

Wick contractions containing a doubled edge vanish after alternation. Each unoriented 5-cycle contributes the trace in cycle order times the product of its inverse squared edge differences. The two choices of half-edge at each vertex cancel the five factors of $`1/2`$. At $`z=(0,1,2,3,4)`$, summing the twelve cycles with their permutation signs and multiplying by $`\Delta`$ gives 6. Both orientations and all cyclic shifts have the same sign. Thus $`Q=6s=-3/2`$.

For the Griess trace use its three summands.

* On $`\operatorname{Sym}^2 H`$, the action is the infinitesimal symmetric-square action $`\rho(A)=A\otimes I+I\otimes A`$. Its alternating five-trace equals $`28s`$. Indeed for traceless $`X`$, $`\operatorname{tr}\rho(X)^3=(24+4)\operatorname{tr}X^3`$ by summing over eigenvalue pairs with repetition. Polarize and use the expression of the alternating five-trace as one quarter of the alternation of $`\operatorname{tr}(A_1[A_2,A_3][A_4,A_5])`$. Interchanging the two pairs has even sign, so the symmetric cubic trace suffices.
* On the 98280 lattice lines, these operators are diagonal, with zero alternating trace.
* On the twisted weight-two space $`H(-1/2)\otimes T`$, $`\dim T=4096`$, they act as $`A/2`$ on the first factor. The twisted scalar correction is proportional to $`\operatorname{tr}A`$ and vanishes. The factor $`1/2`$ comes from the oscillator commutator at mode $`1/2`$. This contributes $`128s`$.

The result is $`156s=-39=26Q`$. Every other term in the printed quintic formula vanishes on alternation because each contains a symmetric pair. Hence the coefficient 52 as printed with the averaged form would give $`-78`$ on this test. This is a genuine discrepancy in the stated normalization. The coefficient 52 in the **quartic metric terms** is a separate quantity and is retained.

## Sewing and the specified extension

The induction is sound. No sewing theorem at positive genus is needed. First insert any number of stress tensors using their known poles with primaries and with one another, their decay and the shared central charge. Extract descendant modes afterward. This order makes the Ward induction transparent.

In each weight through four the common formal words with at most two primaries map onto both spaces. The radicals of the pulled-back forms equal the kernels by surjectivity and nondegeneracy. This supplies the claimed comparison independently of any extension above weight four. In a triple collision the coefficient of degree $`h-6`$ pairs against one such test using at most five primary insertions. Replacing the state in the exterior correlator uses at most $`n-1`$. These are distinct applications of the inductive hypothesis, both valid already at $`n=6`$. One may first use nested Laurent expansions at fixed total degree and then rationality in the internal ratio. This avoids any need for a uniform bound as the internal points approach one another.

The remaining pole has order at most one under generic simultaneous scaling. Multiplication by the three internal differences forces membership of the numerator in the square of each triple-diagonal ideal by its polynomial Taylor expansion. After restriction to a pair, the linear factors for distinct remaining indices are distinct primes in the polynomial ring. Their squared product divides the restriction, and its degree bound forces zero. Thus all pair factors cancel. Decay eliminates the polynomial difference.

The final passage to mode words uses their full vacuum pairings. Every adjoint needed there is a known generator adjoint. The same kernel argument now applies by generation, and the iterate identity extends intertwining of generator fields to all words. This establishes existence and uniqueness for the originally specified algebra map.

## Reproducible arithmetic

Run this block with standard Python. The vacuum recursion commutes adjacent Virasoro modes using $`c/12=2`$. In the constant term recursion, eliminating the largest coordinate distributes its excess exponent over all smaller nonzero coordinates by geometric series.

~~~python
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from collections import defaultdict
@lru_cache(None)
def vac(word):
 if not word:return F(1)
 if word[0]<=1 or word[-1]>=-1:return F(0)
 i=next(i for i,m in enumerate(word) if m<0)-1
 m,n=word[i:i+2]
 def w(a):return word[:i]+a+word[i+2:]
 return vac(w((n,m)))+(m-n)*vac(w((m+n,)))+((m+n)==0)*2*(m**3-m)*vac(w(()))
def solve(a):
 for i,v in enumerate(a):
  a[i]=[x/v[i] for x in v]
  for j,w in enumerate(a):
   if i!=j:a[j]=[y-w[i]*x for x,y in zip(a[i],w)]
 return [row[-1] for row in a]
def parts(k,t):
 if k==0: yield ()
 for i in range(2,min(t,k)+1):
  for s in parts(k-i,i):yield (i,)+s
def kappa(k):
 ps=list(parts(k,k));rows=[]
 for p in ps:
  b=196883;h=k
  for m in p:b*=m+h-2;h-=m
  rows.append([vac(p[::-1]+tuple(-m for m in q)) for q in ps]+[F(b)])
 vals=solve(rows)
 return [(p,v+(F(1,12) if p==(k-2,2) else 0)) for p,v in zip(ps,vals)]
@lru_cache(None)
def ct(t):
 # x^t/Delta with final point at 0. Expand in order of decreasing absolute value.
 if not t:return 1
 if len(t)==1:return int(t[0]==1)
 n=len(t);d=t[0]-n
 if d<0:return 0
 return sum(ct(tuple(x+y for x,y in zip(t[1:],s))) for s in product(range(d+1),repeat=n-1) if sum(s)==d)
@lru_cache(None)
def R(t):
 return sum(2**s.count(1)*ct(tuple(x+y for x,y in zip(t,s))) for s in product(range(3),repeat=4) if sum(t)+sum(s)==10)
def deriv(D,m):
 out=defaultdict(int)
 for t,c in D.items():
  for i in range(4):
   u=list(t);u[i]+=m
   out[tuple(u)]+=c*(t[i]+2*(m+1)-4)
   for j in range(i):
    for b in range(1,m):
     v=u.copy();v[i]-=b;v[j]+=b;out[tuple(v)]-=c
 return out
def contraction(p):
 D={(0,)*4:1}
 for m in p[::-1]:D=deriv(D,m)
 return sum(R(t)*c for t,c in D.items())
# The omitted degrees 0,1 give zero by R(0)=0 and V1=0.
assert R((0,)*4)==0
data={2:[((2,),F(32814))],3:[((3,),F(16407))]}
data.update({k:kappa(k) for k in range(4,11)})
terms=[(-1)**k*sum(v*contraction(p) for p,v in data[k]) for k in range(2,11)]
print(terms)
assert sum(terms)==26
from itertools import combinations,permutations
from math import prod
def sign(p):
 return (-1)**sum(x>y for x,y in combinations(p,2))
A=[[[1,0,0],[0,-1,0],[0,0,0]],[[0,0,0],[0,1,0],[0,0,-1]],
   [[0,1,0],[1,0,0],[0,0,0]],[[0,0,0],[0,0,1],[0,1,0]],
   [[0,0,1],[0,0,0],[1,0,0]]]
def tr(p):
 return sum(prod(A[t][v[i-1]][v[i]] for i,t in enumerate(p))
            for v in product(range(3),repeat=5))
perms=list(permutations(range(5)))
a=F(sum(sign(p)*tr(p) for p in perms),120)
delta=prod(i-j for i,j in combinations(range(5),2))
b=sum(F(sign(p)*delta,10*prod((p[i]-p[i-1])**2 for i in range(5)))
      for p in perms)
assert (a,b)==(F(-1,4),6)
assert (28+F(4096,32))*a==26*a*b
print(a,b,a*b,156*a)
~~~
