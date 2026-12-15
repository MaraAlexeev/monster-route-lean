# When does a multiplication table extend to a vertex operator algebra?

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

## Abstract

At central charge 24 with no weight-one states, suppose the number of weight-two primaries attains the proposed bound of 196,883. We give a recursive test for a real weight-two algebra to occur in such a positive theory. At each weight the inner products are determined first. The only operators left to construct preserve weight. One identity for these operators suffices to recover the full commutator relations and locality. Thus there is at most one positive extension of a **given** table. Whether two inequivalent tables can pass all the tests remains open.

## 1. What has to agree?

Use $Y(a,z)=\sum_j a_jz^{-j-1}$. Let $B$ be a commutative real algebra of dimension 196,884 with positive invariant inner product, unit $\omega/2$ and $(\omega,\omega)=12$. We want a real vertex operator algebra of CFT type with normalized positive invariant form, $V_1=0$, $V_2=B$, conformal vector $\omega$ and product $a_1b=ab$. Such an algebra has charge 24.

Imagine constructing one grade at a time. The same state can be obtained by several sequences of operations. One has to show that acting on that state gives the same answer for every way of producing it. Our test does this by comparing scalar products. There is no search for new structure constants at high weight.

Write $a[m]=a_{1+m}$ for $a\in B$. The operator $a[m]$ lowers weight by $m$, and $a[m]^*=a[-m]$. Set $L_m=\omega[m]$, $T=L_{-1}$ and $L_a b=ab$ for $a,b\in B$, distinguishing a vector subscript from an integer. The key equation is

$$
 [a[0],b[-2]]=[a[-1],b[-1]]+(ab)[-2]. \tag{A}
$$

Each side raises weight by two. The operators on the right will already be known when constructing $a[0]$ on the target grade.

**Theorem.** A positive realization exists if and only if the construction in §§2–4 passes at every weight. Any isometric isomorphism between the input algebras of two realizations extends uniquely to an isometric vertex operator algebra isomorphism. Above weight six the positivity checks can be omitted.

**Commutator lemma.** On the graded space constructed by the Gram rule in §2, suppose the zero modes are self-adjoint, $L_0$ gives the grading, and (A) holds for every pair in $B$ on every grade. Then all adjacent commutator identities (1) hold.

The lemma, proved in §5, accounts for the small number of tests. It does not use positivity, the special dimension or modularity. The converse direction of the theorem uses previous results in this project, chiefly [the spanning theorem](FourModes.md) and [the weight-three action](PhysicalAction.md).

For comparison, [Dong, Griess and Lam, Theorem 1](https://arxiv.org/pdf/math/0506321#page=2) identify Moonshine given its Griess algebra under their hypotheses. [Miyamoto, Proposition 19](https://arxiv.org/pdf/2312.02427#page=11) uses a comparison of finite Poisson algebras. Our question here is how to **test a proposed input** without identifying it with Moonshine first.

Put $A_a(z)=\sum_m a[m]z^{-m-2}$. The adjacent commutator identity is

$$
D_{a,b}(m,n)=[a[m],b[n]]-[a[m-1],b[n+1]]
-(ab)[m+n]-\binom m2\delta_{m+n,0}(a,b)I=0. \tag{1}
$$

The binomial is the polynomial $m(m-1)/2$. The ordinary commutator has contributions from $a_jb$ for $0\le j\le3$. Taking the difference at fixed $m+n$ cancels the $j=0$ contribution. The $j=1$ term gives $ab$, $a_2b=0$, and $a_3b=(a,b)\mathbf1$ gives the displayed binomial by Pascal's identity. Call the difference on the left the defect. Thus $D$ vanishes in any realization.

Start with $V_0=\mathbb R\mathbf1$ with vacuum norm one, $V_1=0$, $V_2=B$. Each $a[0]$ vanishes on the vacuum and acts on $B$ by $L_a$, multiplication by $a$. Put $a[-2]\mathbf1=a$, take adjoints, and set the other maps between these grades to zero. These choices give $a[2]b=(a,b)\mathbf1$.

## 2. The Gram step

Suppose all maps between grades below $h$ have been constructed, $h\ge3$. Form

$$
E_h=\bigoplus_{m=1}^h B\otimes V_{h-m}.
$$

Denote a generator in its $m$th summand by $a[-m]u$. Define its pairing against $b[-n]v$ by pairing $u$ with

$$
\left(b[-n]a[m]+[a[m-1],b[1-n]]
       +(ab)[m-n]+\binom m2\delta_{m,n}(a,b)I\right)v. \tag{2}
$$

Here $m,n\ge1$ and $v\in V_{h-n}$. The first intermediate grade is $h-m-n$. In the shifted commutator the intermediate grades are $h-1$ and $h-m-n+1$. The product term goes directly from $h-n$ to $h-m$. All are below $h$, even when $m=n=1$.

The pairing is symmetric by taking adjoints on the lower spaces and interchanging $(a,m)$ and $(b,n)$. Through weight six require positive semidefiniteness. At every weight take the quotient by the radical to form $V_h=E_h/\operatorname{rad}E_h$. The quotient maps give every creation map into this grade. Define the lowering maps from it by adjunction. Now $D(m,-n)$ vanishes on $V_{h-n}$ for $m,n\ge1$ by (2) and nondegeneracy on $V_{h-m}$. If $m>h$ its output lies in negative degree. The mixed cases peaking in grades one or two follow directly from the seed. In particular $D(1,-1)$ on the vacuum is zero, and $D(2,-2)$ there reduces to $a[2]b=(a,b)\mathbf1$.

In an actual positive VOA the radical of (2) is exactly the kernel of the map from formal symbols to states. The construction recovers the whole grade if the states span. For the specified dimension and charge, [Four Casimirs, §§3–4](FourModes.md) gives the span. In grade three, $a[-1]b$ generates the primaries modulo derivatives. In grade four, $a[-2]b$ generates the primaries modulo Virasoro descendants, which lie in $TV_3+B[-2]B+B[-4]V_0$, where $T=\omega[-1]$. For $h\ge5$ one may use just $TV_{h-1}+B[-3]V_{h-3}$.

## 3. Grade three

Formula (2) gives

$$
\begin{aligned}
(a[-3]\mathbf1,c[-3]\mathbf1)&=4(a,c),\\
(a[-3]\mathbf1,c[-1]d)&=2(a,cd),\\
(a[-1]b,c[-1]d)&=(ab,cd)+(ac,bd)-(ad,bc).
\end{aligned}
$$

Consequently $Tb=b[-3]\mathbf1$ and the projection of $a[-1]b$ onto $TB$ is $T(ab)/2$. Put $X(a,b)=a[-1]b-T(ab)/2$. These span $(TB)^\perp$ and are alternating. In a realization they are primary and their zero modes on $B$ are $C(a,b)=[L_a,L_b]$.

For a primary $x\in P=B\cap\omega^\perp$ prescribe

$$
\begin{aligned}
x[0]Tb&=T(xb)+x[-1]b,\\
(X(a,b),x[0]X(c,d))&=-\frac1{104}
\operatorname{tr}_B\left(C(a,b)L_xC(c,d)\right).
\end{aligned} \tag{3}
$$

Require these formulas to give a well-defined self-adjoint operator, with the missing off-diagonal block fixed by adjunction. Set $\omega[0]=3I$ and extend linearly. Equation (3) agrees with [PhysicalAction, Theorem 2](PhysicalAction.md). There the isometric image of $X(a,b)$ is $C(a,b)/\sqrt{564}$ with the Hilbert–Schmidt form. For skew matrices $C,C'$ the inner product of $C$ with $F_xC'+C'F_x$ is $-2\operatorname{tr}(CF_xC')$. Thus the factor is $-2\cdot141/(52\cdot564)=-1/104$. A [weight-eight calculation](../Calculations/Extremal/ThirdTrace.md) gives a separate verification from the vacuum Casimirs through eight.

## 4. The test at every subsequent weight

For $h\ge4$ take the map

$$
 S: V_{h-1}\oplus (B\otimes V_{h-2})\longrightarrow V_h,\qquad
 S(u,b\otimes v)=Tu+b[-2]v.
$$

Require surjectivity. In an actual realization grade four is spanned this way by the pair map onto the primary part, derivatives and $L_{-2}B$. In particular $L_{-4}\mathbf1=T^2\omega/2$. In higher grades [Four Casimirs, (1)](FourModes.md) gives spanning by derivatives and $b[-3]v$, and $b[-3]=[T,b[-2]]$.

For each $a\in B$ form the following known map on the source of $S$.

$$
\begin{aligned}
 R_a(u,0)&=T a[0]u+a[-1]u,\\
 R_a(0,b\otimes v)&=b[-2]a[0]v+[a[-1],b[-1]]v+(ab)[-2]v.
\end{aligned}
$$

Require $R_\omega=hS$ and the symmetry

$$
          (R_a x,Sy)=(Sx,R_a y)\qquad\text{for all }x,y. \tag{4}
$$

This one symmetry checks every linear dependency, including dependencies mixing the two summands. Indeed if $Sx=0$, then $R_ax$ pairs to zero with the entire grade. By nondegeneracy $R_ax=0$. There is therefore a unique self-adjoint $a[0]$ with $a[0]S=R_a$. Its prescription on the second summand is exactly (A). On the first it is translation covariance.

These are finite linear algebra tests at each grade. Their sizes can be enormous. At grades zero through three also check (A) wherever its output belongs to those grades, with the initial zero modes of §§2–3. The mixed relations always come from (2), using **all** its generators before taking the smaller span $S$.

## 5. Proof of the commutator lemma

Abbreviate the defect $D_{a,b}(m,n)$ to $D(m,n)$. We know $D(0,-2)=0$ and $D(m,n)=0$ for $m\ge1,n<0$. We call the latter indices mixed. Two symmetries will be useful.

$$
 D_{a,b}(m,n)=D_{b,a}(n+1,m-1),\qquad
 D_{a,b}(m,n)^*=D_{b,a}(-n,-m).
$$

The first follows by swapping the two commutators. For the scalar term use $\binom{1-m}2=\binom m2$.

### 5.1. Two initial consequences

With $a=\omega$, (A) gives $[T,b[-1]]=0$. The mixed relation at $(1,-1)$ gives $[L_1,b[-1]]=2b[0]$ and in particular $[L_1,T]=2L_0$. Commuting $L_1$ with $[T,b[-1]]=0$ gives $[T,b[0]]=-b[-1]$. By adjunction $[L_1,b[0]]=b[1]$. Now the mixed relation at $(1,-2)$ gives $[L_1,b[-2]]=3b[-1]$. Hence

$$
 0=[L_1,D(0,-2)]=D(1,-2)+2D(0,-1),
$$

so $D(0,-1)=0$. This argument uses the identities on the whole graded space. A successful finite prefix need not give every derived identity at its last grade.

Define the error in covariance by

$$
 E_a(k,m)=[L_k,a[m]]-(k-m)a[k+m]
 -\binom{k+1}3\delta_{k+m,0}(\omega,a)I .
$$

For $k=-1,-2$ we already have $E_a(k,m)=0$ for all $m\ge0$. At $m=0$ use translation above and $D_{a,\omega}(0,-2)=0$. For $m>0$ use the mixed identities with second argument $\omega$, moving the index of $\omega$ toward zero until one of the two indices vanishes. The scalar follows by summing the binomials, or directly from $D_{a,\omega}(2,-2)$.

### 5.2. Covariance at the next grade

Induct on **output weight** $h$. We prove $E_a(k,-s)=0$ for $k=-1,-2$, $s>0$, and then $D(i,j)=0$ for $i\le0,j<0$ with this output. The other indices of $D$ follow by the two symmetries and the mixed cases. Negative grades are zero.

For fixed $k=-1,-2$ set

$$
 H(i,j)=[E_a(k,i),b[j]]+[a[i],E_b(k,j)].
$$

Expanding by the Jacobi identity for linear operators gives

$$
\begin{aligned}
 [L_k,D(i,j)]={}&H(i,j)-H(i-1,j+1)-E_{ab}(k,i+j)+U_k(i,j),\\
 U_{-1}(i,j)={}&-iD(i-1,j)-(j+1)D(i,j-1),\\
 U_{-2}(i,j)={}&-(i+1)D(i-2,j)+D(i-1,j-1)-(j+2)D(i,j-2).
\end{aligned} \tag{5}
$$

For example, expand each adjacent difference into two commutators. At $k=-2$ the coefficients in order of decreasing first index are $-j-2,j+3,-i-2,i+1$. The scalar coefficients in the two $U$ rows at $i+j=-k$ are $0,2$ times $(a,b)$ respectively, cancelling those in $-E_{ab}$ since $(\omega,ab)=2(a,b)$. A [short calculation](../Calculations/Extremal/adjacent.py) checks the formal coefficients.

To prove $E_b(k,-s)u=0$ with $u$ of weight $h+k-s$, apply any lowering mode $a[t]$ with $t>0$. We may pass it across the error because $E_b(k,-s)a[t]u=0$ by the induction hypothesis. We need only show $H(t,-s)u=0$.

Use (5) along the line $i+j=t-s$, starting at $(t,-s)$ and taking the step $(i,j)\mapsto(i-1,j+1)$ until one index reaches zero. At each step before the endpoint, $D(i,j)$ is mixed and vanishes globally. The terms in $U_k$ have output $h-t<h$. Any raising identity there is known by induction, and any lowering identity by taking adjoints on the input of weight $h+k-s<h$. The remaining cases are mixed or swaps of mixed cases. The $E_{ab}$ term vanishes by the same lower output or by §5.1.

Thus $H$ is unchanged at each step on $u$. At the endpoint with $j=0$ both errors vanish by §5.1. If $i=0$ and $j<0$, the remaining error $E_b(k,j)$ acts with output $h-t<h$ and the other factor preserves grade. So the endpoint is zero. All lowerings kill $E_b(k,-s)u$. Their adjoint images span $V_h$ by construction, proving covariance at this output.

### 5.3. Adjacent differences at the same grade

Now induct a second time, on the amount $p=-i-j$ raised, at fixed output $h$. This is necessary because a term $D(i,j)Tu$ in a commutator can still have output $h$.

In (5) applied to raising indices $i\le0,j<0$, all errors vanish by §5.2 and the earlier grades. All intermediate weights for those errors are at most $h$. For a defect raising by $p$, the left sides used to obtain it involve defects raising by $p-1$ or $p-2$, hence vanish by the two inductions.

At $p=1,2$ use §5.1, (A) and $D_{a,b}(-1,-1)=D_{b,a}(0,-2)$. For $p\ge3$ first use $U_{-1}(0,1-p)=0$ to get $D(0,-p)=0$. Put $n=2-p<0$. Using $U_{-2}(0,n)=0$ and $U_{-1}(-1,n)=0$ gives

$$
 \begin{aligned}
 -D(-2,n)+D(-1,n-1)&=0,\\
 D(-2,n)-(n+1)D(-1,n-1)&=0.
 \end{aligned}
$$

Since $n\ne0$ both defects vanish. The equation $U_{-1}(-j,l)=0$ for $j-l=p-1$ and $l<0$ gives each next defect with first index $-j-1$ from the one with first index $-j$. This exhausts the raising indices and finishes both inductions.

## 6. Sufficiency

Summing (1) from first index zero at fixed total $k$ gives, with $f(m)=\binom{m+1}3$,

$$
[L_m,b[k-m]]=(2m-k)b[k]+f(m)\delta_{k,0}(\omega,b)I.
$$

Taking $b=\omega$ yields the Virasoro commutators at $c=24$ since $(\omega,\omega)=12$. Taking $m=-1$ gives $[T,b[r]]=-(r+1)b[r-1]$, the translation law. Also $T\mathbf1=0$.

The grading gives lower truncation of $A_a(z)$ and $A_a(z)\mathbf1=a+O(z)$. At fixed total index the subtracted terms on the right of (1) are polynomial of degree at most two in $m$. Three further differences give zero, so the fourth difference of the commutator vanishes. This is precisely

$$
(z-w)^4[A_a(z),A_b(w)]=0.
$$

All grades are spanned by words of these modes on the vacuum by construction. Hence [De Sole and Kac, Definition 1.1, Theorem 1.5 and Corollary 1.7](https://arxiv.org/pdf/math-ph/0511055#page=9) apply on the complexification with all fields even. This extension theorem permits arbitrary mode indices on generating words, including $a[-1]=a_0$. The generated fields are defined over the reals by uniqueness. The Virasoro calculation, finite grading and $L_{-1}=T$ give a VOA.

The orthogonal direct sum form is invariant. Its map to the restricted contragredient intertwines the generating modes since $L_1a=0$ and $a[m]^*=a[-m]$ for $a\in B$. The set of states whose modes are intertwined is closed under all mode products by the module iterate identity, hence contains the whole VOA. This is the invariant-form criterion in [Carpi, Kawahigashi, Longo and Weiner, §4, equations (78)–(81)](https://arxiv.org/pdf/1503.01260#page=30).

**Why the positivity checks stop at six.** We now have a VOA with a normalized invariant real form, positive through weight six. Apply [the bound, equation (3)](Capacity.md) at $d=196883$. Its proof uses only these grades. For $I$ the identity on the primary subspace the components $B_2(I),B_4(I),B_6(I)$ vanish. The odd primary components of the symmetric pair vanish by skew symmetry modulo derivatives. Hence $\lambda_6$ lies in the vacuum family. Indeed one can test against descendants of every positive-weight primary by moving the Virasoro operators to the other side and using $L_j\lambda_n=(n+j-2)\lambda_{n-j}$. [Positivity from weight two](Positivity.md) now applies to the whole graded space.

Conversely a positive realization with these input dimensions satisfies the two spanning statements and the grade-three formula by the results cited above. The successive quotient spaces and zero modes are therefore forced. An isomorphism of inputs preserving the product, form and unit transports the construction at every grade. It follows that the realization, when it exists, is unique up to the unique isomorphism inducing the specified input identification.

## 7. The limit of the test

[The four mixed trace laws](Capacity.md) are necessary, so they can be checked before the recursion begins. By [the finiteness argument](../AxisMoments/RankIdentity.md) they leave only finitely many isometry classes of candidate tables. Each class with no realization fails at a finite grade. The maximum of those first failures, or zero if there are none, gives a uniform finite cutoff **in principle**. This proof supplies neither a value for the cutoff nor a list of the classes.

[Consistency through five](ThroughFive.md) shows that no table passing the four trace laws fails these tests below weight six. For a prescribed table, every higher operation is determined. For the original Monster question we still have to show that every other table fails somewhere. The [geometric separation estimate](Separation.md) restricts what a different surviving table could look like.
