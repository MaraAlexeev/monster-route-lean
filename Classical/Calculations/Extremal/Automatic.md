# Why the zero-mode tests are automatic after the fourth grade

*Independent calculation for review, 15 December 2026*

**Proposition.** Suppose the construction of [Recursion §§2–4](../../Papers/Recursion.md) has passed through weight $q\ge4$. Only nondegeneracy of the Gram quotients is needed here. Form the entire Gram quotient at $h=q+1$, allowing either signature. Then

$$
 R_\omega=hS,\qquad S^*R_a=R_a^*S.
$$

Thus once grade four has passed, the subsequent zero-mode tests need no additional hypotheses on the table. Neither positivity of the new Gram matrix nor surjectivity of the new $S$ follows from this proposition. If $S$ is surjective then the new zero modes exist and are unique by the argument in Recursion §4.

Use $x_i=x[i]$, $X=x_0$. In particular $A=a_0$, $B=b_0$, $C=c_0$. All subscripts on operator letters are physical mode indices. $\sum_{\rm sym}$ adds the two orders of $a,b$.

## 1. Closing the top identity on the previous grade

The construction gives the mixed identities, (A), the grading and $[A,T]=a_{-1}$ through weight $q$. By adjunction $[L_1,A]=a_1$. At the initial grades translation on the vacuum is immediate and in weight three it is the first prescription of (3), extended to the conformal input by grading.

Set

$$
 E=D_{a,b}(0,-1)=\sum_{\rm sym}[A,b_{-1}]-(ab)_{-1}.
$$

Through output $q-1$ this vanishes by $[L_1,D(0,-2)]=D(1,-2)+2E$, with peak at most $q$. To obtain output $q$ we cannot yet use that argument. Instead test against $TV_{q-1}+c_{-2}V_{q-2}$, which already spans $V_q$.

On $V_{q-1}$, $[L_1,E]=0$ follows from $[L_1,b_{-1}]=2B$ and

$$
 M_1(x,y)=[x_1,y_{-1}]=[X,Y]+(xy)_0.
$$

We also have $[c_2,E]=0$ there. The details matter for the upper weight bound. Use $[c_2,A]=[c_1,a_1]+(ac)_2$ from adjoint (A) and $[c_2,b_{-1}]=[c_1,B]+(cb)_1$ from the mixed relation. They give

$$
\begin{aligned}
 [c_2,E]={}&\sum_{\rm sym}\left(
 [[c_1,a_1],b_{-1}]+[A,[c_1,B]]
 +[(ac)_2,b_{-1}]+[A,(cb)_1]\right)\\
 &-[c_1,(ab)_0]-(c(ab))_1.
\end{aligned}
$$

By Jacobi and $M_1$ the sum of the first two terms is

$$
 2[c_1,(ab)_0]+\sum_{\rm sym}
 \left(-[a_1,[C,B]]+[A,[c_1,B]]-[a_1,(cb)_0]\right).
$$

For the two double brackets in this last sum, Jacobi gives

$$
 \sum_{\rm sym}\big(-[[a_1,C]+[c_1,A],B]-[C,[a_1,B]]+[c_1,[A,B]]\big)
 =-\sum_{\rm sym}[(ac)_1,B]-[C,(ab)_1].
$$

Here $[a_1,C]+[c_1,A]=(ac)_1$ and $\sum_{\rm sym}[a_1,B]=(ab)_1$ use **only** $D(1,0)$ on $V_{q-1}$, the adjoint of $E$ with output $q-1$. Finally $[(ac)_2,b_{-1}]=[(ac)_1,B]+((ac)b)_1$. Substitution leaves

$$
 [c_2,E]=D_{c,ab}(1,0)-\sum_{\rm sym}D_{a,cb}(1,0)=0.
$$

The lower identities kill $E L_1$ and $E c_2$. Hence $L_1 E=c_2 E=0$ on $V_{q-1}$. Surjectivity of the **previous** $S$ and nondegeneracy give $E=0$ there. This proves the last missing instance, with no comparison at weight $h$.

## 2. The conformal prescription at the new grade

For $v\in V_{h-2}$ write $Y=[T,b_{-1}]$. For $t>0$ the mixed relations give $[c_t,T]=(t+1)c_{t-1}$ and $[c_t,b_{-1}]=[c_{t-1},B]+(cb)_{t-1}$. Then

$$
\begin{aligned}
 [c_t,Y]v
 &=\big((t+1)[c_{t-1},b_{-1}]+[T,[c_{t-1},B]]+[T,(cb)_{t-1}]\big)v\\
 &=tD_{c,b}(t-1,-1)v=0.
\end{aligned}
$$

This uses $[T,B]=-b_{-1}$ only through output $q$ and the same translation for $c,cb$ at $t=1$. At $t=2$ the scalar term has coefficient $\binom{1}{2}=0$. The case $t=1$ is precisely §1. Also $Yc_t v=0$ by the lower instance of (A) with $a=\omega$. The adjoint images of all positive modes span the full Gram quotient by its construction, so $Yv=0$. Together with grading this says $R_\omega=hS$.

## 3. The new scalar pairings

Apply [SmallSpan §§2–3](SmallSpan.md) with every grade $V_r$ replaced by $V_{r+h-6}$. The only numerical change is $12A\mapsto 2hA$ in the common value for two derivative symbols. Their mixed pairing with a product has defect $-2E$ on $V_{h-2}$, now zero by §1. For two product symbols the defect is

$$
 [M_2(c,b),A]+M_2(c,ab)-M_2(ac,b)
 +[c_2,[a_{-1},b_{-1}]]-[[c_1,a_1],b_{-2}],
$$

where $M_2(x,y)=[X,Y]+2(xy)_0+(x,y)I$. The two final brackets sum to

$$
 -[M_1(c,a),B]+[C,M_1(a,b)]
 +2M_1(ac,b)-2M_1(c,ab)+M_1(a,cb)-M_1(cb,a)
$$

by the mixed differences and §1. Thus Jacobi and $(c,ab)=(ac,b)$ cancel everything. Throughout, any zero mode is on grade at most $q$. No new operator has been assumed to act on grade $h$.

The [free-word check](check_words.py) verifies both commutators in §1 at $q=4,5,6,17$ using only relations with peak at most $q$ and omitting the top $E$ and its adjoint for nonconformal inputs. It then verifies the three pairings at $h=q+1$ by rational row reduction. This is a separate numerical check of the formulas. The general argument is above.
