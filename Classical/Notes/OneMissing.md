# One missing direction forces 96,256

[The new rank gap](SignRank.md) · [Removing stationarity by taking repeated products](ComplexSearch.md) · [Searching for any sign](ThirdSolution.md)

[Overview](../AllSizes.md) · [The bound and the sign](SharpSign.md) · [Exact arithmetic](check_missing.py)

**13 December 2026 · AI-generated classical argument for human review**

Can deleting one eigenspace ever make the remaining products fail to span the space? At a stationary direction there is only one way it can happen. The argument assumes the [Euclidean primary table and mixed traces](SharpSign.md#1-statement). It needs neither a prior symmetry nor a choice of subalgebra.

## 1. Statement

Let $v$ be any unit stationary point of the primary cubic on the sphere. Thus $v*v=\beta v$ for a real $\beta$, possibly zero. For any real $\alpha$ let

$$
V=F_v,\qquad T=V-\alpha I,\qquad D=\operatorname{im}T,\qquad
 R=\operatorname{span}\{a*b:a,b\in D\}.
$$

Here $D$ is the sum of the eigenspaces other than the one at $\alpha$. The product in $R$ is taken just once. In particular we do **not** assume $R\subseteq D$.

**Claim.** Either $R=P$, or all of the following hold.

* $\alpha^2=1/564$ and $\beta=92\alpha$. In particular $|\beta|$ equals the [sharp upper bound](SharpSign.md#3-one-nonnegative-polynomial).
* $R=D$ has dimension 100,627. The other 96,256 dimensions form precisely the $\alpha$-eigenspace.
* The sign that fixes $D$ and negates its complement preserves multiplication. Every one-ended diagram takes its value in $D$.

Conversely these two numerical conditions on $\alpha,\beta$ suffice for the second outcome. This classifies any failure of spanning in this test. It does not prove that one occurs.

## 2. One vector missed by the products

Suppose $R$ is proper. Choose a unit $z\perp R$ and put $Z=F_z$. Invariance of the inner product says exactly that

$$
T Z T=0.
$$

Indeed the pairing of this operator on inputs $a,b$ is $(z,(Ta)*(Tb))$. Take the trace against $F_y$ for arbitrary $y$. Expanding the [fourth, third and second mixed traces](Local-algebra-next.md#the-equations-on-the-traceless-space) gives

$$
\left[\tfrac{992}{3} V^2-(116\beta+1798\alpha)V+
 (\tfrac{40}3+\tfrac{13858}3\alpha^2)I+
 \tfrac{1930}9 vv^t\right]z=0.
$$

If $\beta=\alpha$, the quadratic in $V$ is strictly positive. Its discriminant is $-22017980\alpha^2/9-4(992/3)(40/3)$. The last operator is positive semidefinite. Hence this case is impossible.

Otherwise applying $TZT=0$ to $v$ yields $(V-\alpha I)Vz=0$. Only the zero and $\alpha$ eigenspaces can occur in $z$. The displayed operator preserves both and is strictly positive on the zero eigenspace, including when $\beta=0$. Thus $\alpha\ne0$, $Vz=\alpha z$ and $z\perp v$. Substitution gives our first equation,

$$
116\beta\alpha=40/3+3152\alpha^2.
$$

## 3. The second equation

Take the trace of $TZT$ against $VZ$. Cyclically rotating the terms gives

$$
0=\operatorname{tr}(V Z V V Z)
 -\alpha\left(\operatorname{tr}(V Z V Z)+\operatorname{tr}(V^2 Z^2)\right)
 +\alpha^2\operatorname{tr}(V Z^2).
$$

For clarity the four terms before their multipliers are

$$
\begin{aligned}
\operatorname{tr}(V Z V V Z)&=-14\beta^2\alpha+
 \tfrac{70}{3}\beta\alpha^2+49\alpha^3+\tfrac{245}9\alpha+\tfrac{10}3\beta,\\
\operatorname{tr}(V Z V Z)&=\tfrac{992}3\alpha^2-116\beta\alpha+\tfrac{40}3,\\
\operatorname{tr}(V^2 Z^2)&=\tfrac{496}3\beta\alpha+\tfrac{148}3\alpha^2+\tfrac{965}9,\\
\operatorname{tr}(V Z^2)&=899\alpha.
\end{aligned}
$$

In the fifth trace the repeated input kills the alternating part. If the two $z$'s form an outer pair in a tree, its value is $\beta^2\alpha$. Otherwise a central $z$ gives $\beta\alpha^2$ and a central $v$ gives $\alpha^3$. Metric pairings survive only on equal letters. The [script](check_missing.py) enumerates these terms.

Multiplying the trace equation by nine gives

$$
0=-126\beta^2\alpha-234\beta\alpha^2+5112\alpha^3-840\alpha+30\beta .
$$

Multiply by $\alpha$ and substitute $\beta\alpha$ from §2. The result factors as

$$
0=\tfrac{60}{841}(1-564\alpha^2)(25+2343\alpha^2).
$$

The second factor is positive. The first gives $\alpha^2=1/564$, and §2 gives $\beta=92\alpha$.

## 4. What the missing direction implies

Change both signs if necessary to make $\alpha>0$. In the full table the vector

$$
e=\tfrac{\sqrt{141}}{24}v+\tfrac1{48}\omega
$$

satisfies $e^2=2e$ and $2(e,e)=1/2$. By [the equality calculation](SharpSign.md#4-the-mixed-products-at-equality), $V$ has eigenvalues $92\alpha,-2\alpha,22\alpha,\alpha$. The last is the energy-$1/16$ space of $L_e$. Its orthogonal complement in $P$ is closed under the primary product, and negating just that eigenspace is a symmetry by [the odd triple calculation](SharpSign.md#5-why-the-remaining-odd-triples-vanish).

Moreover $v\in D$ and $V$ is invertible on $D$. Hence $v*D=D$ and $R=D$. This proves both the forward implication and its converse starting from just the two numerical conditions. The argument concerns the span of products of vectors after a specified deletion. One-ended diagrams need no chosen inputs. They lie in $D$ because the sign fixes their outputs.

## 5. A consequence for arbitrary subalgebras

Suppose a proper primary subalgebra $D_0$ contains a nonzero vector acting by a scalar on $W_0=D_0^\perp$. There is no stationarity hypothesis. We show that $D_0$ itself must be one of the subalgebras just described.

Let $U$ be the space of all such vectors inside $D_0$, including the zero vector. Write $F_y|_{W_0}=\ell(y)I$. The [fourth-trace calculation](SharpSign.md#5-why-the-remaining-odd-triples-vanish), rescaled and polarized, shows $U$ is closed and

$$
\ell(y*y')=c(y,y')+d\ell(y)\ell(y'),\qquad
 c=10/87,\quad d=788/29.
$$

Here $c$ multiplies the inner product. In particular $\ell\ne0$ by taking any nonzero $y=y'$. Its Riesz vector $h\in U$ satisfies $h*y=c y+d\ell(y)h$ for every $y\in U$, by invariance of the product. Thus $v=h/\|h\|$ is stationary and $\alpha=\ell(v)=\|h\|$. The space $\operatorname{im}(F_v-\alpha I)$ lies in $D_0$, so all its products lie there as well. The test applies.

In fact $U=\mathbb R v$. Otherwise on a nonzero element of $U$ perpendicular to $v$ the eigenvalue of $F_v$ would be $c/\alpha$. Its ratio to $\alpha$ is $564c=1880/29$, absent from the list in §4. Finally write $\ker T=W_0\oplus W'$ orthogonally. Then $W'\subset D_0$. Its products with $W_0$ lie in $W_0$ by closure of $D_0$ and invariance, and in $D$ by the sign from §4. Therefore they vanish. This puts $W'$ inside $U$, forcing $W'=0$ and $D_0=D$.

In particular the [earlier search by repeated closure](SharpSign.md#6-a-test-that-starts-with-a-vector-and-a-number) cannot produce a proper subalgebra of this kind without an Ising equality point. This limits that search as an independent way to find a first symmetry.
