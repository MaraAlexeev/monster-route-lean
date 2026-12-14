# What fails in a direct one-round reduction

Use the notation of [the two-round calculation](TwoRounds.md). Assume only a unit $z\perp D_2$. Thus $Tz=0$ and $TZT=0$. Write $Y=F_v$, $m=10/87+(788/29)x^2$. One still has $Yz=mz$ and $F_w z=nz$, where now
$$
14n=10\beta/3-26mx+568x^3-280x/3 .
$$
In this note $h=(z,F_{u*w}z)$ and $j=(z,F_{v*v}z)$. The two propagation rules $h=cb+dxn$, $j=cb+dm^2$ are unavailable.

Tracing $TZT$ against arbitrary products of two slices gives, with $\{A,B\}=AB+BA$,
$$
\{R,Z\}+\left(\tfrac{10}3+594x^2-22m\right)Z+
\tfrac{10}3\left(z(v-29xu)^t+(v-29xu)z^t\right)=0,
\qquad R=-18V^2-8xV+4Y .
$$
Here $VZV=x(VZ+ZV)-x^2 Z$ was substituted. For example, in the fifth trace in order $u,z,u,a,b$, the trees before substituting for $VZV$ give
$$
-18\{V^2,Z\}+4\{Y,Z\}+
\tfrac{23}3 x\{V,Z\}+\tfrac{101}3 VZV+
(\tfrac{178}3x^2-22m)Z .
$$
The two fourth traces subtract $x(\tfrac{148}3\{V,Z\}+\tfrac{992}3xZ)$ from the tree part. The third trace adds $899x^2Z$.

One might try to recover the missing $L(u,v,u)=0$ by tracing this matrix identity against $YZ$. Instead the result of that contraction, reducing all traces of at most five letters, is
$$
\tfrac{47}3 L(u,u,v)+\tfrac{1984}{9}m(10+2364x^2-87m).
$$
Both terms already vanish. For this calculation $Yz=mz$ and $F_wz=nz$ suffice. No scalar action on the two fourth powers is assumed.

A control for these scalar contractions is
$$
 x=\beta=n=j=0,\qquad m=\tfrac{10}{87},\qquad b=\tfrac1{10},\qquad h=\tfrac{3623}{136242}.
$$
It satisfies $L(u,u,u)=L(u,u,v)=0$ and the preceding contraction. Also the Norton form on $u,v$ with $z$ fixed is diagonal with strictly positive entries $m+1/3$ and $b/3-m^2$. Yet $L(u,v,u)\ne0$. This is a control for the scalar equations only. It gives no realization of the full matrix identity or of the multiplication table.
