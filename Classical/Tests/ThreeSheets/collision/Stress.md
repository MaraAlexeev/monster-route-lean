# A second example using only the stress tensor

Here is a smaller check with no choice of Ising factors. It works for any theory with the stated stress normalization. It uses an extra probe with several different weights and an explicit choice of coordinates.

Take the connected degree-three map

$$
z=f(t)=\frac{t(t^2-5)}{t^2-1},\qquad
D=t^2-1,\qquad P=t^4+2t^2+5,\qquad f'=P/D^2.
$$

The three points above infinity are $1,-1,\infty$. In the global coordinate $t$ make the linear combination

$$
B=\tfrac14 T(\infty)-\tfrac12(T(1)+T(-1))
+\tfrac16(T'(1)-T'(-1)).
$$

Each term gives zero on the sphere by itself. Here $T(\infty)=\lim_{s\to\infty}s^4T(s)$. Use these cover coordinates throughout. To use target coordinates one must transform the inserted fields too, including their scalar corrections.

With $c=24$, the stress two-point function is $12/(t-s)^4$. Differentiating in $s$ gives

$$
\begin{aligned}
Q(t)&=\langle T(t)B\rangle\\
&=3-6\big((t-1)^{-4}+(t+1)^{-4}\big)\\
&\quad+8\big((t-1)^{-5}-(t+1)^{-5}\big)\\
&=\frac{P}{D^3}(5+tf+2f^2).
\end{aligned}
$$

At a root of $P$, the last parenthesis equals $7(t^2-5)/2$, which is nonzero. Thus the differential has a simple zero at all four ramification points, giving the odd signal at each one. Since $\langle B\rangle=0$, the change of coordinate for the measured stress adds no scalar term.

Set $F_z(t)=t(t^2-5)-zD(t)$. Over an ordinary finite $z$ the three answers are

$$
\frac{Q(t)}{f'(t)^2}=\frac{5+tz+2z^2}{F_z'(t)},\qquad F_z(t)=0.
$$

Lagrange interpolation makes their sum the quadratic coefficient of a linear polynomial, hence zero. At $z=0$ they are exactly $-1,1/2,1/2$.

This is an actual mixed matrix element in the vacuum representation with an additional insertion. The primary-field construction in the preceding section avoids the use of a coordinate-dependent combination of different weights.
