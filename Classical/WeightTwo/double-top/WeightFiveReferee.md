# Independent check of the weight-five identity

**Verdict.** The proposed $F$ and its Gram operator are correct, with the determinant metric on $\bigwedge^2 B$. The argument gives the further identity $ww^*=282I$ on primary weight three. It uses no transposition orbifold.

Use the positive real form of a unitary holomorphic VOA of CFT type with $V_1=0$, central charge 24 and the usual rationality and finiteness assumptions. Write $B=V_2$ on that real form, use VOA indices $x_j=x_{(j)}$, and put $D=L_{-1}$, $Q_h=\ker(L_1|V_h)$. Since $L_1 B=0$, the adjoint of $x_j$ is $x_{2-j}$ for real $x\in B$. Also $D^*=L_1$. See [Carpi and Codogni, §2.1 and §12.1](https://arxiv.org/pdf/2605.26972#page=12).

Put $xy=x_1y$, $w(x,y)=x_0y-D(xy)/2$, and $C(x,y)=x_{-2}y-y_{-2}x$. Skew symmetry gives $w(y,x)=-w(x,y)$ and $x_{-1}y-y_{-1}x=Dw(x,y)$. The $L_1$ commutators imply
$$
L_1 w=0,\qquad L_1 C=4Dw,\qquad L_1D^2w=14Dw.
$$
Hence $F=C-2D^2w/7$ is the orthogonal projection of $C$ to $Q_5$.

Two consequences of the mode commutator are
$$
[x_2,u_0]=[x_1,u_1]+(xu)_1,\qquad
[x_4,u_{-2}]=[x_1,u_1]+3(xu)_1+4(x,u)I.
$$
The first, applied between $y,v\in B$, gives
$$
(x_0 y,u_0 v)=(xy,uv)-(xv,yu)+(xu,yv).
$$
The derivative parts pair to $(xy,uv)$, so $(w(x,y),w(u,v))=(xu,yv)-(xv,yu)$. The second gives
$$
(x_{-2}y,u_{-2}v)=(xy,uv)-(xv,yu)+3(xu,yv)+4(x,u)(y,v).
$$
Antisymmetrize in both pairs, without dividing by two. This yields $C^*C=8I+8w^*w$. As $(D^2)^*D^2=84I$ on $Q_3$, the projection removes $48w^*w/7$ and leaves
$$
F^*F=8I+\tfrac87 w^*w.
$$
Positivity proves injectivity. The holomorphic character with this gap is $j-744$. The corresponding equality of dimensions is
$$
\dim Q_5=20\,245\,856\,256-864\,299\,970=19\,381\,556\,286
=\binom{196\,884}{2}.
$$
Here $D$ is injective on positive weights since $\|Dv\|^2=2h\|v\|^2+\|L_1 v\|^2$ on $V_h$.

## A consequence for $Q_3$

All $z\in Q_3$ are primary since $L_2z\in V_1=0$ and $L_3=[L_2,L_1]$. Set
$$
Rz=L_{-2}z-\tfrac3{14}D^2z.
$$
Then $Rz\in Q_5$ and $R^*R=24I-(9/196)\,84I=(141/7)I$. Also $L_2 C=10w$ and $L_2D^2w=18w$, hence $R^*F=34w/7$. In computing $[L_2,x_{-2}]$ the possible vacuum mode from $L_2x$ vanishes. With $A=ww^*$, surjectivity of $F$ implies
$$
\tfrac{141}{7}I
=R^* F(F^*F)^{-1}F^*R
=\left(\tfrac{34}{7}\right)^2 A(8I+8A/7)^{-1}.
$$
Thus $ww^*=282I$, $F w^*=68R$, and $F$ restricts to a scaled isometry on $\ker w$. These identities provide an exact projection onto $P_3=Q_3$ in terms of the weight-two product. They do not by themselves produce an Ising vector.


## Bound at any charge below 25

In a unitary CFT-type VOA with $V_1=0$ the Gram calculations for $F$, $w$ and $F^*R$ are unchanged. Only
$$
R^*R=\left(12+\tfrac c2-\tfrac{27}7\right)I=\tfrac{114+7c}{14}I
$$
changes. No holomorphic character is required. The orthogonal projection $F(F^*F)^{-1}F^*$ is at most the identity, giving
$$
\frac{1156}{49}A(8I+8A/7)^{-1}\ \le\ \frac{114+7c}{14}I.
$$
On each spectral subspace this simplifies to $28(25-c)A\le28(114+7c)I$. For $c<25$,
$$
ww^*\le\frac{114+7c}{25-c}I.
$$
At $c=24$ the 282 attained above is precisely this bound.

Take a graded unitary vertex subalgebra $E$ in the charge-24 holomorphic setting, with its own stress tensor $e$ of charge $c<24$ and the same translation on $E$. Assume the complementary stress tensor $\omega-e$ commutes with $E$, as in the coset setting below. Thus $P_3(E)\subset P_3(V)$ and $w_E$ agrees with $w$ on $B_E=E_2$. For $N=B_E^\perp\subset B$ and $z\in P_3(E)$ the projection of $w^*z$ into $\bigwedge^2 B_E$ is $w_E^*z$. Its component in $B_E\wedge N$ vanishes since for $x\in B_E,y\in N$ one has
$$
(w(x,y),z)=(y,x_2z)=0.
$$
Consequently
$$
\|\operatorname{pr}_{\wedge^2 N}w^*z\|^2
=282\|z\|^2-\|w_E^*z\|^2
\ \ge\ \frac{289(24-c)}{25-c}\|z\|^2.
$$
Every nonzero such $z$ forces a component built from two weight-two states outside $E$. The complement stress tensor $\omega-e$ itself contributes no coefficient since $(\omega-e)_2 z=0$.

## Splitting into two commuting stress tensors

Let $\omega=e+f$ be a unitary commuting split with both charges positive. Put $U_e=\operatorname{Com}(\operatorname{Vir}(f))$ and $U_f=\operatorname{Com}(\operatorname{Vir}(e))$ inside $V$. The eigenspaces $B_h$ of $e_1$ on $B$ have energies $0\le h\le2$, and $(U_e)_2=B_2$, $(U_f)_2=B_0$. Indeed the two Virasoro energies are nonnegative by induction on total weight. A vector of negative energy would be killed by positive modes by induction, making the squared norm of its corresponding translation negative. Energy zero similarly forces translation to vanish, so exactly the energy-zero subspace commutes with the corresponding Virasoro algebra.

The two commutants commute with each other. For $a\in U_e,b\in U_f$ we have $e_0 a=Da$ and $e_0 b=0$. Hence $e_0(a_j b)=-j a_{j-1}b$. Start with sufficiently large $j$, when $a_j b=0$, and descend to see $a_j b=0$ for every $j\ge0$.

For $z\in Q_3(U_e)$, skew symmetry gives $x_2 z=-z_2 x$ on $B$ since $V_1=0$, and
$$
(w(x,y),z)=-(z_2x,y),\qquad
[e_1,z_2]=(Dz)_3+3z_2=0.
$$
Thus $w^*z$ is block diagonal for the energies and has no block on $B_0$. The squared norm of the projection onto
$$
I=\bigoplus_{0<h<2}\bigwedge^2 B_h
$$
is at least $289(24-c_e)/(25-c_e)$ times $\|z\|^2$. The opposite end gives the symmetric statement. For $z'\in Q_3(U_f)$ one has $(w^*z,w^*z')=282(z,z')=0$ by opposite energies. Their endpoint blocks are disjoint, so the interior projections are orthogonal as well.

Writing $m_h=\dim B_h$, both projections are injective, and
$$
\sum_{0<h<2}\binom{m_h}{2}\ \ge\ \dim Q_3(U_e)+\dim Q_3(U_f).
$$
Viewed as skew endomorphisms, their images commute with one another blockwise because the fields of $U_e$ commute with those of $U_f$. Each image also commutes with the opposite endpoint's ordinary multiplication operators. If every interior eigenspace has dimension at most one, both endpoint primary spaces vanish. Their weight-two algebras are then associative by the four-linear formula for $(w(x,y),w(u,v))$ and nondegeneracy of the metric.
