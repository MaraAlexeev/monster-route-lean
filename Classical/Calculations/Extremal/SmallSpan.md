# Zero modes on the smaller span in weight six

*Independent calculation, 15 December 2026. Draft for review.*

Use the notation of [Recursion](../../Papers/Recursion.md) and [ThroughFive](../../Papers/ThroughFive.md). Write $x_i=x[i]$, $X=x_0$, $T=L_{-1}$. In particular $A=a_0$, $B_0=b_0$ and $C=c_0$ below. Juxtaposition inside a mode subscripted by an integer denotes the weight-two product, so $(ab)_i=(ab)[i]$.

**Claim.** On an arbitrary four-trace table, take the full weight-six Gram form (2) and divide by its radical, allowing either signature. On this quotient the prescriptions

$$
\begin{array}{ll}
 S_T=T,& R_a^T=TA+a_{-1},\\
 S_b=b_{-2},&R_a^b=b_{-2}A+[a_{-1},b_{-1}]+(ab)_{-2}
\end{array}
$$

obey $R_\omega=6S$ and $R_a^*S=S^*R_a$. Furthermore

$$
 V_6=\mathrm{im}\,S+\mathrm{span}\{x_{-1}u:x\in P,\ u\in N\},
 \qquad N=P_5.
$$

Here $V_6$ denotes the full Gram quotient and $N$ the *primary* copy in weight five. Neither the vanishing of the last family modulo $\mathrm{im}\,S$ nor positivity of the full quotient is a premise of the calculation. The argument for symmetry will use no closed cubic diagrams at weight six.

## 1. Precisely which identities are used

The [general argument](Automatic.md) now gives the extra lower identity purely by adjunction against the previous spanning map. We also record a direct transfer specific to the four-trace setting as an independent alternative.

The mixed relations $D_{a,b}(m,n)=0$ for $m\ge1,n<0$ are available through peak six by the Gram rule on **all** symbols. At smaller weights we use (A), translation and the additional identity

$$
 [A,b_{-1}]-[a_{-1},B_0]=(ab)_{-1}
 \tag{1}
$$

and its adjoint through peak five. The case of (1) on $V_4$ merits explicit mention. A finite prefix ending in grade five cannot simply commute $L_1$ through (A) with output six. Instead transfer (1) exactly as in ThroughFive §§5–6. In $a_0b_{-1}$, the only possible exceptional step is a zero mode on $N$ following an ordinary block to $N$ of cost at most one. For its skew representative $H$ and target $K\in N$ use

$$
 (10A_x-J_x)(\Pi_N H,K)=(156A_x-J_x)(H,K)-146A_x(\Pi_N H,K).
$$

This costs at most four cubic vertices before endpoint projections. The same applies with the two letters exchanged. Every other composition has cost at most $1+2+1$, and the product term at most two. The squared norm costs at most $4+4+2+2=12$ and transfers. A conformal input is numerical or a Virasoro step. All single-mode Virasoro commutators with peak at most five transfer by the same easier count, and $D(0,-s)$ through five for $s\ge2$ follows from (A) by translation, or by the preceding count with $-1$ replaced by $-s$.

In particular (1) is needed only up to output five. We never use $A$ on $V_6$.

## 2. Pairings involving a derivative

The mixed relations with a conformal input give $[L_1,x_{-1}]=2X$ and $[L_1,x_{-2}]=3x_{-1}$ through peak six. In the latter use $[L_0,x_{-1}]=x_{-1}$ below six. Also $[a_1,T]=2A$, and below six $[L_1,A]=a_1$.

It suffices to check $L_1 R_a^y=(A L_1+a_1) S_y$ for $y=T,b$. For $y=T$ the common value on $V_5$ is

$$
 TA L_1+a_{-1}L_1+T a_1+12A.
$$

For $y=b$, first cancel all terms ending in $L_1$ by (A) on $V_3$. Substitute $[a_1,b_{-2}]=[A,b_{-1}]+(ab)_{-1}$. The difference left on $V_4$ is

$$
 -2\big([A,b_{-1}]-[a_{-1},B_0]-(ab)_{-1}\big)=0.
$$

This accounts for the derivative block and both rectangular blocks.

## 3. Two product symbols

Write $M_i(x,y)=[x_i,y_{-i}]$ for $i=1,2$ on $V_4$. By the mixed differences,

$$
 M_1(x,y)=[X,Y]+(xy)_0,\qquad
 M_2(x,y)=[X,Y]+2(xy)_0+(x,y)I.
 \tag{2}
$$

The defect $Q=c_2 R_a^b-(R_a^c)^*b_{-2}$ on $V_4$ is

$$
\begin{aligned}
 Q={}&[M_2(c,b),A]+M_2(c,ab)-M_2(ac,b)\\
 &+[c_2,[a_{-1},b_{-1}]]-[[c_1,a_1],b_{-2}].
 \tag{3}
\end{aligned}
$$

Indeed $b_{-2}c_2 A-A b_{-2}c_2=b_{-2}[c_2,A]-[A,b_{-2}]c_2$. Use (A) on $V_2$ and its adjoint to absorb these lower terms into the commutators. In particular $[c_2,A]=[c_1,a_1]+(ac)_2$ here.

Let $Z$ be the second line of (3). Expand its two brackets by Jacobi. Inserting $[c_2,x_{-1}]=[c_1,X]+(cx)_1$ and $[x_1,b_{-2}]=[X,b_{-1}]+(xb)_{-1}$ gives

$$
\begin{aligned}
 Z={}&[[c_1,A],b_{-1}]-[c_1,[A,b_{-1}]]
       +[a_{-1},[c_1,B_0]]+[a_1,[C,b_{-1}]]\\
 &+M_1(ac,b)-M_1(cb,a)-M_1(c,ab)+M_1(a,cb).
\end{aligned}
$$

The first two terms equal $-[A,M_1(c,b)]$. For the other two use Jacobi, (1) and its adjoint, obtaining

$$
\begin{aligned}
 [a_{-1},[c_1,B_0]]
  &=-[M_1(c,a),B_0]+[c_1,[A,b_{-1}]]-M_1(c,ab),\\
 [a_1,[C,b_{-1}]]
  &=[C,M_1(a,b)]-[[c_1,A],b_{-1}]+M_1(ac,b).
\end{aligned}
$$

Indeed $[a_1,C]=-[c_1,A]+(ac)_1$. The repeated double brackets cancel. Hence

$$
\begin{aligned}
 Z={}&-[M_1(c,a),B_0]+[C,M_1(a,b)]\\
 &+2M_1(ac,b)-2M_1(c,ab)+M_1(a,cb)-M_1(cb,a).
\end{aligned}
$$

In (3) substitute (2). The triple brackets cancel by ordinary Jacobi. For the rest use

$$
 M_2(x,y)-2M_1(x,y)=-[X,Y]+(x,y)I,\qquad
 M_1(x,y)-M_1(y,x)=2[X,Y].
$$

The two-letter brackets cancel, leaving only $\big((c,ab)-(ac,b)\big)I=0$ by invariance.

There is no step requiring a three-field identity at an unknown grade. Jacobi here is the identity of associative composition of known linear maps. In $Z$ the three indices are $(2,-1,-1)$ or $(1,1,-2)$, in any order, acting on $V_4$. All peaks are at most six, and the first substitutions on those peaks are mixed. After the substitutions every word containing a zero mode has peak at most five.

An [independent exact check](check_words.py) expands the three original scalar differences into free words and row-reduces against the span of the allowed adjacent identities, with at most one extra mode to the left or right. It asserts that no word has a zero mode on weight six. Each difference reduces to zero. Omitting the top instance of (1) and its adjoint for nonconformal inputs leaves the product and cross differences outside that particular row span. This last observation concerns the limited word calculation only.

## 4. Removing the other symbol families

We justify translation at the new grade before using it. For $k=-1,-2$ use $E_x(k,i)$ and $H(i,j)$ as in Recursion §5.2, with letters $c,b$. For $t>0$ one has $E_c(k,t)=0$ whenever the peak is at most six. For $k=-1$ this follows from $D_{c,\omega}(t,-1)$ and the grading below six. For $k=-2$ use $D_{c,\omega}(t,-2)$ and the previous $k=-1$ formula, with $[c_0,T]=c_{-1}$ below six when $t=1$.

First let $k=-1$, induct on $s\ge1$, and apply (5) of Recursion to $D_{c,b}(t,-s)$ on $V_{5-s}$. Its left side vanishes since both copies of $D$ are mixed through peak six. In $U_{-1}$ the first defect $D(t-1,-s)$ has peak at most five, the second $D(t,-s-1)$ is mixed through peak six. The product error has output $6-t\le5$. Thus $H(t,-s)=H(t-1,1-s)$ there. The right hand side vanishes by induction and the previous lower identities. At $t=1$ the zero-index error for $c$ acts with output at most five. At $s=1$ the zero-index error for $b$ likewise has output at most five. Consequently

$$
 c_t E_b(-1,-s)v=0\qquad(v\in V_{5-s},\ t>0),
$$

since the error acting after $c_t$ has lower output. The images of all adjoint raising maps span the full Gram quotient by construction, proving $[T,b_{-s}]=(s-1)b_{-s-1}$ into weight six.

In particular $[T,b_{-1}]=0$, which also gives $R_\omega=6S$. The terms with $b_{-m}$, $m\ge3$, now belong to $\mathrm{im}\,S$ by induction on $m$, starting with $b_{-2}$. So do $b_{-1}TV_4$.

Next take $k=-2$, $s=1$ on $V_3$. The same argument gives $H(t,-1)=H(t-1,0)=0$. In $U_{-2}$ the first two defects $D(t-2,-1),D(t-1,-2)$ have peak at most five, including $D(-1,-1)$ and $D(0,-2)$ at $t=1$, both instances of (A) by interchange. The last defect $D(t,-3)$ is mixed through peak six. All zero-index errors on the right have output at most five. We obtain

$$
 [L_{-2},b_{-1}]=-b_{-3}\quad\text{on }V_3.
$$

Thus $b_{-1}L_{-2}V_3$ is also in the smaller span. The Virasoro descendants of weight five are $TV_4+L_{-2}V_3$, since every higher negative generator is a bracket of the first two. The only remaining symbols are $x_{-1}u$ with $x\in P$ and $u\in N$, as claimed.

## 5. What a restricted calculation must also prove

The [full comparison](../../Papers/ThroughSix.md) now verifies these requirements. This section explains why the smaller matrix alone would not suffice.

Let $W:P\otimes N\to V_6$ be the remaining map. Set $G=S^*S$, $C'=S^*W$, $K=W^*W$ using the possibly indefinite quotient form in the middle. The joint map $(S,W)$ is surjective by §4. Full positivity and surjectivity of $S$ together are equivalent to

$$
 G\succeq0,\qquad \mathrm{im}\,C'\subseteq\mathrm{im}\,G,\qquad
 K=(C')^*G^\dagger C',
$$

with $G^\dagger$ the Moore–Penrose inverse for the Euclidean domain metric. Indeed the last two conditions give $W-SG^\dagger C'$ orthogonal to both $S$ and $W$, hence zero in the full quotient. Conversely $W=SH$ gives $C'=GH$ and $K=H^*GH$. Equivalently exhibit such an $H$ and check those two equations directly.

The mixed relation on $V_5$ makes the remaining block particularly explicit. For $u,v\in N$,

$$
 (x_{-1}u,y_{-1}v)
   =(y_1u,x_1v)+(u,([x_0,y_0]+(xy)_0)v).
$$

Here the commutator uses the **full** $V_5$ operators including the two successive exceptional blocks. A comparison restricted to $G$ never tests this term. Even a vanishing leftover trace cannot give the last matrix equation without a sign proof.

As plain linear algebra, take the full form $\mathrm{diag}(1,-1)$ with smaller span the first axis. The smaller form is positive and the full form is indefinite. For the range condition take a first axis of norm one orthogonal to two further axes with Gram $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ and let the smaller span contain the first two axes. Its null vector survives in the full quotient. These examples do not represent four-trace tables. They explain the logical need for a separate verification. Similarly $R_a^*S=S^*R_a$ only implies $R_a(\ker S)\subseteq(\mathrm{im}\,S)^\perp$ until surjectivity has been shown.
