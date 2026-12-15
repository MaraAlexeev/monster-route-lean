# A triangular commutator difference and the span in weight seven

*Independent calculation for review, 15 December 2026*

Use the notation of [Recursion](../../Papers/Recursion.md), writing $x_i=x[i]$ for physical modes. Assume the reconstruction has passed through weight $h-1\ge4$. Form the **full** Gram quotient in weight $h$, allowing any signature. Mixed $D(m,n)$ with $m>0,n<0$ hold through peak $h$, and by interchange so do those with $m\le0,n\ge0$. The peak is the largest grade of any input, intermediate state or output. No zero mode on $V_h$ has been defined.

We use all $D$ with peak at most $h-1$. To justify this from a successful finite prefix, [Automatic §1](Automatic.md) gives $D(0,-1)$ through output $h-1$, including the last grade by testing against its already surjective smaller span. Translation for zero modes is one of the lower prescriptions. Now the two inductions in Recursion §§5.2–5.3 run through output $h-1$. The mixed terms before and after $L_k$ and those in $U_k$ have peak at most the output under construction, and the second induction uses raising terms through that output.

## 1. Triangle lemma

**Claim.** For $i\le-1$, $j\le-2$ the relation $D_{a,b}(i,j)=0$ holds into weight $h$. Equivalently, by adjunction, $D_{b,a}(m,n)=0$ on $V_h$ for $m\ge2$, $n\ge1$. The excluded case $j=-1$ involves a zero mode at $h$ in the shifted bracket.

Take $k>0$ and work on $V_{h+i+j}$ with negative grades zero. Put $\sigma=i+j+k$ and

$$
 J=[[a_i,b_j],c_k],\qquad U=[[b_j,c_k],a_i],\qquad V=[[c_k,a_i],b_j].
$$

Introduce three commuting shifts of the indices, leaving the input grade fixed,

$$
 B=(-1,1,0),\qquad E=(1,0,-1),\qquad F=(0,1,-1).
$$

Apply $(1-B)(1-E)(1-F)$ to $J+U+V=0$, the Jacobi identity for operator composition. Only the original triple and its $B$ shift can have peak $h$. Before the $E,F$ shifts both first indices are negative in both triples. One shift increases one of them by one and decreases $k$ by one, so the peak is at most $h-1$. With both shifts the third index can be as small as $-1$, but the first two are still nonpositive and their sum is two greater. Again the peak is at most $h-1$.

For each cyclic ordering $(x,y,z)$ with corresponding unshifted pair sum $p$, write $H_r=[(xy)_{p+r},z_{\sigma-p-r}]$. Each row has its own $H$.

| Bracket | $p$ | First difference | Full difference |
|---|---|---|---|
| $J$ | $i+j$ | $(1-B)J=[D_{a,b}(i,j),c_k]+H_0$ | $[D_{a,b}(i,j),c_k]+H_0-2H_1+H_2$ |
| $U$ | $j+k$ | $(1-F)U=-H_0$ | $H_{-1}-2H_0+H_1$ |
| $V$ | $k+i$ | $(1-E)V=H_0$ | $H_{-2}-2H_{-1}+H_0$ |

Scalars inside an outer bracket commute. In the first row every shifted copy of $D_{a,b}$ vanishes by the peak bound. In the second row the first difference uses $D_{c,b}(k,j)$, and with the $B$ shift uses $D_{c,b}(k,j+1)$. Both are mixed. In the third row the corresponding instances are $D_{c,a}(k,i)$ and $D_{c,a}(k,i-1)$. Everything else in the first differences has peak at most $h-1$.

To evaluate the last column use

$$
 H_r-H_{r-1}=((xy)z)_\sigma+\binom{p+r}{2}\delta_{\sigma,0}(xy,z)I .
$$

In the first row $H_1-H_0$ requires the known **mixed** $D_{c,ab}(k,i+j)$ by interchange. The difference $H_2-H_1$ has lower peak. In the second row the pair of indices is $(j+k+r,i-r)$ for $-1\le r\le1$. The second is nonpositive, and its raising capacity alone is at most $-i-j-1$ since $j\le-2$. In the third row the pair is $(k+i+r,j-r)$ for $-2\le r\le0$. The second is nonpositive with raising capacity at most $-j$. If the first index also raises, the combined increase is $-\sigma\le-i-j-1$. Thus the product differences in both these rows have peak at most $h-1$.

Each second difference cancels its own product term. By invariance the central contributions are a common $\delta_{\sigma,0}(ab,c)I$ times, respectively,

$$
 i+j+1,\qquad j+k,\qquad k+i-1.
$$

They sum to $2\sigma$ and hence vanish. We obtain $[D_{a,b}(i,j),c_k]=0$ on $V_{h+i+j}$. The term $D_{a,b}(i,j)c_k$ has lower output. Consequently every $c_k$ with $k>0$ kills the image of $D_{a,b}(i,j)$. Their adjoint images span the full Gram quotient by construction. Nondegeneracy gives the claim.

The [symbolic check](triangle.py) forms the three stencils from the shifts, recovers the central coefficients symbolically, and independently inspects the peaks of all needed defects through $h=17$.

## 2. Translation up to the new grade

For $s\ge1$ put $Y_s=[T,b_{-s}]-(s-1)b_{-s-1}$. On $V_{h-s-1}$ commute $c_t$ for $t>0$ across it. The mixed identities give

$$
 [c_t,T]=(t+1)c_{t-1},\qquad
 [c_t,b_{-s}]=[c_{t-1},b_{1-s}]+(cb)_{t-s}
  +\binom t2\delta_{t,s}(c,b)I.
$$

Expand the second formula inside $[T,[c_t,b_{-s}]]$. The required translations of $c_{t-1},b_{1-s},(cb)_{t-s}$ all have peak at most $h-1$. This gives

$$
 [c_t,Y_s]=tD_{c,b}(t-1,-s)-(s-1)D_{c,b}(t,-s-1)=0.
$$

The central coefficients cancel because $t\binom{t-1}2=(s-1)\binom t2$ when $t=s+1$. The first defect has peak at most $h-1$, even at $t=1$, and the second is mixed through peak $h$. Since $Y_s c_t$ also has lower output, nondegeneracy and full spanning give $Y_s=0$. By adjunction $[L_1,b_s]=(1-s)b_{s+1}$ on $V_h$ for $s\ge1$.

## 3. One step of the spanning argument

Put $S_h=TV_{h-1}+B[-2]V_{h-2}$ and $R_q=TV_{q-1}+B[-3]V_{q-3}$.

**One-step consequence.** If $R_{h-1}=V_{h-1}$, then $S_h=V_h$.

Take $v\perp S_h$. Then $L_1v=b_2v=0$ for every $b$. By §2, $b_s v=0$ for every $s\ge2$. For any $a$ let $u=a_1v$. Again by §2, $L_1 u=0$. By $D_{b,a}(3,1)$ from §1,

$$
 b_3 u=[b_3,a_1]v=[b_2,a_2]v+(ab)_4 v=0 .
$$

Hence $u\perp R_{h-1}$, so $u=0$ by the hypothesis. Now all positive modes kill $v$, and the full Gram quotient gives $v=0$. This proves the conclusion in either signature.

At **$h=7$** the needed $D(3,1)$ is adjoint to $D(-1,-3)$ into weight seven on $V_3$. Its interchange is $D(-2,-2)$ with the letters reversed. Thus the triangle calculation covers both requested cases. If the stronger span $R_6=V_6$ has been checked in the previous construction, the weight-seven span is automatic. Together with [Automatic](Automatic.md) this settles the weight-seven reconstruction tests under that premise.

The argument outputs $S_h=V_h$, while the input for another step is $R_h=V_h$. To see the remaining issue, take $v\perp R_h$. Then $b_s v=0$ for $s\ge3$. Put $w_x=x_1v$ and $u_x=x_2v$. The triangle lemma gives $y_t w_x=0$ for $t\ge5$ and $y_t u_x=0$ for $t\ge4$ by shifting the commutator to $[y_{t-2},x_3]$ or $[y_{t-1},x_3]$. At the next indices it gives only

$$
 y_3 u_x=-x_4w_y,\qquad y_3w_x=y_2u_x-x_2u_y .
$$

These formulas do not supply the vanishing required to repeat the argument.
