# How to recognize a starting configuration

Under the hypotheses of [the preliminary lemmas](Foundations.md), call $`e`$ a stress if $`e^2=2e`$. A coordinate stress has squared length $`1/2`$. The multiplication operator of any stress has spectrum in $`[0,2]`$. Orthogonal stresses annihilate one another since $`(f,L_e f)=2(e,f)=0`$ and $`L_e`$ is positive semidefinite. Thus their multiplication operators commute.

## A test using three vectors

A metric copy of $`J_3`$ exists if and only if there are a vector $`e`$ and two unit vectors $`p,q`$ satisfying
```math
\begin{aligned}
 e^2&=2e,& \|e\|^2&=1/2,\\
 ep&=p,& eq&=q,\\
 (p^2)^2&=4p^2,& (q^2)^2&=4q^2,\\
 (p^2,q^2)&=2,& \|pq\|^2&=1.
\end{aligned}
```
In $`J_3`$ take $`e=E_{11}`$, $`p=E_{12}+E_{21}`$ and $`q=E_{13}+E_{31}`$. The reverse implication is the useful one. We can write the six matrices directly from these three vectors.

## Find the other two diagonal entries

Write $`e_1=e`$, $`r=p^2/2`$, $`e_2=r-e_1`$, $`e_3=q^2/2-e_1`$. The square rule gives $`r^2=2r`$. Invariance gives $`\|r\|^2=(r,\omega)=1`$ and $`(r,e_1)=1/2`$. Consequently
```math
 (e_1,L_r e_1)=1=2\|e_1\|^2,\qquad
 (p,L_r p)=2=2\|p\|^2.
```
Both attain the upper spectral bound, so $`re_1=2e_1`$ and $`rp=2p`$. Hence $`e_2`$ is a coordinate stress perpendicular to $`e_1`$, and $`e_2p=p`$. Interchange $`p,q`$ to get the corresponding facts about $`e_3`$. The cross pairing $`(p^2,q^2)=2`$ says exactly that $`(e_2,e_3)=0`$.

The residual $`\omega-e_1-e_2-e_3`$ is a stress. Its operator and the three coordinate operators are positive and sum to $`2I`$. On $`p`$ the first two coordinates already contribute the full two, so $`e_3p=0`$ and the residual kills $`p`$. Likewise $`e_2q=0`$ and the residual kills $`q`$.

## Determine the last off-diagonal entry

Let $`z=pq`$. Multiplication by $`q`$ commutes with $`L_{e_2}`$, and multiplication by $`p`$ commutes with $`L_{e_3}`$. Thus $`e_2z=e_3z=z`$, while $`e_1z=0`$. The three different joint eigenvalue lists make $`p,q,z`$ mutually orthogonal and perpendicular to the diagonal entries.

The stresses $`h^\pm=(e_1+e_2\pm p)/2`$ have positive operators. Work on the joint subspace where $`e_3`$ has eigenvalue one and the residual has eigenvalue zero. This space contains $`q`$ and is preserved by $`L_p`$. There $`L_{e_1+e_2}=I`$, so $`-I\le L_p\le I`$. In particular **$`\|pq\|\le1`$ follows from the earlier tests**. Equality implies $`L_p^2 q=q`$. By symmetry $`L_q^2 p=p`$. In other words $`pz=q`$ and $`qz=p`$.

Finally $`h^+(q-z)=0`$. Commutation of the two multiplication operators applied to $`q`$ gives
```math
 e_1-e_2=h^+\bigl(2(e_1+e_3)-p\bigr)=(q^2-z^2)/2.
```
Thus $`z^2=2(e_2+e_3)`$. The products of all six vectors now have the ordinary symmetric matrix rules, with the required inner product. The new diagonal entries are $`e_2,e_3`$, and $`z`$ is the missing $`23`$ entry.

## The precise remaining question

Can every positive table with the four mixed traces supply a coordinate stress $`e`$ and a pair $`p,q`$ passing this test? There are three distinct issues. One needs such an $`e`$, two unit vectors of eigenvalue one with the prescribed squares and cross pairing, and a pair attaining $`\|pq\|=1`$. If there are admissible triples for the earlier conditions, compactness gives a maximum, but its value remains open.

Here is a control inside the known Griess algebra. Take $`e=E_{11}`$, $`q=S_{13}`$ in standard Golay coordinates. With $`p=S_{12}`$ the last norm is one. Replace $`p`$ by the normalized sum of the two ordinary line states in directions $`(e_1^{\mathrm{coord}}\pm e_2^{\mathrm{coord}})/\sqrt2`$, using coordinate unit vectors. The two lines multiply to zero and their squares sum to $`4(E_{11}+E_{22})`$. This replacement keeps $`p^2`$, $`ep=p`$, and all the earlier tests, yet now $`pq=0`$ by the ordinary line action. Even the two supporting diagonal stresses are unchanged. A proof has to find a compatible pair. It cannot simply use the first two vectors meeting the individual tests.
