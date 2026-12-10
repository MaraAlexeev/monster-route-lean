# An approximate stress can be corrected

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

[First return](HairFirstReturn.md) · [Accuracy for already valid stress inputs](HairReturnAccuracy.md)

The first-return test also has an inverse estimate. In the known construction, even where three families of stresses meet, imposing return at sixteen removes **every infinitesimal ambiguity**. This gives a linear error estimate even for a vector that only approximately satisfies the stress equation.

There are three levels to this proposal. The derivative calculation at a Leech line is elementary. The statement about all solutions uses the earlier [charge-one reduction and rotation obstruction](HairRotationTest.md). Uniformity across theories also uses [finiteness of the weight-two tables](Local-algebra-next.md). A second AI reader checked the derivative argument and conditional uniformity. The computability observation below is a further proposal. Human review remains open. No physical law requiring even an approximate solution has been found.

## A polynomial formulation

In the real weight-two space put $`L_x y=xy`$. Let $`p`$ be the monic polynomial with these eight simple roots,


```math
0,\quad 1/16,\quad 1/8,\quad 1/4,\quad
         1/2,\quad 9/16,\quad 1,\quad 2 .
```


Measure the error by the Euclidean norm of the following list, using the Frobenius norm for its matrix entry.


```math
R(x)=\big(x^2-2x,\ (x,x)-1/2,\ p(L_x)\big).
```


An exact zero gives a charge-one stress returning at sixteen by self-adjointness. Conversely the proposed classification puts every such stress on a norm-four or norm-eight line. On the former line the possible absolute shortest-vector pairings are $`0,1,2,4`$. On the latter they are integers from zero through four. Together with the oscillator and twist energies these give precisely the displayed union.

One can even read the halfway matrices polynomially. At a root $`h`$ assign the value $`(-1)^{16h}`$ and interpolate on the eight roots. Apply that polynomial to $`L_x`$ at a zero. A direct use of the measured return instead of $`p`$ is treated below.

## Why the derivative is injective

Let $`e`$ be an exact returning stress on one of the lines. Write $`H=L_e`$. A velocity $`w`$ in the derivative kernel must satisfy $`Hw=w`$ by the first equation. By the last one, **every diagonal block of $`L_w`$ in the energy decomposition vanishes**. Indeed on the $`h`$ block the polynomial derivative is $`p'(h)`$ times that block, and $`p'(h)\ne0`$. The same argument works directly for the exponential since its derivative at a returning energy is $`32\pi i`$.

There are just two sorts of possible velocity.

1. A mixed oscillator pair along the chosen unit direction $`u`$ and a perpendicular vector $`d`$.
2. A combination of opposite momentum pairs of energy one. Only the norm-eight case admits them.

Evaluate a diagonal matrix entry at each shortest momentum pair $`\pm b`$. The mixed term is proportional to $`(b,u)(b,d)`$. No nonzero shortest momentum preserves the pair, so the second type contributes nothing. Vanishing for every $`b`$ forces $`d=0`$ since the shell determines quadratic forms.

It remains to detect each momentum velocity at a meeting of three families. Use standard frame coordinates in units of $`1/\sqrt8`$, with the first axis chosen. Its norm-eight representative is $`(8,0,\ldots,0)`$. A shortest velocity momentum has representative $`a=(4,\pm4,0,\ldots,0)`$ up to the position of the second entry. Choose an octad containing both positions. Take $`b`$ supported there, with entries $`\pm2`$, first entry negative and second sign opposite that of $`a`$. Complete with even minus parity. Then $`b`$ and $`a+b`$ are shortest and have the same first energy, since only the first two signs change.

The entry between their two inversion-invariant states is in a diagonal energy block. It reads only the coefficient of the velocity pair $`\pm a`$. The other possible connecting momentum $`2b+a`$ has squared length twelve. The coefficient is nonzero by the leading lattice product, since $`(a,b)=-2`$. The two opposite terms give the corresponding invariant combination by inversion. Hence vanishing of this block kills the chosen coefficient. This works for each pair. The joint derivative has zero kernel.

## Linear correction and its limitations

At a zero the smallest singular value of the derivative is strictly positive. Taylor's theorem gives a local lower bound on $`\|R(x)\|`$ by a positive constant times distance to that zero. The norm equation keeps all sufficiently good approximations in a compact ball. The exact zeros are isolated and finite, and outside their neighborhoods the error has a positive minimum on the remaining compact set. If there are no zeros, the same positive minimum argument applies on the entire ball.

Thus, subject to the stated classification, each actual candidate admits constants $`C,\epsilon>0`$ such that


```math
\|R(x)\|<\epsilon\quad\Longrightarrow\quad
 \text{there is an exact zero }e\text{ with }\|x-e\|\le C\|R(x)\|.
```


The same conclusion holds for the exponential return error on replacing the polynomial in the definition, allowing different constants. It only requires compactness away from the zeros and the same injective derivative there.

The earlier rigidity argument makes the constants uniform. Indeed its real trace-equation solutions have only finitely many orthogonal orbits. One way to see the real assertion from the complex one is to write a complex orthogonal change as $`X+iY`$. For two real cubics related by this change, $`X`$ need not itself implement the equivalence. Instead use polar decomposition. If $`g`$ takes one cubic to the other, then $`\bar g`$ does also. Hence $`g^*g=\bar g^{-1}g`$ fixes the first cubic. Its positive square root fixes that tensor by diagonalization, and remains complex orthogonal because transposition inverts $`g^*g`$. Removing the square root leaves a unitary complex orthogonal matrix, hence a real orthogonal one. Take the worst constants over the finitely many actual tables. This reasoning uses orthonormal real coordinates on the primary space with the total stress fixed.

For the polynomial version there is even a terminating search for some uniform constants, conditional on those results. In the rational trace equations (adjoining the positive square root for the normalization), restrict to tables for which **every** zero of $`R`$ has injective derivative. This includes tables without zeros. It includes every actual table under the proposed classification. The same finite-orbit argument gives a uniform pair on this possibly larger set. Test $`C=m`$, $`\epsilon=1/m`$ for successive positive integers by real quantifier elimination. The condition and desired implication, including existence of the corrected zero, are first-order over the reals. No decision about which abstract tables are realized is needed.

This is an existence and computability result. There is no usable numerical tolerance here for invalid stress inputs. It assumes the exact multiplication table. The separate explicit bound for measuring the halfway matrices assumes genuine stress inputs. Neither result proves that the minimum error is small on an arbitrary table.

## A numerical local estimate

For the exponential test there is a more explicit bound suggested by the independent reader. Let $`x=e+v`$ with $`e`$ an exact solution, $`d=\|v\|`$, and


```math
r=\max\big(\|x^2-2x\|,\ \|e^{32\pi i L_x}-I\|_{\rm op}\big).
```


Then


```math
d\le4\cdot10^{-5}\quad\Longrightarrow\quad d\le2r .
```


This is conditional on proximity, which explains why it does not supply the missing global tolerance. The norm test is still needed to select the right charge away from these neighborhoods.

Write $`P_1`$ for projection to first energy one at $`e`$, and $`D`$ for the derivative of the time-sixteen operator at $`e`$. The diagonal and off-diagonal measurements above give, even for arbitrary real $`v`$,


```math
\|P_1v\|^2\le(39+2\cdot46)
            \left(\frac{\|Dv\|_{\rm op}}{32\pi}\right)^2 .
```


For the first term, average squared momentum diagonal entries of $`L_v`$ over the shortest shell. Only the oscillator quadratic contributes. Its mixed term $`(b,u)(b,d')`$, with $`d'\perp u`$, is orthogonal in that average to the other quadratic terms by reflection in $`u^\perp`$ and the four-design identity. Its mean square is $`\|d'\|^2/39`$, and its oscillator state has norm $`\|d'\|`$. For the second term there are at most 46 normalized momentum pairs. The indicated entry reads each coefficient with modulus factor $`1/\sqrt2`$, from normalizing both inversion sums. Oscillators cannot change momentum and twisted velocities change sector. On equal-energy blocks passing from $`L_v`$ to $`Dv`$ multiplies by $`32\pi i`$.

Off this eigenspace $`|H-1|\ge7/16`$ by the eight listed energies. The stress residual therefore controls the remaining component. We use $`\|L_v\|_{\rm op}\le4\|v\|`$. Indeed the maximum of the real diagonal cubic on the unit sphere is at most four since rescaling a maximizer of height $`M`$ gives charge $`8/M^2\ge1/2`$. Apply Banach's symmetric multilinear norm theorem. The stress residual has quadratic remainder at most $`4d^2`$. Two unitary Duhamel integrations bound the exponential remainder by $`8(32\pi)^2d^2`$. Thus


```math
\|(I-P_1)v\|\le(8/7)(r+4d^2),\qquad
 \|P_1v\|\le\frac{\sqrt{131}}{32\pi}
                 (r+8(32\pi)^2d^2).
```


Taking the Euclidean norm of this pair gives $`d\le1.15r+9300d^2`$, proving the estimate. In particular sufficiently accurate simultaneous approximations in the candidate class have a correction within twice the maximum residual once the earlier conditional compactness argument puts them in this neighborhood.
