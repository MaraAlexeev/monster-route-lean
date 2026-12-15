# Independent review of the two further exclusions

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December 2026. **The strict test $B^2>108/85$ passes under the stated local hypotheses.** I reviewed [ThresholdRows](ThresholdRows.md) and its [rational computation](threshold_rows.py) taking [TriAudit](TriAudit.md), [ThresholdReview](ThresholdReview.md) and the trace and row equations of [MarkedCheck](MarkedCheck.md) as inputs. I reconstructed the certificates using the original row equations. At equality the aggregate equations have exactly one nonnegative real solution.

## Coverage and the fusion tests

The proposed bound exceeds $32/27$, so the two roots used in the reduction exist and are distinct. The expression for $B^2$ decreases strictly with the integer $n>3$ and gives $108/85$ at 13. With the earlier exclusions through ten, only 11 and 12 need contradictions. The cubic is odd, so the absolute value at one unit vector gives a lower bound for its maximum. The exact threshold on the absolute value is $\sqrt{108/85}=1.12720372395\ldots$.

Put $U=8n+4$, $Z=54(n-3)(n+4)$ and $W_a=7a-3n+2$, so $B=U/\sqrt Z$ and $z_a=W_a/\sqrt Z$. I enumerated integers from $-2n$ through $2n$ using $-U\le W_a\le U/2$, the parity of $n$, $a^2\ge1$ and existence of both Kac labels. This recovers the initializer in the script. In particular $-1$ would require the missing Kac number $j+1$. At each of these three indices the row pruning removes exactly $a=n$. One can omit the pruning entirely and apply the top-label proof of ThresholdReview. The two sets of possible sums on unequal pairs in that row are disjoint, while its squared-difference sum is positive.

For an independent fusion check I enumerated **all** pairs $1\le r<j$, $1\le s\le j$ with $|(j+1)r-js|=|j-a|$. For every ordered triple, including those with the top label, I checked whether any choice of representatives works. For the first coordinates the third entry must occur in the step-two list starting at $|r_1-r_2|+1$ and ending strictly below $\min(r_1+r_2,2j-r_1-r_2)$. For the second coordinates replace $j$ by $j+1$. I added the exception $a+b+c=j-1$ separately for each index, then required both tests. All answers agree with the script. Reflecting two labels preserves the two lists' membership conditions. Reflecting just one flips the sum parity in precisely one coordinate, so when both parities are right there is no need for a second trial.

The counts below use unordered triples with repetition **after** dropping the top label. Each arrow records the change on adding the exception for that stress.

| $n$ | Number of labels | $j=n-1$ | $j=n+1$ | Both with exceptions |
|---:|---:|---:|---:|---:|
| 11 | 8 | $52\to60$ | $59\to67$ | 46 |
| 12 | 9 | $71\to81$ | $81\to90$ | 63 |
| 13 | 10 | $93\to105$ | $108\to119$ | 84 |

## Row coordinates

Write $h_b=h_{z_b}$, $q=3n-2$, $o=84(1-n)$ and $t=b+c$. Then $W_b=7b-q$. With $R=[1]$, $M=[W_b]$ and $H=[h_b]$, the first two one-slot label moments are
$$
 [b]=(M+qR)/7,\qquad
 [b^2]=\frac{(Z(DH-8R/5)-3UM)/18+2qM+q^2R}{49}.
$$
Both are doubled for the symmetric pair rows. Subtracting the two quadratic energies gives $\sqrt Z D(h_b-h_c)=(126t+o)(z_b-z_c)$. In terms of the original $L,K,J$ in MarkedCheck, put $K'=\sqrt Z D K$ and $J'=ZD^2J$. The three averages of $(b-c)^2$ times $1,t,t^2$ are
$$
 \frac Z{49}\left(L,\frac{K'-oL}{126},
            \frac{J'-2oK'+o^2L}{126^2}\right).
$$
This confirms both the offset sign and the common factor in the code. The weights used in pruning are nonnegative. The adjacent-root polynomials are nonnegative on the discrete support, the extreme-root polynomial is nonpositive there, and zero total weight requires both higher moments to vanish. Empty rows in the final linear system involve no division.

## Separate exact certificate calculation

I reran the supplied script with assertions on. I then used rational Gauss–Jordan elimination on a different matrix, with no label shift or difference-moment transformation. Here is the construction for reproducing that check. Use the same column order, first lexicographically sorted triples then increasing labels. For each triple add one contribution for every **distinct permutation** $(a,b,c)$ to the six entries in block $a$,
$$
 (1,W_b,h_b,(W_b-W_c)^2,(h_b-h_c)^2,(W_b-W_c)(h_b-h_c)).
$$
Give column $N_a$ in that block the negative right sides of MarkedCheck (1), scaled respectively by $1,\sqrt Z,1,Z,1,\sqrt Z$. All are rational. This enumeration gives two terms when the remaining labels differ and one when they agree. The bottom six rows have entries $W_a^i$ on $N_a$ and zero on triples. Their right sides are the following vector minus $(U^i)_{i=0}^5$, removing the distinguished line,
$$
 \left(1938,0,\frac{260Z}3,-\frac{44UZ}3,
 Z^2\left(\frac{52}9+\frac{44}3 B^2\right),
 -\frac5{81}UZ^2(81B^2+32)\right).
$$
Call this system $A v=d$. The following zero-based indices specify the **positive** support $P$ of the dual coefficients.

* At 11 use $1,2,7,8,11,14,15,17,18,21,23,25,27,31,32,43$.
* At 12 use $1,2,4,5,8,9,10,11,13,14,15,16,17,19,21,22,24,25,28,29,30,31,33,36,43,57,60$.

I reduced the equations $A_i^T y=0$ for columns $i\notin P$ and $d^T y=-1$, set free variables to zero and checked all column products and the normalization exactly.

| $n$ | Shape of $A$ | Rank | Rank on columns outside $P$ | Least coefficient on $P$ |
|---:|---:|---:|---:|---:|
| 11 | $54\times54$ | 39 | 38 | $780130538481/2439850646196200$ |
| 12 | $60\times72$ | 45 | 44 | $102285239366886687/688170985936921113424$ |

The minima occur at $(7,7,7)$ and $(-6,4,8)$ respectively. Every coefficient off $P$ vanishes. In each case adjoining the normalization increases the rank by one. Thus the contradiction $0\le v^TA^Ty=-1$ holds even for real nonnegative masses and multiplicities.

## Equality and uniqueness

At 13 I substituted the eleven masses and five multiplicities printed in ThresholdRows directly into the unshifted system. They satisfy all 66 rows on 94 columns, of rank 51. Each supported triple uses occupied labels only. As checks, the six transverse label moments are
$$
 (1937,10223,69953,492383,4010993,34451663).
$$
In row $-5$ the unnormalized mass is $21812/5$ and the unnormalized $(b-c)^2$ sum is $100800$.

I also reconstructed the second certificate of the revised script in the unshifted system. Let $J$ consist of the sixteen occupied columns, numbered from zero,
$$
 45,49,52,53,61,63,71,74,75,79,83,86,88,90,91,93.
$$
I set $(A^Ty)_J=0$ and used the 35 index and target pairs in the script's function `possible()` for the other prescribed entries. The 51 conditions have rank 51. Rational reduction with free coordinates set to zero gives $d^Ty=0$. Checking all 94 products gives exactly the zeros on $J$ and 78 strictly positive entries elsewhere. The smallest is at column 46, the triple $(-5,-3,9)$, and lies strictly between $193/1000$ and $194/1000$.

For any nonnegative solution, $0=d^Ty=\sum_i v_i(A^Ty)_i$ forces $v_i=0$ off $J$. The restricted matrix $A_J$ has rank 16. Reducing $A_J v_J=d$ recovers each displayed mass and multiplicity uniquely. This conclusion concerns the aggregate data only. Tensor realization, existence of the initial stress and a sufficient unconditional lower bound for the cubic remain open.
