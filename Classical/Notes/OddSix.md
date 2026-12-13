# A weight-six test of the hyperelliptic criterion

**Follow-up.** The [exchange-field argument](LowPowers.md) now bounds the entire odd space at weight six by the same seven dimensions.

[Overview](../AllSizes.md) · [Exact calculation](check_odd_six.py)

**13 December 2026 · Proposed classical argument for human review**

For the notation of [Hyperelliptic §§4–6](Hyperelliptic.md#6-a-collision-criterion), write $T_n=L_n\otimes I+I\otimes L_n$ and $A_n=L_n\otimes I-I\otimes L_n$. Thus $A_n=A_{(n+1)}$ in state-mode notation. The proposed relation $A^3\in E_1$ cannot be obtained from the following eight natural states alone.

* The first five are $T_{-4}A$, $T_{-3}T_{-1}A$, $T_{-2}^2A$, $T_{-2}T_{-1}^2A$, $T_{-1}^4A$.
* Next take $A_{-2}C_2$ and $T_{-1}A_{-1}C_2$.
* Finally take $A_0((C_2)_{(1)}C_2)$.

In the projection below these have rank seven. Adding $A^3=A_{-2}^2 A$ raises the rank to eight. This test leaves all other mode words in $E_1$ open.

## The projection

Project to vacuum Virasoro descendants in both factors and to diagonal primary-weight-two Virasoro descendants paired in both factors. For the latter, use the primary metric tensor $X=\sum p_i\otimes p^i$ of a pair of dual bases. These few graded pieces are nondegenerate by the Virasoro Gram matrices at $c=24$ and nondegeneracy of the primary form. The odd part in degree six has dimension eight. The vacuum contributions have bidegrees $(6,0)$ and $(4,2)$ up to exchange, of dimensions four and two. The paired primary contributions have bidegree $(4,2)$ up to exchange and dimension two. No $(3,3)$ term survives on these channels. This projection suffices to disprove a linear combination.

Use $C_2=X+\omega\otimes\omega/12$. For $M=(C_2)_{(1)}C_2$, the parts seen by $A_0$ have bidegrees $(6,0)$ and $(4,2)$ and their exchanges. Write $Q_j=\sum a_{(3-j)}a^*$ for the full weight-two dual bases, taking only the vacuum Virasoro projection. In the order $L_{-4},L_{-2}^2$ the coefficients of $Q_4$ are $(8319,2542)$. They follow by applying $L_2,L_4$, with values $(2N/3+2)\omega,6N\mathbf1$ for $N=196884$. In the order $L_{-6},L_{-4}L_{-2},L_{-3}^2,L_{-2}^3$ the coefficients of $Q_6$ are $(3492,1302,1271/2,124)$. Check with

$$
L_2Q_6=6Q_4+L_{-4}\mathbf1,\quad
L_3 Q_6=(7N/12)L_{-3}\mathbf1,\quad
L_4Q_6=(8N/6+10)\omega,\quad
L_6 Q_6=10N\mathbf1.
$$

The $(6,0)$ contribution is $Q_6\otimes\mathbf1$. The $(4,2)$ contribution is

$$
Q_4\otimes\omega/6+
 ((620L_{-2}+507L_{-1}^2)\otimes I)X .
$$

To check the last two coefficients pair the second slot with a weight-two primary $x$. The remaining vector is $\Phi(x)=\sum_{a,b}(x,a^*_{(1)}b^*)a_{(-1)} b$. The commutator formula and $\sum_{a,b}(x,a^*_{(1)}b^*) a_{(1)} b=4620x$ give $L_1\Phi(x)=6930 L_{-1}x$ and $L_2\Phi(x)=18484 x$. The coefficient matrix of these tests on $L_{-2}x,L_{-1}^2x$ is $((3,10),(20,12))$, yielding $620,507$.

The exact [calculation](check_odd_six.py) uses the Virasoro commutator to express all nine columns in ordered bases. The eighth projected column is the sum of the first seven with coefficients

$$
(2604,3813,744,2604,439,1240,1014).
$$

The ninth is independent. At weight four the analogous attempt already fails. The projection of $(C_2)_{(3)}C_2$ after subtracting $4620C_2$ contains $2542$ on each $L_{-2}^2\mathbf1$ singleton and $(N/3-4620)/12=5084$ on $\omega\otimes\omega$, exactly the ratio in $T_{-2}^2\mathbf1$.

Run `python3 -B check_odd_six.py` for the exact column check.
