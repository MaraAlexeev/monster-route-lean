# Why the Fourier matrix occurs

*AI-generated lemma for independent review · 15 December 2026*

The most complicated-looking part of [the second move](FromFlag.md) consists of 759 identical matrices of size 64. We give conditions under which **none of their entries need be specified**. The key observation is that converting sign changes to translations prescribes all ratios of entries along each row. A nonincidence relation prescribes the ratios between rows.

[The subsequent line argument](LineRigidity.md) removes the signed compatibility hypothesis up to simultaneous conjugacy. It adds line commutation and retains the fixed diagonal and specified singleton cycles.

## Precise scope

Keep the code, the Pauli action $\widehat Q$, the short labels and the ternary space of [FromFlag.md](FromFlag.md). For each flag row $e$ let $t_e=\widehat{T_e}$ be the lift of the bit flip. Let $K$ denote the group of compatible triples from [Frames.md](Frames.md). An element acts on symmetric matrices by an orthogonal coordinate map, on signed short symbols by the induced Pauli automorphism and on the tensor by the corresponding spin and coordinate maps. This is a definition using the labels, independent of triality.

Suppose a linear isometry $V$ has these properties.

1. $V^3=1$. On the singleton and tensor symbols use the cycles
$$
 (W_{d,i},\,(-1)^{P(d)}M_{d,i},\,(-1)^{d(i)}N_{d,i}).
$$
Here $d(i)$ is the bit of the **24-position** codeword.
2. For each affine point, $(p_iV)^2=1$. At the three points at infinity, $V$ commutes with $s_i$. The point and star operations here denote their actions on the full space.
3. Each $V^{-1}t_e V$ belongs to $K$.

Then the action of $V$ on every octad is exactly the signed Fourier formula. It fixes the diagonal matrices pointwise. On each pair the stated cycle is forced up to a sign on the symmetric basis vector. If in addition $V$ preserves the line
$$
 \left\langle\left(\mathbf 1\mathbf 1^{\mathsf T},\ 2\sum_{i<j}B_{ij},\ 0\right)\right\rangle ,
$$
then $V=X$ everywhere. This last condition chooses the orientation of the pair cycles.

These are conditions on a possible extension of the given cycles. In particular we assume compatibility on **signed** short labels. We do not deduce that assumption or the given cycles from incidence.

## 1. The tensor part determines the conjugates

The constructed $X$ satisfies the conditions by [the sign checks](Signs.md) and [SignLift.md](SignLift.md). For the infinity commutations, $Z_i$ has the same sign on the three entries of each singleton cycle because the infinity coefficients of $\Omega$ are zero. It is scalar on each octad and trivial on the pairs and symmetric matrices.

The action of $K$ on the tensor block is faithful. An element trivial there commutes with $\widehat Q$ there. Since $\widehat Q$ acts faithfully there, conjugation fixes every Pauli element. Thus the signed short actions are trivial, every short line is fixed and the coordinate map is scalar by the lines $u_i\pm u_j$. This fixes the symmetric matrices too.

The span of the specified cycles is invariant under every $t_e$. Therefore $V^{-1}t_e V$ and $X^{-1}t_e X$ agree on the tensor block. By faithfulness they coincide everywhere. Denote the common operation by $Y_e$. We will use only its action as given in [SignLift.md](SignLift.md). Comparing to a known solution here is a uniqueness argument. The comparison is with the explicit formulas, without using any group identification.

## 2. Why each octad is a separate block

The given cycles span a nondegenerate subspace. The orthogonal complement consists of the symmetric matrices and the pair and octad symbols. We have not assumed that $V$ respects their subdivision.

For an octad $d$, write $a_i$ for its **twelve row coefficients** and $J_E=(-1)^{|E|/2}$ for an even subset $E$ of $d$ modulo complement. The short label has translation component $d+(|E|/2)\Omega$. Thus on $D_{d,E}$ an affine $p_i$ acts by $(-1)^{a_i}J_E$ and an infinity $s_i$ by $(-1)^{a_i}$. Here $\Omega$ is the sum of precisely the nine affine rows.

Every product of two affine point operations commutes with $V$, since each individually inverts it. Together with the three infinity stars their signs distinguish $d$ modulo $\Omega$. Indeed they give the affine coefficients up to adding one to all nine and give each infinity coefficient exactly. Only one of $d,d+\Omega$ has weight eight. The symmetric and pair symbols have the trivial joint character, which occurs on no octad. This proves the required subdivision.

## 3. From signs to translations

Fix one octad $d$. Let $A=e\cap d$, and index rows and columns by the group of even subsets of $d$ modulo complement. Write $V_{EF}$ for the unknown matrix on this space. On the symbol $D_{d,E}$ the sign of $t_e$ is $(-1)^{|A|/2+|E\cap A|}$. The operation $Y_e$ adds $A$ to the index with the constant sign $(-1)^{|A|/2}$. The equality $t_e V=VY_e$ gives
$$
 V_{E,F+A}=(-1)^{|E\cap A|} V_{E,F}.
$$

The restrictions of the twelve rows span all even subsets of $d$. Indeed the orthogonal complement of the restriction of the code consists of vectors whose extension by zero belongs to the dual code. Self-duality and minimum distance eight leave just zero and $d$ itself. Hence the displayed identity holds for every even $A$.

Taking $F=0$ determines the entire row up to a factor. Write
$$
 H_{EF}=\frac{(-1)^{|E\cap F|}}8,\qquad J=\operatorname{diag}(J_E).
$$
Then $H^2=I$ by character orthogonality and $JV=DH$ with $D$ diagonal invertible. For an affine point $p_i=\pm J$ on this block. The nonincidence square gives $(JV)^2=I$, so
$$
 DH=HD^{-1}.
$$
Every entry of $H$ is nonzero. Thus $D_E D_F=1$ for every pair of indices. All diagonal entries are the same sign. Since $(JH)^3=I$ by the [eight-position Gauss sum](FromFlag.md) and $V^3=I$, the sign is positive. This proves the Fourier rule.

## 4. The remaining 852 dimensions

On the pair $ij$ write $a=A_{ij}, b=B_{ij}+C_{ij}, c=B_{ij}-C_{ij}$. An affine $p$ fixes $a$ and exchanges $b,c$. Put $\delta=(-1)^{e(i)+e(j)}$. The three operations
$$
 t_e,\quad Y_e,\quad pY_e p
$$
are diagonal in this triple, with sign lists $(1,\delta,\delta)$, $(\delta,1,\delta)$ and $(\delta,\delta,1)$ respectively. All three fix the diagonal matrices. As $p$ commutes with $t_e$ and inverts $V$, the third operation is $Vt_e V^{-1}$. Thus conjugation by $V$ cycles the three operations.

The pair characters of the code are all different and nontrivial by dual distance eight. Consequently $V$ cycles the three lines at each pair and preserves the diagonal subspace. There $p=1$, so $V^2=V^3=1$ gives the identity. On the pair write
$$
 aV=\alpha b,\qquad bV=\beta c,\qquad cV=\gamma a.
$$
The inversion relation gives $\alpha\gamma=1$ and the cube gives $\beta=1$. Each $\alpha$ is a sign. The additional line in the statement is spanned by the sum of all diagonal units and all $a+b+c$. Over $\mathbb F_3$ a transformation of order dividing three fixes a stable line pointwise. The coefficients of $b$ therefore give $\alpha=1$ at every pair.

## 5. What fails with weaker conditions?

* Conjugate $X$ by the sign change on any one off-diagonal $A_{ij}$. It commutes with the prescribed $t_e,Y_e$, the affine point operations and the infinity stars. This changes the corresponding $\alpha$ and preserves conditions 1–3. There really is an orientation choice.
* Conjugate $X$ by a nonconstant diagonal sign on just one octad. This preserves the given cycles, the local power tests, the spin actions of the conjugates, the additional line and the **unsigned** permutations on the octad. Some signed conjugate changes, because the translations act transitively. Thus it fails condition 3. Unsigned data cannot replace the signed compatibility condition.

Neither example asserts that a modified pair passes the remaining global relations with the rotation $U$. The [finite checks](forced.py) verify the separations, the signed Fourier identities and both sources of ambiguity.
