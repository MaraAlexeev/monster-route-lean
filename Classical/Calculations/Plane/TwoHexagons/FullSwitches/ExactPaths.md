# Two paths on all 196,884 dimensions

**One concrete choice of the bilinear signs makes the two paths equal, including the two new spaces.** Conjugating one sextet by the parity switch changes exactly 56 signs on the starting drawing. On the new spaces there is also a central minus sign. We compute it below. Scalar phases alone could not have repaired the first choice of signs.

This is a construction for the indicated row moves, switches, and third-turn. The action on the two new spaces is supplied here. The older distance rules alone do not prescribe it. No Monster identification or verification of all eighteen named generators is used or claimed.

## The calculation in small pieces

Use the coordinate numbering of [OrderedMarks](../TwoMarks/OrderedMarks.md). We apply paths left to right, and compose matrices on columns. Put

    A = 1239,    T = 1256,    U = 3456,    S = 1234.

Let D be the product of the moves distinguished by (9,10,21,22) and (13,14,17,18), in this order. Both use the sextet of T. The script calls these two letters D and E. The paths are ATU and ADSD. Write τ for the third-turn to avoid confusing it with the row move T.

Use the binary space V of lattice rows modulo twice the lattice. Its forms are q(x)=x·x/16 and b(x,y)=x·y/8 modulo two. Choose an upper triangular β with diagonal q and β+βᵀ=b, in the [specified basis](exact_paths.py) of 24 shortest rows. The first 12 span the edge space B. Thus β(x,B)=0. The quotient V/B has 4,096 elements. On an orthonormal basis indexed by its elements put

    E_x |w⟩ = (−1)^β(x,w) |w+x⟩.

This is independent of the representative w. Multiplication gives E_x E_y = (−1)^β(x,y) E_(x+y). All nonidentity labels have trace zero, by translation or character cancellation. The 2²⁴ matrices are therefore an orthogonal basis for all 4,096-square real matrices.

Denote by X_x the ordinary switch b(x,r) on old difference directions, the identity on old midpoint matrices, and E_x on each of 24 new copies. Let z act as minus identity just on those copies. Thus X_x X_y = z^β(x,y) X_(x+y). A row map g acts on the old differences by the bilinear sign F_g of polarization β+g*β. It acts by the usual conjugation on midpoint matrices and by g ⊗ M_g on the new coordinates.

### Fixing the phase

For each of the six moves used here, choose F_g zero on ker(1+g). The script starts with the upper triangular primitive and subtracts a linear extension of its restriction there. Write a=(1+g)x. The new matrix is specified by only 256 terms,

    M_g = (1/16) ∑_a (−1)^[F_g(x)+β(a,x)] E_a.

The script chooses one x for each a. It checks the following relation on the 24 generators and all 256 coefficients,

    M_g E_x = (−1)^F_g(x) E_(gx) M_g.

It holds for every x by polarization. All 256 labels have q=0, making M_g symmetric. Its squared norm and the scalar commutant give M_gᵀ M_g=I. Its trace is +256, so this is an involution with its overall sign fixed.

Two commuting actions on the E-labels **and their signs** have commuting matrices here. Their products could initially differ by a scalar sign. Anticommutation would conjugate one nonzero-trace matrix to its negative. The two factors of D commute by this argument and D is an involution.

The first sign convention on T and U gives trace zero for M_U M_T. The entered signs on S give trace 256 for its matrix, also after conjugation by D. No scalar sign can make these agree.

1. Conjugate the lift of U by X_w with w=4(e₁+e₂). Its old sign changes by b(w,(1+U)x). It still fixes every fixed ray's two marks.
2. The adjusted T and U commute on the signed E-labels. The 16 terms common to their two expansions now have equal signs. Their product has trace 16 × (4,096/256)=256.
3. Give S the old sign of the path DTUD, which has exactly the correct row map. The script verifies this sign vanishes on all fixed classes. Its 256-term matrix and the matrix along DTUD implement the same action on every E-label. Both have positive trace 256, so they coincide.

**Where the correcting switch comes from.** On the three summands cycled by the turn below, the parity switch X_m with m=8e₁ is a display half-turn. Transport it by each of the five paths A, T, AT, TA, ATA. Their five labels sum modulo twice the lattice to w=4(e₁+e₂), as checked by the row formula. Therefore multiplying the five conjugates gives X_w up to z. That sign cancels in conjugation, and z itself is another display half-turn. This uses only A and T, without borrowing U or assuming a stored correcting switch.

This establishes ATU=ADSD on the full space, including the scalar phase. It chooses compatible lifts for one specific comparison. It does not say that every independent choice makes the paths agree.

## Changing one sextet

Let m=8e₁. Conjugate the lifts of the T sextet by X_m. On the old marks this changes a sign precisely when the move changes parity. On the new coordinates E_m is diagonal. D fixes the class m, so the change to D is at worst a central sign, which cancels between its two appearances.

Compare the changed left path to the unchanged right path at the **input**. The quotient on column vectors is

    A⁻¹ T⁻¹ X_m T X_m A = z^κ X_v,
    v=A(m+Tm),      κ=F_T(m)+β(Tm,m)+F_A(m+Tm).

Here row symbols in the first expression denote their full lifts. The signs in the exponent are bits. The calculation gives κ=1 and q(v)=0. In integer coordinates,

    v = (0,0,4,0,2,2,0,0,4,0,0,0,0,−2,0,−2,−2,0,−2,0,0,0,−2,−2).

This exchanges the same 56 old pairs as in positive transport, including 1–5. On each of the 24 new copies it acts by **−Eᵥ**, and the square is identity. Multiplying by the wrong central sign would be invisible on every old mark.

## Putting the third-turn in the same coordinates

Here is a phase convention for the two missing spaces that also works for any even switch. Let p=1−4e₁, let ν_d be twice a codeword d, and take d modulo complement with coordinate 1 absent. Label the quotient by hp+ν_d for h=0 or 1. In each copy j write the corresponding raw basis vector as |j,h,d⟩. The two values of h give 49,152 directions each. Keep the known third-turn on the even marked span.

For the odd difference on the row (−1)^d(1−4eⱼ), cycle that vector and the following two signed vectors in order,

    (−1)^α |j,0,d⟩,        α = β(p,ν_d)+dⱼ,
    (−1)^γ |j,1,d⟩,        γ = |d|/4.

These are real orthonormal triples. The switch X_m has signs (−,+,−) on them. The central z has signs (+,−,−). Thus the display half-turns cycle as required. For pᵢ=1−4eᵢ the old sign of X_(pᵢ) is γ+dᵢ+dⱼ. On the two signed vectors it interchanges them with the same sign, since β(pᵢ,ν_d)+α+γ=γ+dᵢ+dⱼ. Hence every such mirror reverses τ.

Write an even switch as z^κ X_v, v=ν_e+4k, with 1 absent from e and ∑k even. Put c=|e|/4+∑k/2 modulo two. Then τ z^κ X_v τ⁻¹ acts as the coordinate reversal R_e on midpoint matrices and by the following bit on old rays of quotient label (h,d),

    F(h,d) = |e∩d|/2 + k·d + h[β(ν_e,ν_d)+κ+β(p,ν_e)+∑k/2].

On the raw new coordinates its rule is

    |j,h,d⟩ ↦ (−1)^[eⱼ+c+F(h,d)] |j,h,d+he⟩.

In the actual comparison e consists of 5,6,14,16,17,19,23,24 and c=0.

**Why these formulas agree.** On the old even part the Fourier turn gives |e∩d|/2 on an octad and exchanges exactly the edge rays separated by e, as in [TriangleTurn](../TwoMarks/TriangleTurn.md). The 4k switch commutes with the turn there since it acts constantly on each octad block and fixes the edges. For the remaining triples, apply the signed cycle above. On the old odd member the resulting bit is

    γ(d)+γ(d+e)+κ+β(v,p+ν_d) = F(1,d).

On raw h=0 it is the old odd bit b(v,pⱼ+ν_d+dⱼm)=eⱼ+c+F(0,d). On raw h=1 it is

    (α+γ)(d)+(α+γ)(d+e)+κ+β(v,ν_d) = eⱼ+c+F(1,d).

The equalities use ν_d+ν_e−ν_(d+e)=4·1_(d∩e), which lies in the edge span modulo twice the lattice, and γ(d)+γ(d+e)=γ(e)+|d∩e|/2 modulo two.

Finally F has the required polarization β+R_e*β. Both forms descend modulo the edge span. On two code labels d and f the polarization gives |e∩d∩f| modulo two. On p and ν_d it gives β(ν_e,ν_d). These suffice by bilinearity. Consequently the turned new matrix intertwines the **entire** switch family with the prescribed old signs. In fact comparing the two orders on a raw vector cancels the constant c and the coordinate factor eⱼ, leaving precisely the polarization identity. The construction extends the known even calculation without assuming a full Monster action.

[Replay](exact_paths.py) · [Recorded check](exact_paths.txt). Run with Python 3.10 or later. The finite check covers the six expansions, the phase comparison, the relative switch, and all 147,456 entries of the last three summands for this v. It also multiplies the TU expansions directly and checks all 98,304 raw intertwining pairs against the 24 generators. The general even-switch formula is a paper argument.

*AI-generated by GPT-6 (variant unverified) · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
