# The split matrix from fusion and the two endpoints

Private, independently reviewed shortcut to [§6](PaperProof.md). The [mixed cube](OneCube.md) gives a separate route. Here the only extensions used to determine the matrix are **the two endpoints already present**. This matters because the LeanVOA sources contain Huang's fusion eigenvector theorem. Its upstream dependency tree is large. This note is a paper argument and an audit of hypotheses, pending a local check of those imports.

## Inputs and their scope

Let $U$ be strongly rational of charge 24. Use all its inequivalent irreducible ordinary modules $W_x$, indexed by $D=\mathbb F_p^2$, with the vacuum at zero, strictly positive weights off zero, and residues $q(x)=x_1x_2$ in units of $1/p$. Suppose any nonzero intertwiner of type $(x,y;z)$ has $z=x+y$. We do **not** need to supply the dimensions of those spaces. Both coordinate axes are restrictions of strongly rational holomorphic conformal extensions, with one copy per label. Use the matrix $S$ acting on the full vector of one-point insertions and the diagonal $T_x=\zeta^{q(x)}$, where $\zeta=e^{2\pi i/p}$. The central charge shift is integral.

Here are the exact external inputs identified in [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1/VOA). The source-level links describe proof obligations for a formal import.

* Choose the analytic Zhu representation on the displayed family by the same pinned theorem as [HolomorphicInversion](VOAProof/HolomorphicInversion.lean), now with all simples. Strong rationality supplies rationality, finite cofiniteness and the Zhu semisimplicity input. Positive weights away from the vacuum give precisely pseudo-unitarity in the library's definition of **Nice**. Irreducible ordinary modules admit lowest weights here. Thus completeness for lowest-weight modules suffices. The vacuum label can also be recognized by its grade zero, using completeness, simplicity of the adjoint and preservation of energy.
* Write $(N_a)_{xy}=\dim I(W_{a+x};W_a,W_x)$ at $y=a+x$, zero elsewhere. This is the library's [famFusion](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Huang/VerlindeFusion.lean), with dimension interpreted as natural finrank. The support implication above is enough for the vanishing entries. [fusionEigenInput_holds](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Huang/GenusOneG1fSeparation.lean) gives $N_a S=S D_a$ with $D_a$ diagonal, for that very representation on a complete irredundant family of a nice VOA with identified vacuum.
* The [unit row](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Huang/VerlindeEigen.lean) is $e_0^t N_a=e_a^t$. By [vacuumFusionInput](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Huang/VerlindeVacuumFusion.lean) exactly one partner fuses to the vacuum, with coefficient one. Support forces the partner to be $-a$.
* For either axis $H$, let $r_H$ be its indicator row. We have $r_H S=r_H$. Indeed, the sum is the one-point trace on its holomorphic extension for every square-homogeneous insertion. Its slash transform is unchanged by holomorphic inversion. The columns span by [PointTests](VOAProof/PointTests.lean) and [DistinctTests](VOAProof/DistinctTests.lean). Testing only on the vacuum would not justify the row identity.

## Calculation

All $N_a$ commute by simultaneous diagonalization. The zeroth row of $N_aN_{-a}$ is $e_0^t$ by support and vacuum fusion. Commuting past $N_x$ shows that row $x$ is $e_x^t$. The two factors have just one possible entry per row and nonnegative integer entries, so all allowed entries are one. In particular

$$
S_{x+a,y}=d_a(y)S_{xy}, \qquad d_a(y)=(D_a)_{yy}.
$$

For $a\in H$, sum this over $x\in H$ at $y=0$. Both sides have the same axis sum before the multiplier, and the sum is one. Thus $d_a(0)=1$. The two axes generate, so the zeroth column is constant, necessarily $1/p$.

The following last step is due to the coordinating chat. Put $K=TST$. The group identity $TSTST=S$ gives $KS=ST^{-1}$. Thus $K$ too is diagonalized by $S$ and commutes with each translation $N_a$. Consequently $K_{xy}=K_{x-y,0}$. Reading the known zeroth column now gives

$$
S_{xy}=p^{-1}T_{x-y}/(T_xT_y)
      =p^{-1}\zeta^{-(x_1y_2+x_2y_1)} .
$$

This fixes the sign, including at two. No Galois action, general congruence theorem, symmetry or charge conjugation formula for $S$, or further holomorphic extension is required. The calculation works for split labels of any cyclic order. The vacuum fusion lemma is already imported in the dependency tree of the fusion eigenvector theorem.

## Checked steps

[Multiplicity one](VOAProof/FusionLines.lean) and [normalized inversion](VOAProof/FusionApplication.lean) are now checked with the explicit premise `HuangAt`. The [joint application](QuietChecks/EdgeFromFusion.lean) uses the same family and the two given copies to prove the quiet prime comparison.

[VacuumRows](VOAProof/VacuumRows.lean) applies both upstream vacuum theorems and checks the weight needed in the row argument. For a label $i$, the numerical formula gives multiplicity one at its chosen partner. The upper bound for that same coefficient is zero unless the partner represents the contragredient of $i$. Transport of the occupied weight along that isomorphism proves the claim on the pinned list. Thus only the exact eigenvector theorem remains in [the joint fusion application](QuietChecks/GoalFromOrdinary.lean). Its [upstream specialization](QuietChecks/UseRows.lean) has passed the combined Lean check.

## Remaining work

This removes the charge-72 cube from the main argument. The [joint proof](QuietChecks/README.md) derives the split table, support, and completeness under its ordinary hypotheses. The outstanding checks concern fixed regularity, the eigenvector application and the independent group verification. [Both ordinary inputs](QuietChecks/UseOrdinary.lean) are now proved.
