# From the actual horizontal products to the grading operator

This note fills in the first step of [the vacuum summand proof](VacuumSummand.md). All products here are restrictions of multiplication on $A=V$ in the logarithmic category over $U=V^s$. We suppress associators. See [cyclic regularity](CyclicRegularity.md) for the hypotheses on that category. In particular the tensor unit is simple and tensoring preserves epimorphisms. Even just on the concrete carriers a monic epimorphism is invertible. Its kernel is a subobject, with the inherited generalized weight decomposition and finite length, and its cokernel exists by the same argument. A bijective mode map has a mode-preserving inverse.

Take $A_j$ with $s$ acting by $e(-j/n)$, including $A_0=1$. Use the actual inclusion in $A$. These are objects because $A$ is one and the spectral projections are module maps. Equivariance factors the product on $A_i A_j$ through $A_{i+j}$. It is nonzero whenever both inputs are nonzero by the faithful state action argument of [CyclicTable, §1](CyclicTable.md#1-invertibility-from-associativity) and the tensor representing property. The support is closed under addition, hence a subgroup of the finite cyclic group. If it were proper some strictly smaller positive power of $s$ would fix every state. Thus every piece occurs.

Take $X=A_i,D=A_{-i}$. Write $e:XD\to1$ and $d:DX\to1$ for the two opposite products. Both are epic by simplicity of the unit. Associativity and the unit laws on the two alternating triples imply
$$
e\,1_X=1_Xd,\qquad d\,1_D=1_De .
$$
These identities follow after composing into $A$, where the outer inclusion is monic. They imply $e\,1_{XD}=1_{XD}e$. The proof of [OppositeTensor.mono](VOAProof/OppositeTensor.lean) cancels the epic tensor of $e$ to show $e$ monic. Thus $e$ and likewise $d$ are isomorphisms.

Here is a way to finish without any simplicity argument for the individual pieces. Set $Y=A_j$, $Z=A_{i+j}$ and use the two actual products $m:XY\to Z$ and $b:DZ\to Y$. On $DX\,Y$ and $XD\,Z$ associativity gives
$$
 b(1_Dm)=d\,1_Y,\qquad m(1_Xb)=e\,1_Z.
$$
The first identity makes $1_Dm$ monic, so $m$ is monic since tensor by $D$ is faithful (cancel with $e$). The second makes $m$ split epic. Therefore $m$ is invertible. This calculation needs no exactness on kernels.

In particular the actual powers of $H=A_1$ can be taken to be $A_k$, periodically extended. They satisfy the period hypothesis including the closing product. Commutativity applied twice gives $m M_{X,Y}=m$, so every horizontal double crossing is the identity. Summing with the projections gives $M_{H,A}=1$. Along with the canonical inclusion and projection at zero this supplies the horizontal hypotheses for the neutral lift.

The concrete adapter must identify the categorical multiplication on $V$ with its fields, exhibit the summand arrows, and check that these restricted products have the indicated composites on the actual carriers. The argument is prior to any use of regularity of $U$.

## Existing Lean proofs

Independent AI review passed the calculation above. The [ordinary eigenspaces](VOAProof/OrdinaryEigen.lean) already have inclusions, projections and the identification at zero. [AlgebraPieces](VOAProof/AlgebraPieces.lean) restricts the associativity diagram. [PhaseProduct](VOAProof/PhaseProduct.lean) already gives all product isomorphisms by cancellation when the opposite products are epic and remain so under tensoring, in a balanced category. The [new application](VOAProof/GradeHorizontal.lean) uses this proof, cancels the product after two crossings and sums over the pieces. Connecting those constructions to the very same logarithmic product is required.
