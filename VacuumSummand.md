# The vacuum summand suffices

Private alternative proof of cyclic regularity. The point is to split an epimorphism **before** showing that the simple modules are invertible. No induction on the order occurs in this proof.

Let $V$ be strongly rational and holomorphic, $s$ an automorphism of order $n$, and $U=V^s$. Write juxtaposition for tensor product over $U$ and $1$ for $U$. Use [the initial inputs of the longer proof](CyclicRegularity.md#inputs-below-regularity). In particular $U$ is strongly finite. Its grading-restricted generalized modules form a finite abelian braided tensor category. Its tensor unit is simple and self-contragredient. Each tensor functor preserves epimorphisms by the representing property and surjectivity on carriers. No claim about preservation of monomorphisms is needed.

As in the [horizontal calculation](CyclicRegularity.md#proof-by-induction-on-the-order), $V$ restricts to the sum of the powers of an invertible object $h$ with $h^n=1$. All those powers centralize one another. Cancel $h$ from double braiding with $h$ to get a natural tensor automorphism $M$ of the identity satisfying $M^n=1$. Fourier projections split every object by its eigenvalues, including extensions. Call the grade with eigenvalue one neutral.

**Neutral surjections split.** For a surjection $f:Z\to W$ between neutral objects, induce to $Vf:VZ\to VW$. The free actions are local, since $V$ centralizes the two inputs and itself. Thus this is a surjection of grading-restricted generalized $V$-modules by [CKM, Theorem 3.42 and Proposition 3.48](https://arxiv.org/pdf/1705.05017#page=72). Here $V$ is an actual integral, purely even, conformal extension in the full category. It belongs to the category by its own finite graded pieces. Strong rationality of $V$ implies regularity, so take a section. Restrict to $U$, insert $W$ by the unit summand of $V$, and project to $Z$ by that same summand. Naturality gives a section of $f$. This step only needs regularity of $V$.

**Move any grade to the neutral grade.** In an occupied grade $j$ choose a simple object $x$ by finite length. Its restricted contragredient $y=x'$ is simple, since that duality is exact and involutive on grading-restricted objects. Hence $y$ also has a single grade. There is a nonzero map
$$
e:xy\longrightarrow 1 .
$$
Indeed the right unit intertwiner for $x$ is nonzero. After identifying $1'=1$, the contragredient operation gives a nonzero intertwiner with inputs $x,x'$ and target $1$, by [HLZ II, Proposition 3.46 and (3.111)](https://arxiv.org/pdf/1012.4196#page=38). These three external modules are ordinary. No rigid tensor dual or nonzero categorical dimension is asserted.

Simplicity of $1$ makes $e$ epic. Naturality and multiplicativity of $M$ force $y$ to have grade $-j$. Thus $xy$ is neutral, and the preceding paragraph splits $e$. Fix $u:1\to xy$ with $eu=1_1$.

Now let $f:Z\to W$ be a surjection in grade $j$. The surjection $yf$ is neutral. Take any section $b:yW\to yZ$. A section of $f$ is the composite
$$
W \xrightarrow{u\,1_W} xyW
  \xrightarrow{1_x b} xyZ
  \xrightarrow{e\,1_Z} Z .
$$
Indeed composing with $f$ cancels $b$ against $yf$, then $u$ against $e$. This is the whole argument. In particular $xy$ can have other summands.

Applying this to the finitely many grades splits every epimorphism. The return to regularity of $U$ is as in the [longer proof](CyclicRegularity.md). By [McRae, Proposition 2.11](https://arxiv.org/pdf/2108.01898#page=16), applicable to nonnegatively graded cofinite $U$, every cyclic weak module is grading-restricted generalized. Its simple constituents are ordinary. Thus every weak module is a sum of simple ordinary submodules.

### Checks and scope

* The proof of regularity actually works for a regular source whenever the strong finiteness and horizontal calculation hold. Holomorphicity is still used to identify the neutral simples in the module table.
* The only splitting used to obtain $u$ was in the neutral grade. There is no appeal to rigidity of the unknown fixed theory or to a nonzero composite of unnormalized evaluation and coevaluation. This distinction matters in a nonsemisimple category.
* For formalization, a partial section of the neutral projector on the original carriers suffices. In the last display precompose with $P_j(W)$. Its image after tensoring by $y$ is fixed by the neutral projector on $yW$. This gives a partial section of $P_j(W)$. Sum over $j$. To split $e$ the target projector is the identity since its target is the unit. This only uses McRae O5 with the identity automorphism, so every input there is fixed.
* The result establishes regularity on paper. The [module table](CyclicTable.md) still needs positivity, twisted samples and more information on products. The stronger estimate $xx'=1$ for a primitive grade remains useful there.

### The version checked in Lean

Independent AI review passed the argument above and suggested a simpler implementation. For any occupied grade $j$ of $W$ split its projector $P_j(W)$, taking its image $X$. Naturality gives $M_X=z1_X$ for $z=\zeta^j$. Use *any* epic pairing $e:XY\to1$. The right input $Y$ can be an arbitrary generalized module. In the concrete category, [LeanVOA's logarithmic evaluation](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/McRaeM2TensorEvaluation.lean#L90) is nonzero on every nonzero finitely generated logarithmic module over the cofinite self-dual base. Simplicity of the unit makes this map epic. Neither irreducibility of $X$ nor a grade calculation on $Y$ is required.

Write $E_W:X(YW)\to W$ for contraction by $e$. Naturality of $M$ gives
$$
 E_W(1_X M_{YW})=z^{-1} M_W E_W .
$$
Take the first $n$ powers, average and obtain $E_W(1_X P_0(YW))=P_j(W)E_W$. A partial section for $P_0$ applied to $e$ splits it, since its target is the unit. Apply the same neutral lift to $yf$ in the diagram above, now using $Y$ in place of $y$. The composite with $f$ is exactly $P_j(W)$ by the displayed identity. Sum these sections.

Lean checks the [contraction identity](VOAProof/GradeContract.lean), [splitting](VOAProof/GradeVacuum.lean) and [application to horizontal pieces](VOAProof/GradeHorizontal.lean). The last theorem starts from a commutative associative product with split horizontal pieces, the epic opposite products preserved under tensoring, completeness of the projections, evaluation, preservation of epis, the identity fixed-input lift and the stated categorical instances. It constructs both the grading operator and the sections. The [Galois argument](GaloisAxis.md) now constructs the horizontal pieces and opposite sections in Lean from the group average and one delta identity. Exhibiting the actual logarithmic category with those inputs, applying the upstream evaluation and fixed-input results, and returning to weak complements are still formal work.
