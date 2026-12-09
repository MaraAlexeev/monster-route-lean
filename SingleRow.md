# The cyclic table from a single row

Private paper argument for the ordinary part of [the cyclic table](CyclicTable.md). Once positivity is available, a single holomorphic source row determines all the fusion rules and all the residues, up to the usual choice of a generator. The same argument works for composite orders. In particular it can supply both the preliminary generator table and its later split support implication, with **the same labels**.

### Precise starting point

Work on the canonical fixed algebra $U=V^g$, with $V$ good and $g$ of order $n>1$. Take a complete irredundant finite family of ordinary simple $U$-modules, vacuum $0$. Assume $U$ strongly rational with positive nonvacuum spectrum. The latter is given in the preliminary prime test and still needs proof for admissible actions. Use the actual one-point insertion representation on this family. Write $e(x)=\exp(2\pi i x)$, $T_{aa}=T_{00}t_a$ with $t_a=e(h_a)$ for lowest weight $h_a$.

* Use the three [Huang inputs](FusionMatrix.md) with the same hypotheses, now before any group structure on the labels. Strong rationality and positivity give Nice. In the row convention $N_a(b,c)$ counts channels $ab\to c$. We have $e_0N_a=e_a$ for coordinate rows, $N_a(b,0)=\delta_{b,a^*}$, and $S$ simultaneously diagonalizes the $N_a$. Here $a^*$ is the contragredient by the [vacuum calculation](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Huang/VerlindeVacuumFusion.lean#L249), so $t_{a^*}=t_a$. The [ordinary finiteness theorem](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Huang/FusionProductFiniteness.lean#L81) applies to this complete irreducible family over a strongly rational base. Its finite target hypothesis follows from [finiteTargets_of_stronglyRational_pbw](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Huang/FusionProductOrdinary.lean#L88) with precisely that completeness assumption. This matters when inferring absence of intertwiners from zero natural finrank.
* The source restricts to distinct simples $H=\{0,h,\ldots,(n-1)h\}$, with $jh$ the $e(-j/n)$ eigenspace, acting in fusion by permutations with cyclic multiplication on $H$. This **horizontal** input still needs its concrete realization. See [GaloisAxis](GaloisAxis.md) for the tensor inverses. The unit is simple, so those inverses imply simplicity. If two were isomorphic, tensoring by the inverse of one would identify a nonzero-index piece with the unit. This is impossible since only the fixed piece contains weight zero. Injecting ordinary intertwiners into maps out of the logarithmic tensor product bounds every horizontal product by the single simple obtained by translation. Nonvanishing also follows from the fusion identities below. All $t_b=1$ for $b\in H$.
* Write $v$ for the indicator row of $H$. Then $vS=s v$ for some $s\ne0$. Indeed the sum of the restricted insertion traces is the source trace, since the embedding is conformal and the decomposition has multiplicity one. The source has just one simple and hence scalar inversion. Independence uses **all** insertions, as in the [single column calculation](VOAProof/AxisModular.lean). In fact [insertion_S](VOAProof/HolomorphicInversion.lean) gives $s=1$ in every charge. This requires no separation by uninserted characters.

Here are details of the horizontal reduction. Choose the negative primitive root when splitting the Galois projections. Their images on the underlying source are the usual eigenspaces by the finite geometric sum. The fixed piece is the tensor unit. Each piece is invertible and their tensor products add indices by the [opposite section argument](GaloisAxis.md). Tensoring with one is therefore an equivalence. The pieces are simple in the logarithmic category since the unit is simple. They are ordinary by the restricted source grading, and a proper nonzero weak submodule would already contain a nonzero cyclic submodule, an object of the category by [LogPoints](VOAProof/LogPoints.lean). An ordinary intertwiner is a logarithmic one with all positive log powers zero. The universal map thus injects its space into the hom space out of the tensor product. For a horizontal input and any simple second input, that tensor product is simple. A nonzero map to a simple ordinary target identifies it with that target. Two such maps are proportional by Schur on the ordinary target. Consequently there is at most one possible output, with coefficient at most one. Existence follows from the next paragraph. This proves the permutation assertion, including the cyclic law on the source row. It uses the ordinary-to-logarithmic inclusion in just one direction.

### The calculation

The commuting $N_a$ span their own commutant. A commuting matrix is determined by its vacuum row since all rows are obtained by applying $e_0N_a$. In particular
$N_aN_b=\sum_c N_a(b,c)N_c$.
Thus these are the multiplication matrices of a commutative associative based ring. Vacuum pairing is symmetric, hence $*$ is involutive. Pairing the two associations of a triple product against the vacuum gives
$N_a(b,c)=N_a(c^*,b^*)$.
Every product is nonzero since $aa^*$ contains the unit and coefficients are nonnegative.

Set $K=TST$. The modular word $KS=ST^{-1}$ puts $K$ in the commutant. Consequently $K_{ab}=K_{b^*a^*}$ as well, and the same holds for $S$. Each $S_{0y}$ is nonzero since otherwise the whole column vanishes by the eigenvector identity. The functions
$$
d_a(y)=S_{ay}/S_{0y}
$$
are linearly independent and $d_a d_b=\sum_c N_a(b,c)d_c$. Also $S_{a0}\ne0$ by the transpose identity.

Here is the useful observation. For **any** invertible label $b$, write $b+x$ for translation. The permutation $N_b$ commutes with $K$, so $K_{b+x,b+y}=K_{xy}$. In the numerator and denominator of $d_x(b+y)$, translating the row too multiplies both $S$ entries by the same nonzero eigenvalue. Dividing the two $K$ identities therefore gives
$$
 d_x(b+y)=r_b(x)^{-1}d_x(y),\qquad
 r_b(x)=\frac{t_{b+x}}{t_b t_x}.
$$
Translate the product $d_x d_z$ and compare coefficients in the independent basis. **Every occupied output** $w$ satisfies $r_b(w)=r_b(x)r_b(z)$. This obtains the needed balancing calculation using only the modular word.

Apply this to $b=h$. Write $r=r_h$. Translation of the columns has order $n$, so every $r(x)$ is an $n$th root. To see directly that every desired $n$th root $z$ occurs, take $F=\sum_j z^j S_{\bullet,jh}$. This is nonzero by column independence. The first-row entries on $H$ are constant, as shown below. Thus at any nonzero component the translation identity gives $r(x)F_x=z F_x$ by cyclic reindexing.

The neutral labels are exactly $H$. Indeed $S_{h+y,0}=S_{y0}$ since the sum on $H$ at column zero is $s\ne0$ and translation acts there by a scalar. Thus $S_{0,jh}=S_{00}$ by transpose. The same transpose identity gives $\sum_j S_{x,jh}=s v_x$. But this sum is $S_{x0}\sum_j r(x)^{-j}$, nonzero exactly for $r(x)=1$.

Choose $x$ with $r(x)=e(1/n)$. Its horizontal translates are distinct since their twists differ by successive factors $e(1/n)$. The product $xx^*$ is neutral. Its coefficient at $jh$ is the vacuum coefficient of $((-jh)+x)x^*$, one for $j=0$ and zero otherwise. Thus $xx^*=1$. Multiplication by $x$ permutes the basis since it and its inverse have nonnegative integer matrices. Translating any label by a suitable power of $-x$ now takes it into $H$. The labels form an abelian group, and every product has exactly its group sum with coefficient one.

### Recovering the exact preliminary labels

Apply the observation again, now with arbitrary $b$. The ratio $r_b(a)$ is bilinear by multiplicativity and symmetry. Since $t_{-x}=t_x$, evaluating at $-x$ gives $r_x(x)=t_x^2$. Hence $t_{ix}=t_x^{i^2}$. As $nx\in H$, $t_x^{n^2}=1$. Translate $x$ horizontally to put $t_x=e(t/n^2)$ with $0\le t<n$. For $0\le i,j<n$ use $L(i,j)=ix+jh$. These labels are bijective by the grade and horizontal enumeration. Then
$$
 h_{L(i,j)}\equiv i^2 t/n^2+ij/n\pmod{\mathbb Z},
 \qquad nx=2t h.
$$
The second assertion follows by pairing $nx$ with $x$ and using $r_h(x)=e(1/n)$. In particular when $t=0$ the very same labels have split fusion support, even for even $n$. The converse implication from vanishing carry would be false at even order.

This gives the ordinary generator table with its required negative source eigenphase and positive mixed residue. It avoids identifying the twists of arbitrary products with categorical twists, finding the neutral labels by local induction after positivity, or assuming all the fusion rules as input. It still needs rationality, positivity, horizontal realization and the actual upstream imports. It supplies neither the generator twisted sample nor projective fields for the divisor and reflection extensions. Those remain separate obligations. The paper argument, including the Fourier simplification, passed independent AI review. Formalization is in progress.

### Checked pieces

* [RowCommutant](VOAProof/RowCommutant.lean) starts with a vacuum label, the unit and vacuum channels, a simultaneous eigenbasis and the modular word. It proves the transpose rule and the two nonvanishing statements. [RowRatio](VOAProof/RowRatio.lean) proves multiplicativity of the twist ratio on every occupied channel.
* [RowAxis](VOAProof/RowAxis.lean) identifies exactly the neutral labels and finds any prescribed cyclic phase by Fourier summation. [RowTrace](VOAProof/RowTrace.lean) proves the indicator identity for an actual conformal restriction at any charge, using every insertion and the same pinned matrix.
* [RowTranslate](VOAProof/RowTranslate.lean) obtains a permutation from the opposite channel test. [RowPrimitive](VOAProof/RowPrimitive.lean) applies this to the first twisted row and proves the quadratic twist formula. [RowLabels](VOAProof/RowLabels.lean) proves the bijection, the mixed twist formula, torsion, and the split multiplication rule when the chosen first twist is one. The argument uses commuting permutations throughout, so it never installs an assumed group law on the original labels.
* [RowHorizontal](VOAProof/RowHorizontal.lean) reduces the horizontal action to one exclusion. When the source generator multiplies a source summand, every live output must have the expected source label. The fusion identities themselves imply existence of a channel. [RowNormal](VOAProof/RowNormal.lean) chooses the horizontal translate, proves the integer type congruence and gives the preliminary generator and conditional split support rules. [RowPinned](VOAProof/RowPinned.lean) sets this up for the pinned matrix under the strengthened upstream input retaining the vacuum partner's weight.

### Separating the source pieces directly

Here is a small direct specialization of [the upstream density proof](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Huang/SchurWeylDLMProofDensity.lean). It avoids transporting a representation-theoretic multiplicity space into an actual eigenspace. Suppose the complex-linear map $f:V_a\to V_b$ intertwines all fixed modes, with $a,b$ eigenvalues of the finite turn $g$. Fix $x\in V_a$, $y=f(x)\ne0$. Write $P_a,P_b$ for the usual averages with inverse character. Here $P_1$ projects onto the fixed space. For every source mode $D=u_k$,
$$
 f(P_a D x)=f((P_1u)_k x)=(P_1u)_k y=P_b D y.
$$
It suffices to apply this linear identity simultaneously to the two values of $g$. Indeed simplicity of $V$ gives an element $d$ of the mode algebra agreeing with $g$ on $\{x,y\}$ by `exists_modeAlgebra_eq`. Encode the pair by a linear map $\phi:\mathbb C^2\to V$ with these columns. The map $d\phi$ is in the single-mode span of $\phi$ by `comp_mem_modeSpan`, applied to the Hom module with this finite-dimensional domain. Thus the identity holds there, yielding $ay=by$ and $a=b$. Neither independence of $x,y$ nor an extension of $f$ to the source is needed.

For a positive strongly rational base with the pinned fusion results, this leaves just the wrong-channel exclusion above. An irredundant row extends to a complete finite list by adjoining representatives of the other ordinary classes. Strong rationality supplies finiteness. Use a small finite index for the complement and keep the source modules literally unchanged. This avoids transporting all the phase maps through new representatives.


[SourcePhases](VOAProof/SourcePhases.lean) constructs all the actual ordinary modules in this row and proves simplicity by the single-mode spanning lemma with fixed inputs. [SourceDecomposition](VOAProof/SourceDecomposition.lean) gives the actual graded splitting, vacuum and generator. [SourceDistinct](VOAProof/SourceDistinct.lean) proves separation by two columns. [RowComplete](VOAProof/RowComplete.lean) proves the extension of the list. [RowActual](VOAProof/RowActual.lean) proves the ordinary table statement with its hypotheses displayed. The [proposed upstream specialization](QuietChecks/Pending/UseRows.lean) is awaiting verification. [SimpleOrbit](SimpleOrbit.md) discusses how to supply positivity and a twisted generator on the same branch of the proof.

[OrdinaryInduction](VOAProof/OrdinaryInduction.lean) now proves the exclusion used above from ordinary correspondence. [VacuumRows](VOAProof/VacuumRows.lean) reduces the pinned fusion input to the eigenvector theorem. See the [joint checks](QuietChecks/README.md) for the remaining hypotheses.
