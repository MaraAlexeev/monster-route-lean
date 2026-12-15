# Getting the full Pauli subgroup from the two matrices

Work in the ternary action of [fromflag.py](fromflag.py), before any identification of the group. Let $p_i$ and $s_i$ be its signed point-pair and star operators. Take $x=X$, $y=UXU^{-1}$ and $H=\langle U,X\rangle$. The four nodes $P_0,L_0,P_1,L_{-1}$ form a path of type $A_4$. Replacing the successive nodes by adjacent transpositions suggests the word

$$
\boxed{p_1=x y x^{-1}y^{-1}x.}
$$

The proof for our matrices comes directly from [point_word.py](point_word.py). Together with [test_sign.py](test_sign.py) it uses only NumPy. Place both files beside [fromflag.py](fromflag.py) and run them with assertions enabled.

~~~sh
python3 -B test_sign.py
python3 -B point_word.py
~~~

## An exhaustive check in 8,468 probes

The six points $5,6,7,8,11,12$ miss both $L_0$ and $L_{-1}$. Form the five products $p_5p_j$ with $j=6,7,8,11,12$. These are diagonal Pauli operators. Label each coordinate by its five eigenvalues. The 32 labels give a direct sum decomposition. The script checks the following support statements.

* For $X$, all triples involving a symmetric matrix entry have trivial label. Each octad block has a single label. Each singleton and its two spin partners have the same label.
* For $U$, replace the five operators by $p_4p_{j-1}$ at the output. The labels match across the short-vector permutation and every nonzero entry of the spin matrix. The two raw spin indices $d,d+\Omega$ have the same label. The 24-dimensional tensor factor does not affect these labels.
* For the shifted labels the same check for $X$ applies. Thus $y$ preserves the original subspaces. So does $p_1$, since its translation changes only bit one and its action on the short vectors is diagonal.

Now test the equivalent identity

$$
x y x^{-1}=p_1 x^{-1} y.
$$

Here $U^{-1}$ uses the inverse signed permutation and the transposes of the orthogonal lattice and spin matrices. One test vector sums one basis vector from each of the 32 subspaces that still have unused vectors. Both sides preserve every subspace, so equality for the sum proves equality on each selected basis vector separately. The largest subspace has dimension 8,468. The run covers every basis coordinate exactly once and passes on all 196,884. The arithmetic bounds for the forward operations apply also to the transposes.

## Consequence

The boxed word gives $p_1\in H$. From $p_i^U=p_{i-1}p_{12}$ and $p_0=1$, first obtain $p_{12}=p_1^U$ and then all remaining $p_i$ by descending induction. The exact local check in [Signs.md](Signs.md) gives $s_1=(X p_3 p_9)^3$, and the Singer motion gives the other twelve stars. The commutator of $p_1$ and $s_1$ supplies the central sign. For $1\le i,j\le12$ the commutation pairing between the $p_i$ and the $s_j$ is the identity matrix over $\mathbb F_2$, and each family commutes. Their 24 images modulo the center are independent. They span the whole Pauli label space. Hence $H$ contains the complete group $Q$ of order $2^{25}$. Its action is faithful already on the spin tensor summand, since the signed translations and phases there distinguish all Pauli labels. No full presentation, simple-group recognition or classification of subgroups is used.
