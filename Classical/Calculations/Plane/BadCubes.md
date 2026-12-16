# A transversal eliminates the exceptional cubes

*AI-generated classical proof proposal · 16 December 2026 · For independent review*

Keep the point powers, the three given star commutations, the rotation and the line comparisons in [the one-pair problem](CalculatedSign.md). Omit the pair comparison itself. We identify the 22 exceptions in [the counting argument](RowSigns.md#2-count-three-signs-at-once) geometrically. A single other line carries every one of them into a cube with no exception.

## 1. Two commuting lines

Let $M,H$ be distinct lines. Take a point $f$ on neither. Write $P_i$ and $L$ temporarily for the **even** words $P_fP_i$ and $P_fL$ respectively. The anchor of $L$ is the point $o$ for which $L=D+o$. Put $t_L=z^L$. This is $z$ conjugated by the native move for $L$, since the point pairs fix $z$. Write $v_L$ for $z$ conjugated by the inverse native move and $c_L=zt_Lv_L$.

For $a\in M$ distinct from its anchor, [the three-sign identities](RowSigns.md#2-count-three-signs-at-once) give $t_M^{P_a}=zt_M$. Indeed $P_fP_a=(P_fP_o)(P_oP_a)$ in the original notation, where $o$ is the anchor. The first factor sends $t_M$ to $v_M$ and the second sends $v_M$ to $zt_M$. The anchor sends $t_M$ to $v_M$. Each point off $M$ fixes $t_M$ in this normalization. The same rules apply to $H$.

Choose nonanchors $a\in M\setminus H$, $b\in H\setminus M$. The switches $M,H$ now commute. For $d=z^{MH}=z^{HM}$ we get
$$
d^{P_a}=t_H d,\qquad d^{P_b}=t_M d.
$$
The point switches commute, so
$$
z t_H t_M d=d^{P_aP_b}=d^{P_bP_a}=z t_M t_H d.
$$
Thus $t_M,t_H$ commute. If $o$ is the anchor of $M$, then $t_H^{P_o}$ is $t_H$ or $zt_H$, since different lines have different anchors. Hence $v_M=t_M^{P_o}$ also commutes with $t_H$. It follows that $[c_M,t_H]=1$.

## 2. The exceptional cubes are subsets of a line

Use the marked line $D=\{0,1,3,9\}$ as the line at infinity, and put $I=\{1,3,9\}$. A cube is indexed by a subset $b$ of the nine affine points, up to complement. Choose $m=|b|\le4$. The eight vertices correspond to adding arbitrary subsets of $I$ as coefficient indices. Write $P$ for the weight of the resulting 24-position codeword divided by four modulo two. A regular vertex has $P=1$.

For each direction $a\in D$ let $n_a$ count unordered pairs of $b$ whose joining line meets $D$ at $a$. Write $C$ for the number of collinear triples in $b$. Then
$$
P(b)=\binom m3+C,\qquad
P(b+i+j)=P(b)+n_i+n_j\quad(i\ne j\text{ in }I)
$$
modulo two, with plus on subsets denoting symmetric difference.

Here is a direct derivation. In the [flag rows](FromFlag.md) a single row has weight eight and a pair meets in four positions. By inclusion-exclusion only triple intersections contribute to $P$, each taken modulo two. Three affine rows meet in the three infinity positions and also their common line if collinear. Two affine rows and row $i\in I$ share two infinity positions. Their common line position occurs exactly when their direction is $0$ or $i$. One affine and two infinity rows share one infinity position and the line from the affine point to zero, giving even intersection. The three infinity rows meet in the three line positions for the lines through zero other than $D$. These counts give both formulas and a cubic coefficient of one for the three infinity bits.

The four even-parity vertices have even total $P$ by the second formula. The sum over the eight vertices is one modulo two by the cubic coefficient. Some odd vertex is therefore regular. The cube is exceptional exactly when $P(b)=0$ and $n_1,n_3,n_9$ have the same parity.

* For zero or one point these conditions hold.
* For two points they say the joining direction is zero.
* For three points the first condition forces collinearity and the second forces direction zero.
* For four points the first condition excludes a collinear triple, since there can be at most one. Each direction has three parallel lines, hence contains at least one pair and at most two. Six pairs in four directions give counts $2,2,1,1$. The three counts away from zero cannot have equal parity.

Thus the exceptions are the subsets of **one affine line in direction zero**. Their number is $1+3(2^3-1)=22$.

## 3. One other line suffices

Take $M=D$ and $H=D+1=\{1,2,4,10\}$. Normalize at any point $f$ outside both lines. On $T$ the signs of $P_fP_g$ at the nine affine points $g$ read the affine bits relative to the bit at $f$. Thus they specify a cube modulo complementation. The anchor of $H$ is 1, on $D$. On the nine affine points $t_H$ changes exactly the three bits $2,4,10$, since $z$ is negative on $T$. These three points form a transversal of the three affine lines in direction zero.

Starting with a subset of one such line, changing one bit on each line leaves a nonconstant pattern on each of the other two. Complementation cannot make either pattern constant. The new cube is therefore nonexceptional.

By §1 the negative space of $c_D$ is invariant under $t_H$. On $T$ it is supported only on exceptional cubes by [the original count](RowSigns.md#2-count-three-signs-at-once). Its image is supported only on nonexceptional cubes, forcing the space to be zero. The three-sign dimension table then gives $c_D=1$ on $E$ as well. Rotation proves this for every line. Now apply [the point law and five-letter argument](Commute.md#3-what-follows-without-identifying-a-star).
