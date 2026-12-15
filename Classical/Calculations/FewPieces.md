# Bounding the number of orthogonal tricritical pieces

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research argument for review. Assume the same VOA as in [Tricritical](Tricritical.md), that note's recovery and parity, and the previous arguments in [FourPeaks](../AxisMoments/FourPeaks.md) and [TwoCharges](../AxisMoments/TwoCharges.md). All uses of those project results are conditional.

**Unless the theory is Moonshine, at most three mutually orthogonal charge-$7/10$ stresses exist. Consequently 27 linearly independent commuting primary multiplications suffice to identify Moonshine.** Commutativity refers to the full multiplication matrices. Existence of this many commuting inputs has not been proved.

## The small geometry needed

Assume the theory is not Moonshine. There is no perpendicular pair of real Ising vectors. Work in overlap units $[e,f]=1024(e,f)$. We use these earlier facts.

1. Every two distinct Ising vectors have overlap at least four by the [pair table](../WeightTwo/double-top/Local.md). The sign determines its real Ising vector by the trace argument of FourPeaks. If two such signs commute and are distinct, the two vectors have overlap 32. They belong to a unique triple of Ising vectors with pairwise overlap 32 whose signs form the three nonidentity elements of a Klein four group. Uniqueness refers to the triple with this sign relation.
2. Through each center $e$ there are at most three such triples. They correspond to peak lines of the quartic in FourPeaks. If $\{e,u,v\}$ and $\{e,w,z\}$ are different triples, the four cross overlaps between $\{u,v\}$ and $\{w,z\}$ are all four. Indeed the other rows of [the angle table](../AxisMoments/BabyMoments.md) already force Moonshine by FourPeaks.
3. Every stress $p$ of charge $7/10$ is attached to a triple $P=\{e,u,v\}$ centered at $e$, with
$$
             p=\frac{4u+4v-e}{5},\qquad \tau_p=\tau_e.
$$
Here $\tau_p$ is the minimal-model parity. This is the sum of the two extra Ising vectors in FourPeaks solved for $p$, using [Tricritical](Tricritical.md). In particular knowing the center and the triple determines $p$.

## Why moving the center cannot increase the count

Take a family of mutually orthogonal charge-$7/10$ stresses. Their Virasoro actions commute, so the parity signs commute. With three independent signs [the binary argument](../Notes/Three-involutions.md) gives Moonshine. Thus either there is just one center, in which case the bound follows from fact 2, or all centers belong to a single triple $T$ from fact 1.

At most one family member uses $T$ as its attached triple. Indeed two different choices of center would yield $a-e,a-f$ for $a=4(e+f+g)/5$ with $T=\{e,f,g\}$. Their inner product is $3/5-1/4-1/4+1/32>0$.

Two members using triples other than $T$ cannot have distinct centers. Suppose their triples are $\{e,u,v\}$ and $\{f,w,z\}$ with $e,f\in T$ distinct. Fact 2 at $e$ and at $f$ gives $[u+v,f]=[w+z,e]=8$. Thus
$$
      25[p,q]=32-4\cdot8-4\cdot8+16[u+v,w+z]\ \ge\ 224>0 .
$$
Each cross overlap is at least four, including any repeated vector. Hence all members outside $T$ have one common center. At that center at most two triples besides $T$ are available. Together this proves the bound three.

## Consequence for commuting operators

By [CommutingRank](CommutingRank.md), 27 independent commuting primary directions give at least 28 orthogonal nonzero pieces in the total stress. At most one has charge $1/2$. At most three have charge $7/10$ by the preceding argument. Charges $4/5,6/7$ would already identify Moonshine by TwoCharges. The next possible charge is $25/28$. The sum is therefore at least
$$
           1/2+3(7/10)+24(25/28)=841/35>24 .
$$
This is impossible. The estimate uses no assumed products among the original commuting directions.
