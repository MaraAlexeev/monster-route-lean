# Two lines force signed translations

*AI-generated calculation for independent review · 15 December 2026 · [Main result](LineRigidity.md)*

Use right actions and the flag basis of FromFlag.md. Set $x=V$, $y=x^{U^j}$, $p=p_{-j}$ for $1\le j\le12$, where $g^v=v^{-1}gv$. Assume the given singleton cycles, isometry, $x^3=1$, the local point relations and the infinity star commutations. Thus $x$ preserves each octad block and the combined symmetric and pair block as in [Forced.md](Forced.md) §2. The additional geometric relation is
$$
 x^{-1}py=y^{-1}px.
$$
Indeed these two words represent $L_0L_j$ and $L_jL_0$ respectively.

## The central sign compares two frames

Write $w=z^x=T_\Omega$ and $r=z^y=w^{U^j}$. Both equal the lift of the product of the four stars on the corresponding line, with an additional factor $z$. The singleton cycles give $z^{x^{-1}}=zw$ and $z^{y^{-1}}=zr$. The two frames commute, and
$$
 w^p=z^c w,\qquad r^p=z^b r,\qquad c=[-j\notin D],\quad b=[j\notin D].
$$
These follow from the star commutators by counting how many of the two points of $p$ lie on each line. Conjugate $z$ by the two expressions for $L_0L_j$ to obtain
$$
 r^{1+c} w^y=w^{1+b}r^x.
$$
Here $1+b$ and $1+c$ indicate ordinary powers. On any short symbol $v$ with $vw=v$ and $vr=-v$ this gives $v r^x=(-1)^{1+c}v w^y$. The right side is known. In fact $vU^{-j}$ is a signed singleton. Put $q=w^{U^{-j}}=z^kT_aZ_l$. Then $l(\Omega)=0$, and in the reference frame
$$
 W_{d,i}q^x=(-1)^{k+l(d+a)+a_i}W_{d+a,i}.
$$
This uses only $W_{d,i}x^{-1}=(-1)^{d_i}N_{d,i}$ and its inverse. Transport by $U^j$, retaining both Singer signs.

For clarity, now write $r=z^{k'}T_h Z_m$. For each octad $d$ put $A=d\cap h$ in the 24-position code notation, and $f=\theta(d)(h)+m(d)$. The direct binary check [line_edges.py](line_edges.py) gives the following signed rule on every tested symbol
$$
 D_{d,E} r^x=(-1)^f D_{d,E+A}\qquad\text{when}\qquad f+|E\cap A|=1\pmod2.
$$
On every pair where $r$ is negative, the two labels $B,C$ interchange with positive signs. Each of the twelve comparisons checks 23,296 octad and 256 pair entries. This check evaluates only signed binary labels and the singleton rule above. No assumption on any unknown matrix entry goes into it.

## The edge rule for the visible corners

The diagonal sign of $r$ on $D_{d,F}$ is $(-1)^{f+|F\cap A|}$. Therefore $r x=x r^x$ on the forced columns gives
$$
 V_{F,E+A}=(-1)^{|F\cap A|} V_{F,E}.
$$
Let $J_E=(-1)^{|E|/2}$, $H_{EF}=(-1)^{|E\cap F|}/8$. On this octad $JV$ is symmetric by the nonincident point relation and isometry. Thus $V_{EF}/(J_EH_{EF})$ is symmetric and constant separately on the components of the graph with edges $E\leftrightarrow E+A$ for the twelve tested masks at their negative vertices. Equivalently the raw row ratio is
$$
 V_{E+A,F}=(-1)^{|F\cap A|+|A|/2+|E\cap A|}V_{E,F}.
$$
There are 432 octads with one component, 252 with two, 36 with three, 18 with four, 12 with six and 9 with twelve. On the first 432 octads the transform is exactly $JH$ since the common scalar has cube one in the ternary field. A disconnected octad requires further relations.

Run Python with assertions enabled on line_edges.py beside fromflag.py or refer to that directory via PYTHONPATH. Its iterator edges() yields the frame number, source and target short indices, 24-bit intersection mask, and signed conjugation factor. The last number is the sign of the translation, while the column and row factors depend also on the other index as above.
