# An alternate last step without the cycle specialization

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research draft from the independent reading of [the genus-20 synthesis](../Papers/Genus20.md), 15 December. This is an optional proposal for further checking. The main proof uses the cycle instead. Keep the hypotheses and notation of §§4–5 of that synthesis, including the three rules at high valence. The earlier calculation $c\le5$ is still used on the separate branch where $m_{19}=2$.

After the assignments, call $U$ the number of unassigned original labels, $H_i$ the number in assignments of cost above one to side $i$, and $N=36-U$. The values of $U,H_1,H_2$ are unchanged on redirecting the simple residues. A side with $n_i\ge8$ will be called large. A large side has assignment excess plus internal excess at most two by (*), hence total cost of its assignments above one at most four. A small side has $n_i\le7$, so the cost of its heavy assignments is at most $14$. Indeed each assignment costs at most $w_A=a+1-e\le2a$.

## 1. A bound on unassigned labels

At termination any two or three unassigned groups together have at most eight labels. The function is independent of their positions, and on their joint collision the stable order equals the sum of their weights. With $n\ge9$ labels that would give at most $n+3$, excluded by rule 1.

Suppose $U\ge9$. The largest two groups have total at most seven and all others have size at most two. Take one of the latter, $A$, size $a$, internal excess $e$. Each of its labels has its mate in an assigned group $B$ of excess $f\ge2$, as follows.

* No mate is inside $A$. A mate in another unassigned group would have order at least $9-2a-e-f$ against $A$, and the final order is zero. For $a=1$ this needs a partner of size at least eight whereas the largest has size at most six. For $a=2$ it requires size at least five, whereas the largest has size at most four by the triple bound.
* When $B$ was assigned, the pole of $A$ at the receiving anchor was at most $w_A$. A larger zero against $B$ would give a positive order there which cannot decrease further before assignment ends. This is impossible as $A$ is then independent of its position. Thus $9-2a-e-f\le a+1-e$, giving $f\ge8-3a\ge2$.

Consequently at least $U-7$ distinct assigned labels lie in groups of excess at least two. Neither a small group count nor a bound on the number of initial singletons is assumed.

## 2. Balance the sides

The two sides cannot both be small. That would give $U\ge22$ and at most fourteen assigned labels available for at least fifteen distinct mates.

If both $H_i$ are large, we are done. If $H_1\ge8$ alone, put every simple assignment on side two. If still small, side two must carry cost at least $18-4=14$. Thus all seven of its labels are singletons assigned at double poles. The first side carries cost four in two double poles and has internal excess zero. Together they have at most 23 labels. Thus $U\ge13$, contradicting §1. If both $H_i$ vanish, at least eighteen simple groups can be split by count.

It remains to handle $1\le H_1\le7$ and $H_2\le7$. Put all simple assignments on side one. It is large and carries an assignment above one, so has internal excess at most one. By §1 either $U\le8$ or $U-7\le H_2\le7$. Thus $N\ge22$.

If $N\ge23$, send simple groups to side two just until it reaches eight, possible since $H_1\le7$. It ends with at most fifteen labels. If $N=22$, §1 requires $H_2=7$ with all seven in groups of internal excess at least two. Hence side two initially costs at most six, since $w_A\le a-1$ for these groups. The heavy cost of side one is at most four. There are at least eight simple assignments. Sending just one to side two leaves both sides large.

## 3. Finish from the two possible residues

As in [FinalCheck](FinalCheck.md), we have at least ten simple assignments, including at least eight groups of size at most two. The mates of their labels must lie in unassigned groups.

If $A$ is one of these small groups, at the first simple assignment a mate group $B$ still unassigned has at most simple poles at both anchors. When $A$ is assigned, a zero of order two or more against $B$ would leave a zero of $B$ at the chosen anchor. That cannot persist in the final constant function. Hence $9-2a-e-f\le1$, so $f\ge3$ and $b\ge4$. Some small $A$ has $e=0$ because the two large sides permit combined excess at most four. It forces a mate group of size at least five. By the two-group bound in §1, all the required mates are now in that one group, of size at least eight. But then $a+b\ge9$, and rule 1 gives diagonal order at least $2+e+f$, again impossible.

This version is longer. Its value is that a failure of the discriminant calculation on cycles would leave a separate approach to test. It shares the earlier geometric inputs with the main argument.
