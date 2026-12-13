# SPDX-License-Identifier: Apache-2.0
"""Check a 25-vertex obstruction to reduction by at most six exposed wires.
No external packages. Run with Python 3.8+.
"""
n=24
V=set(range(n))
# A cubic graph with a marked edge. Subdivide this edge, add one external
# wire there. A subset of old vertices has boundary 3s minus 2 internal edges.
E={tuple(sorted((i,(i+1)%n))) for i in V}
E.update(tuple(sorted((i,(i+(-12,7,-7)[i%3])%n))) for i in V)
assert len(E)==36
E.remove((0,1))
adj={v:set() for v in range(25)}
for x,y in E | {(0,24),(1,24)}:
    adj[x].add(y)
    adj[y].add(x)
assert all(len(adj[v])==3 for v in V) and len(adj[24])==2

def shortest(root):
    # Shortest cycle passing through a specified vertex
    q=[(u,u,1) for u in adj[root]]
    seen=set()
    for u,first,d in q:
        if (u,first) in seen:continue
        seen.add((u,first))
        if u!=first and u in adj[root]:return d+1
        q.extend((w,first,d+1) for w in adj[u] if w!=root)
    return 1000

assert min(map(shortest,adj))==7 and shortest(24)==8
print("Girth 7, shortest cycle through output 8")
I={23,21,19,17,15,13,11,7,5,1}
assert not any(x in I and y in I for x,y in E)
C=sorted(V-I)
assert len(C)==14
best=[1000]*25
for mask in range(1<<len(C)):
    S={x for j,x in enumerate(C) if mask>>j&1}
    k=len(S)
    b=3*k-2*sum(x in S and y in S for x,y in E)
    best[k]=min(best[k],b)
    # Since I is independent, increments are independent for this S.
    for db in sorted(3-2*len(adj[i]&S) for i in I):
        k+=1
        b+=db
        best[k]=min(best[k],b)
incl=[None]+[best[25-k]+1 for k in range(1,26)]
print('exclude output',best)
print('include output, count its wire',incl[1:])
assert min(best[7:19])==7 and min(incl[7:19])==8
# Also count only crossing internal edges, ignoring the external wire.
assert min(incl[7:19])-1==7
# Every binary join tree on the 25 vertices has an internal node with 7..12
# vertices, by taking a smallest node with >=7 vertices. In fact this remains
# true for starting chunks of at most six vertices.
print("No cut of at most six wires on a 7..18 vertex part.")
