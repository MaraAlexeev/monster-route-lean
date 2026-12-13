# SPDX-License-Identifier: Apache-2.0
"""Reference multiplicities. Run in a directory containing CTblLib ctomonst.tbl
with PYTHONPATH pointing to Classical/AxisMoments. Python 3.9+, no dependencies.
"""
from local_support import P, A, U, L, D, F, chars, row_of_degree, average
from fusion_depth import read_table, fusion_matrix, tensor_depth
from molien import sym
sizes, rows, primary=read_table()
assert primary==P
M=fusion_matrix(rows,sizes,primary)
depth,powers=tensor_depth(rows,sizes,primary,M)
u,l = [[r[0] for r in rows].index(d) for d in (U,L)]
J,R,K=21296876,842609326,19360062527
pair=(1,D,J,R,F,K)
def mult(i,j,k):
    return average(row_of_degree(i),row_of_degree(j),row_of_degree(k))
def mulpairs(i,j):
    return [mult(i,j,x) for x in pair]
print("pair order",pair)
print("U L",mulpairs(U,L))
print("U U",mulpairs(U,U))
print("L L",mulpairs(L,L))
print("J P",mulpairs(J,D))
assert mulpairs(U,L)==[0,1,0,2,5,2]
assert mulpairs(U,U)==[1,2,2,9,20,13]
assert mulpairs(L,L)==[1,1,0,2,4,1]
assert mulpairs(J,D)==[0,1,1,1,0,1]
assert sum(x*x for x in M[u])==47
assert powers[5][u]==61 and powers[6][l]==167
assert average(chars[U],sym[5])==5 and average(chars[L],sym[6])==7
print("source basis size",powers[5][u],"target",powers[6][l],"symmetric",5,7)
active=[i for i in range(len(rows)) if M[u][i] and M[l][i]]
assert active==[33,34,67,72,93,108,117]
assert all(M[l][i]==1 for i in active)
active5 = [i for i in active if depth[i]==5]
print("index, depth, multiplicities relative to U, L")
for i in active: print(i+1,depth[i],M[u][i],M[l][i])
assert sum(M[u][i]**2 for i in active5)==12
assert sum(M[u][i] for i in active5)==8
print("depth five active matrix and vector dimensions",12,8)
