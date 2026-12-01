from itertools import product
opts=[(0,0),(1,0),(-1,0),(0,1),(0,-1)]
def possible(M):
 for x in [0,1]:
    y=M[0][x]
    if y==-1:continue
    z=M[1][y]
    if z!=-1 and M[2][z]==x:return False
 return True
def score(action):return {0:2,1:1,-1:0}[action]
def dominates(P,Q):return P!=Q and all(score(x)>=score(y) for p,q in zip(P,Q) for x,y in zip(p,q))
feas=[M for M in product(opts,repeat=3) if possible(M)]
maximal=[M for M in feas if not any(dominates(P,M) for P in feas)]
reduced=sorted({min(M[i:]+M[:i] for i in range(3)) for M in maximal})
if __name__=='__main__':
 print(len(feas),len(maximal),len(reduced));print(*reduced,sep='\n')
