from pathlib import Path
import sympy as S
Q=S.Rational
states=[(t,r) for t in range(4) for r in range(4)]
T=S.zeros(16);allA=[Q(1,4) if r==0 else 1 for t,r in states];allB=[3 if r==0 else 2 if r==2 else 1 for t,r in states]
A=S.diag(*allA); B=S.diag(*allB)
for i,(t,r) in enumerate(states):
 nxt=range(4) if r==0 else [(r+(t+1 if r%2 else 2*t-1))%4]
 for h in nxt:T[states.index(((t+1)%4,h)),i]=Q(1,len(nxt))
f=S.Matrix([Q(3,4) if r%2 else Q(3,8) for t,r in states]); g=S.Matrix([Q(-1,2) if r%2 else Q(1,2) for t,r in states])
l=(S.eye(16)-A*T.T).inv()*f
C=Q(184887,40256)
h=(S.eye(16)-T.T).gauss_jordan_solve(g+B*T.T*l-S.ones(16,1)*C)[0].subs({'tau0':0})
U=S.Matrix([244,496,244,784,832,340,544,205,352,352,352,640,400,448,688,232])/48
for i in range(16):
 assert l[i]-allA[i]*sum(T[j,i]*l[j] for j in range(16))==f[i]
 assert h[i]-sum(T[j,i]*(h[j]+allB[i]*l[j]) for j in range(16))==g[i]-C
 assert all(not T[j,i] or U[j]>=allA[i]*U[i]+allB[i] for j in range(16))
for name,M in [('slope',l),('offset',h),('upper',U)]:
 den=S.ilcm(*[v.q for v in M]);print(name,den,[int(v*den) for v in M])
print('certified',C)
p=(T-S.eye(16)).nullspace()[0]
p=p/sum(p)
m=(S.eye(16)-T*A).inv()*T*B*p
assert sum(p[1::2])==Q(35,74) and sum(p[0::2])==Q(39,74)
assert sum(m[1::2])==Q(3433,888) and sum(m[0::2])==Q(22359,5032)
