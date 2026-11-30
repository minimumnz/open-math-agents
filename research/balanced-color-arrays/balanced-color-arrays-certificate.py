"""Exact certificate for the order-nine recurrence and first asymptotic correction of A264946.

Run with Python 3 and SymPy 1.14. The optional python-flint package accelerates
rational polynomial arithmetic. No network access or sequence table is needed.
The recurrence coefficients are transcribed from the published conjecture.
"""
from sympy.polys.fields import field
import sympy as s
from math import factorial
import itertools
u,v,w,t,m,z=s.symbols('u v w t m z')
D0=1-2*t
A=1+2*t+4*t**2
D1=(1-2*t)**3-t**2*w
D2=A**3-t**2*(1+2*t)**2*w
alpha=t**2/(1-2*t)**3
beta=t**2*(1+2*t)**2/A**3
D=s.Poly(D0*D1.subs(w,v**3)*D2.subs(w,v**3),t)
p=[s.Rational(3,2),u,2*v]
for n in range(3,21): p.append((v*p[n-2]+2*p[n-3]).expand())
P=[0]*4
for n in range(20):
 c=s.Poly(sum(D.nth(j)*p[n-j]**3 for j in range(min(n,10)+1)),u,v)
 if n>=10: assert c.is_zero
 for (i,j),b in c.terms():
  if b:
   assert j%3==i%3
   P[i]+=b*t**n*w**(j//3)
def moment(i):
 ex=s.S.Zero
 for a in itertools.product(range(i+1),repeat=3):
  if sum(a)!=i: continue
  r=i%3
  base=s.rf(3*m+1,r)*factorial(i)
  for k in a:
   base/=factorial(k)*s.rf(m+1,k-i//3)
  ex+=base
 return s.factor(ex)
def hr(j):
 return s.factor(s.rf(3*m+1,3*j)/s.rf(m+1,j)**3)
def compact(i):
 f=moment(i)
 basis=[b for j in range(3) for b in [hr(j),(m+j)*hr(j)]]
 ca=s.symbols('b0:6')
 eq=s.Poly(s.together(f-s.Add(*(x*y for x,y in zip(basis,ca)))).as_numer_denom()[0],m)
 sol=s.solve(eq.all_coeffs(),ca)
 assert len(sol)==6
 vals=[0,0,0]
 for j in range(3):
  aj,bj=sol[ca[2*j]],sol[ca[2*j+1]]
  vals[0]+=aj/z**j
  vals[1]+=bj/z**j
  vals[2]-=sum((aj+bj*k)*factorial(3*k)*z**(k-j)/factorial(k)**3 for k in range(j))
 return [s.factor(a) for a in vals]
def ratgf():
 out=[0]*5
 for i,num in enumerate(P):
  # Decompose in w into a polynomial and two simple poles.
  f=num/(D0*D1*D2)
  k1=s.factor((num/(D0*(1-2*t)**3*D2)).subs(w,1/alpha))
  k2=s.factor((num/(D0*D1*A**3)).subs(w,1/beta))
  q=s.Poly(s.cancel(f-k1/(1-alpha*w)-k2/(1-beta*w)),w)
  for (j,),coeff in q.terms():
   out[0]+=coeff*moment(i).subs(m,j)*s.factorial(3*j)/s.factorial(j)**3
  a,b,c=compact(i)
  for j,ka,za in [(1,k1,alpha),(3,k2,beta)]:
   out[0]+=ka*c.subs(z,za)
   out[j]+=ka*a.subs(z,za); out[j+1]+=ka*b.subs(z,za)
 return [s.factor(x) for x in out]
K,T=field('t',s.QQ)
cv=lambda ex:K.from_expr(ex)
theta=lambda x:T*x.diff(T)
# θ_z² F = 27z/(1-27z) (θ_z F+2F/9).
const=s.Rational(2,9)
def dif(h):
 res=[theta(a) for a in h]
 for j,zz in [(1,alpha),(3,beta)]:
  z=cv(zz); g=theta(z)/z; d=27*z/(1-27*z)
  res[j]+=g*d*const*h[j+1]
  res[j+1]+=g*(h[j]+d*h[j+1])
 return res

def recurrence():
    # Coefficients of p_k(n), ascending in n, in the order k=0,...,9.
    # Source: the Kauers--Koutschan recurrence printed in OEIS A264946.
    rows = [
        [0, 0, -11105143357440, 793383256064, 18815186085888, 3702545313792, -6444045878784, -4287864940032, -1245100703232, -206804831744, -20854559232, -1258222080, -41587200, -576000],
        [0, 706595591454720, 1327753623852032, 709630360148736, -48502205315584, -235796792587840, -132516577614592, -40701787740160, -7950665448192, -1025516294272, -86799463680, -4616275200, -139104000, -1800000],
        [6364267829821440, 10127372829149184, 6351070641624832, 1249889498471872, -816155423608704, -734178328447440, -289921265517024, -71273918512800, -11761914112864, -1323660628672, -100037052576, -4840311840, -134877600, -1638000],
        [-11193749559336960, -9871655266722816, -1101295745907456, 2329025269380352, 1556023291705216, 514274434746688, 108704462138512, 16093229568112, 1764170186320, 148560894000, 9591843504, 443745360, 12668400, 162000],
        [-28781701525463040, -33796654715241984, -12185284739754368, 2360569857314112, 3956948540808064, 1818991548424144, 499540994970472, 93197152293448, 12288174818760, 1149811755976, 74724787128, 3200080920, 80875800, 909000],
        [-11606011398051840, -14337093747220224, -5636091174415360, 649209015674096, 1521759343795056, 715464339905100, 195079942319592, 35630097208056, 4555629065704, 410573000368, 25589028024, 1049075160, 25403400, 274500],
        [5779315376271360, 6690359386550016, 2298397321892016, -569404973885116, -819923758737640, -362118971182795, -95651673757276, -17043729555112, -2127929201500, -187042020462, -11349359364, -452242260, -10629900, -111375],
        [4095316541352960, 4744836034154496, 1635769270888544, -367964174331576, -539342628496060, -233083711766878, -59860540324267, -10336768457569, -1248157550679, -105976332889, -6208266369, -238895835, -5429025, -55125],
        [254585816432640, 281460872609664, 87788866452496, -24716995177820, -29649412442856, -11700155666451, -2753201918418, -433485180378, -47385043162, -3612700936, -188417286, -6399690, -127350, -1125],
        [-123551086095360, -138656174823936, -44665410884544, 12252466674864, 15602295943444, 6439949875780, 1591774346485, 264845685247, 30804698809, 2517929755, 141940191, 5255565, 114975, 1125],
    ]
    x = s.Symbol("x")
    return x, [sum(value*x**power for power,value in enumerate(row)) for row in rows]


if __name__=='__main__':
 x,ps=recurrence()
 h=list(map(cv,ratgf()))
 print('Checking the order-9 recurrence against the generating function.',flush=True)
 res=[K.zero]*5
 cols=[s.Poly(p.subs(x,x-k),x) for k,p in enumerate(ps)]
 for i in range(14):
  g=sum((cv(c.nth(i))*T**(9-k) for k,c in enumerate(cols)),K.zero)
  res=[a+g*y for a,y in zip(res,h)]
  if i<13: h=dif(h)
  print('Euler derivative',i,flush=True)
 assert res[1:]==[K.zero]*4,res[1:]
 rem=res[0]
 assert rem.denom.degree()==0 and rem.numer.degree()<=9,rem.as_expr()
 print('Exact remainder:',rem.as_expr(),flush=True)
 print('The coefficients of degree 10 and above all vanish.',flush=True)

 # Compare coefficient extraction with direct coloring enumeration at small n.
 for n in range(1,6):
  words=[w for w in itertools.product(range(3), repeat=n)
         if all(a!=b for a,b in zip(w,w[1:]))]
  by_counts={}
  for word in words:
   key=tuple(word.count(i) for i in range(3))
   by_counts[key]=by_counts.get(key,0)+1
  from collections import Counter
  totals=Counter({(0,0,0):1})
  for _ in range(3):
   updated=Counter()
   for key,ways in totals.items():
    for counts,count in by_counts.items():
     updated[tuple(a+b for a,b in zip(key,counts))]+=ways*count
   totals=updated
  extracted=sum(coeff*moment(i).subs(m,j//3)*s.factorial(3*(j//3))/s.factorial(j//3)**3
                for (i,j),coeff in s.Poly(p[n]**3,u,v).terms())
  assert extracted==totals[(n,n,n)]
  print("Direct count",n,extracted/6)
 # Analytic logarithmic prefactor W and its first derivative at the dominant singularity.
 from_gf=ratgf()
 rho=s.Rational(1,8)
 delta=1-27*alpha
 f1=s.Rational(2,9)
 W=from_gf[1]*(1+f1*delta)-from_gf[2]*(1-delta)*f1
 assert from_gf[2].subs(t,rho)==0
 assert W.subs(t,rho)==s.Rational(81,8)
 assert -rho*W.diff(t).subs(t,rho)==s.Rational(63,4)
 print("First relative asymptotic correction: -14/9.")
