from certify import *
from center import G
def F1(g,x):
    z=g+x
    Q=z.erfc()/2
    f=arb(2).log()-x*x+Q.log()
    d=-2*x-(-z*z).exp()/(rootpi*Q)
    return f,d

def split(l,u,out):
    val=2*arb(2).log()+2*H(ball(u))+maxbound(1-l,1-u)
    if val < arb('-0.0000003'):
        out.append(val);return
    if u-l < Fraction(1,10**13): raise ArithmeticError((l,u,val))
    m=(l+u)/2
    split(l,m,out);split(m,u,out)
def boundary():
    lo=F1(arb('.24841951'),arb('-.445183267'))[0]
    hi,der=F1(arb('.24841959'),arb('-.44518333'))
    assert lo>0 and hi+der*der/4<0
    f1low,_=F1(G.upper(),arb('-.4451833'))
    print('Critical bracket certified; lower bound for F1 at fixed alpha:',f1low)
    assert 4*f1low>arb('-0.0000003')
    delta=arb('0.000001')
    # For |alpha|<=1, |z|<=1.25; Q(z)>=erfc(1.25)/2.
    qmin=arb('1.25').erfc()/2
    c=(-arb('1.25')**2/(1-delta)).exp()/pi
    # H(b)<=b*(1-log b); sqrt(b)*(1-log b-log qmin) is increasing here.
    assert qmin > 0 and delta.log()+qmin.log() <= -1
    assert delta.sqrt()*(1-delta.log()-qmin.log()) < (1-delta)*c
    # Outside that alpha range the quadratic penalty dominates.
    assert 2*arb(2).log()+2*H(delta)-2 < 2*f1low
    out=[];split(Fraction(1,10**6),Fraction(1,1000),out)
    print('Endpoint-to-interior boxes',len(out),'largest upper',max(float(v.upper()) for v in out))
if __name__=='__main__':boundary()
