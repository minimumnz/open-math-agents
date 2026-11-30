from certify import *
def interval(l,u):
    return arb(l).union(arb(u))
G = interval('0.24841950','0.24841960')
def fbox(b,z):
    return probability(b.lower(),z.upper())[0].union(probability(b.upper(),z.lower())[0])
def info(b,x):
    z=x+G
    f=fbox(b,z)
    a=((1-b)/b).sqrt()
    fa=-(-z*z).exp()*(a*z).erfc()/rootpi
    fb=(-z*z/b).exp()/(2*pi*(b*(1-b)).sqrt())
    faa=-2*z*fa+2*a/pi*(-z*z/b).exp()
    fba=-2*z/b*fb
    fbb=fb*(z*z/(b*b)-1/(2*b)+1/(2*(1-b)))
    La,Lb=fa/f,fb/f
    aa=-4+2*b*(faa/f-La*La)
    ba=2*La+2*b*(fba/f-La*Lb)
    bb=4*Lb+2*b*(fbb/f-Lb*Lb)
    assert aa<0
    return -4*x+2*b*La,bb-ba*ba/aa
def center():
    peak=[]
    for i in range(490,510):
        b=interval(ball(Fraction(i,1000)),ball(Fraction(i+1,1000)))
        L,R=arb('-0.46'),arb('-0.43')
        assert info(b,L)[0]>0 and info(b,R)[0]<0
        for j in range(-460,-430):
            x=interval(ball(Fraction(j,1000)),ball(Fraction(j+1,1000)))
            gr,curv=info(b,x)
            if not gr.contains(0):
                continue
            assert curv<4,(b,x,curv)
            peak.append(curv.upper())
    print('Central profiled half curvature upper bound',max(peak),'active boxes',len(peak))
if __name__=='__main__':center()
