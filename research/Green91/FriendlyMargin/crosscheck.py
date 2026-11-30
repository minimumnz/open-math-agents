"""Independent angular quadrature checks for the Gaussian probability evaluator."""
from flint import arb, acb
import certify
certify.reset_precision(150)
for bs in ['.001','.005','.125','.49','.5','.505','.95','.999']:
    b=arb(bs)
    a=((1-b)/b).sqrt()
    angle=a.atan()
    for zs in ['-.45','-.2','0','.08','.2']:
        z=arb(zs)
        def integrand(t,analytic):
            c=t.cos()
            return (-(z/c)**2).exp()
        angular=z.erfc()/2-acb.integral(integrand,0,angle).real/certify.pi
        direct,_=certify.probability(b,z)
        assert angular.is_finite() and direct.is_finite()
        assert angular.overlaps(direct),(bs,zs,angular,direct)
print('40 angular quadratures agree with the derivative integral.')
