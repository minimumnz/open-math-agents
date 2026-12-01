\\ Reproduce the two-descent at the base v=1 of BSDFermatPolynomialTwists.
\\ Run with gp -q -f check-bsd-fermat-family.gp.
s = 11;
F = (s^3 + 243)^3 - 2*243^3;
d = F/2;
if (d != 1935424705, error("Unexpected twisting parameter"));
b = 16*d^3;
E = ellinit([0, b]);
companion = ellinit([0, -27*b]);

\\ Scale the polynomial witnesses down to the squarefree twist.
g = 18*s;
P = [36*F*(s^3 - 243)/g^2, 216*F^2/g^3];
Q = [4*s^2*F*(s^3 + 243)/g^2, 8*s^3*F^2/g^3];
x = Q[1]; y = Q[2];
R = [(x^3 - 108*b)/(9*x^2), y*(x^3 + 216*b)/(27*x^3)];
if (!ellisoncurve(E,P) || !ellisoncurve(companion,Q) || !ellisoncurve(E,R), error("Point mismatch"));

if (elltors(E)[1] != 1, error("Unexpected rational torsion"));
descent = ellrank(E, 0, [P,R]);
print("Twist ", d, " has PARI descent bounds ", descent[1..2], " and pairing rank ", descent[3]);
if (descent[1..3] != [2,2,2], error("Unexpected descent bounds"));
quit;
