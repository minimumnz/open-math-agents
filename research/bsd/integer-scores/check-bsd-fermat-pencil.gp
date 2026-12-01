\\ The genus-four double cover and its Frobenius factors at five.
f = 6*((3*x^3+1)^3-2);
if(poldisc(f) != 2^22*3^58, error("wrong discriminant"));
P = (x^2+5)^2*(x^4-2*x^2+25);
if(hyperellcharpoly(Mod(1,5)*f) != P, error("wrong hyperelliptic Frobenius polynomial"));
if(ellap(ellinit([0,16]),5) != 0, error("wrong elliptic trace"));

points(n) = {
  my(a=ffgen(ffinit(5,n,'a),'a), q=5^n, count=1);
  for(i=0,q-1,
    my(z=sum(j=0,n-1,(i\5^j%5)*a^j), value=subst(f,x,z));
    count += if(value==0,1,2*issquare(value)));
  count
};
Ns=vector(4,n,points(n));
if(Ns != [6,42,126,618],error("point count mismatch"));
print("Cover point counts over degrees 1 to 4: ", Ns);
print("Frobenius on the genus-four Jacobian: ", factor(P));

\\ Frobenius power sums from its reciprocal polynomial.
traces(Q,n) = {
  my(c=Vec(Q), k=#c-1, a=vector(n));
  for(j=1,n,a[j]=-sum(i=1,min(j-1,k),c[i+1]*a[j-i])-if(j<=k,j*c[j+1],0));
  a
};
T='T; qE=x^2+5; full=(1-25*T^2)^4*(1+10*T^2+625*T^4)^2;
A=traces(P,16); B=traces(qE,16);
if(vector(16,j,A[j]*B[j])!=traces(subst(Polrev(Vec(full)),T,x),16),error("tensor trace mismatch"));
print("L(T) over F5(t): ",factor(full));

\\ A rank-four rational specialization and a second one of rank five.
special(m,n,d,expected) = {
  my(z=subst(f,x,m/n), e=ellinit([0,16*d^3]));
  if(!issquare(z/d),error("incorrect twist"));
  my(r=ellrank(e));
  if(r[1]!=expected || r[2]!=expected || #r[4]!=expected,error("rank certificates disagree"));
  if(!vecmin(vector(#r[4],i,ellisoncurve(e,r[4][i]))),error("invalid point"));
  print("t=",m,"/",n,", d=",d,", descent interval ",r[1..2],", independent points ",#r[4]);
};
special(13,18,4740013,4);
special(-3,4,-3175206,5);
quit
