\\ Cross-check the ordinary height determinants, local saturation witnesses
\\ and the conductor-27 Manin symbols used in the finite-layer computation.

require(ok,msg)=if(!ok,error(msg));
Q=[[1199223289/1521,2448981833178421/59319],[-4724752748/729,744765573416156/19683],[-28155999540884/2480625,60738254427650307164/3906984375],[213469196742436/1896129,3120771521216801015828/2610969633]];

saturation(E,p,rows,expected)={
  my(A=matrix(4,4),l,m,G,F,v);
  for(i=1,4,
    [l,m,G,v]=rows[i];
    require(isprime(l) && l!=p && E.disc%l!=0,"bad reduction");
    F=ellinit(E[1..5],l);
    require(ellcard(F)==m && valuation(m,p)==1,"incorrect group order");
    require(ellisoncurve(F,G) && G!=[0] && ellmul(F,G,p)==[0],"incorrect generator");
    for(j=1,4,
      A[i,j]=v[j];
      require(ellmul(F,Q[j],m/p)==ellmul(F,G,v[j]),"projection mismatch")));
  require(lift(Mod(matdet(A),p))==expected,"dependent rows");
}

height(E,p,v,u)={
  my(a=ellpadicregulator(E,p,8,Q), b=ellpadicregulator(E,p,16,Q));
  my(H=ellpadicheightmatrix(E,p,16,Q)*[1,-ellpadics2(E,p,16)]~);
  require(padicprec(a,p)>v && padicprec(b,p)>v,"insufficient precision");
  require(valuation(b,p)==v && lift(b/p^v)%p==u,"unexpected regulator");
  require(a==b && matdet(H)==b,"height methods disagree");
  print("p=",p,", regulator valuation ",v,", leading unit ",u);
}

reference(p,d,M,z)={
  my(m=p^2, values=vector(p),lower=0,h=mseval(M,z,[oo,0]),w,j,t);
  for(a=1,m-1,if(a%p,
    j=((lift(Mod(a,m)^(p-1))-1)/p*(p-1))%p;
    for(k=0,d-1,
      w=kronecker(k,d);
      if(w,values[j+1]+=w*mseval(M,z,[oo,a/m+k/d])/h))));
  for(a=1,p-1,for(k=0,d-1,
    w=kronecker(k,d);
    if(w,lower+=w*mseval(M,z,[oo,a/p+k/d])/h)));
  [lower,values];
}

\\ All possible prime divisors of the full-lattice index, using the bound
\\ from check-bsd-fermat-regulator.py. Every local map lands in a line of order p.
full_saturation(E)={
  my(rows=[[2, [29, 41, 53, 89]],
    [3, [11, 29, 113, 167]],
    [5, [29, 59, 89, 179]],
    [7, [41, 79, 83, 163]],
    [11, [131, 197, 263, 461]],
    [13, [43, 97, 103, 139]],
    [17, [101, 509, 1019, 1223]],
    [19, [113, 151, 193, 227]],
    [23, [137, 827, 1103, 1931]],
    [29, [173, 347, 521, 1217]],
    [31, [557, 577, 743, 883]],
    [37, [127, 337, 367, 443]],
    [41, [491, 983, 1229, 1721]],
    [43, [157, 257, 373, 607]],
    [47, [281, 563, 1409, 1973]],
    [53, [317, 953, 1907, 2543]],
    [59, [353, 1061, 2477, 3539]],
    [61, [751, 1097, 1123, 1531]]]);
  require(apply(x->x[1],rows)==primes([2,63]),"saturation prime coverage");
  for(k=1,#rows,
    my(p=rows[k][1], A=matrix(4,4));
    for(i=1,4,
      my(l=rows[k][2][i], F, m, v, G=[0]);
      require(isprime(l) && E.disc%l && l!=p,"bad witness prime");
      F=ellinit(E[1..5],l); m=ellcard(F);
      require(valuation(m,p)==1,"projection target must have order p");
      v=vector(4,j,ellmul(F,Q[j],m/p));
      for(j=1,4,if(v[j]!=[0],G=v[j];break));
      require(G!=[0] && ellmul(F,G,p)==[0],"trivial projection");
      for(j=1,4,
        A[i,j]=if(v[j]==[0],0,elllog(F,v[j],G,p));
        require(v[j]==ellmul(F,G,A[i,j]),"incorrect discrete log")));
    require(matdet(A)%p!=0,"dependent local images"));
  print("Saturation checked for every prime below 64.");
}

class_and_descent(E,d)={
  my(D=-3*d, K=bnfinit(x^2-x+(1-D)/4,1), F, principal=Qfb(1,1,(1-D)/4), num=0, cub=0);
  require(bnfcertify(K)==1 && K.cyc==[144,18],"imaginary class group");
  for(a=1,sqrtint(abs(D)\3),forstep(b=-(a-(a-1)%2),a,2,
    my(h=b^2-D);if(h%(4*a),next);
    my(c=h/(4*a));if(c<a || (b<0 && (a==c || -b==a)) || gcd([a,b,c])!=1,next);
    F=Qfb(a,b,c);num++;if(qfbred(qfbpow(F,3))==principal,cub++)));
  require(num==2592 && cub==9,"reduced-form count");
  require(bnfcertify(bnfinit(x^3-2,1))==1,"cubic descent field");
  require(ellrank(E,0,Q)[1..3]==[4,4,0] && elltors(E)[1]==1,"two-descent");
  my(E1=ellinit([0,16*(-3*d)^3]));
  my(B=ellminimalmodel(E));
  require(B[1..5]==[0,0,1,0,(d^3-1)/4] && B.disc==-27*d^6,"minimal model");
  require(apply(p->elllocalred(E,p)[4],[3,1423,3331])==[1,4,4],"local Tamagawa numbers");
  require(apply(p->ellcard(ellinit(E[1..5],p)),[5,7])==[6,7],"torsion checks");
  require(ellglobalred(E)[3]==16 && ellglobalred(E1)[3]==48 && elltors(E1)[1]==1,"isogeny factors");
  for(i=1,4,
    my(t=[85,109,229,457][i], L=bnfinit(x^2-x+(1+3*t)/4,1), A=ellinit([0,16*t^3]));
    require(bnfcertify(L)==1 && L.cyc==if(i==1,[6,2],[12]),"rank-two class groups");
    require(ellrank(A)[1..3]==[2,2,0] && elltors(A)[1]==1,"rank-two two-descent"));
  print("Two-descent [4,4,0], quadratic class group [144,18], 9 reduced classes killed by three.");
}

main()={
  my(d=4740013,E=ellinit([0,16*d^3]),M,z,c);
  for(i=1,4,require(ellisoncurve(E,Q[i]),"invalid rational point"));
  require(ellap(E,7)==1 && ellap(E,13)==-5,"ordinary traces");
  saturation(E,7,[[41,42,[27,5],[1,1,1,1]],[79,63,[53,14],[1,6,5,5]],
    [83,84,[18,7],[1,5,2,0]],[163,189,[125,79],[1,6,2,3]]],1);
  saturation(E,13,[[43,52,[3,21],[1,8,2,6]],[97,117,[55,49],[1,5,0,2]],
    [103,117,[11,27],[1,11,6,1]],[139,117,[132,65],[1,3,8,3]]],12);
  full_saturation(E); class_and_descent(E,d);
  height(E,7,2,5); height(E,13,4,5);
  [M,z]=msfromell(ellinit([0,16]),1);
  c=2/mseval(M,z,[oo,0]);
  require(vector(27,i,c*mseval(M,z,[if(i==1,oo,-1/(i-1)),0]))==
    [2,0,6,3,3,3,0,-3,0,-1,0,-3,-3,-6,-6,-3,-3,0,-1,0,-3,0,3,3,3,6,0],"first Manin row");
  require(vector(9,i,c*mseval(M,z,[0,if(i==1,oo,1/(3*(i-1)))]))==
    [-2,-3,0,1,3,3,1,0,-3],"second Manin row");
  require(reference(7,481,M,z)==[-9,[63,108,-45,-126,-126,-45,108]],"d=481 control");
  require(reference(13,133,M,z)==[27,[81,189,189,81,-90,-72,225,-54,-531,-54,225,-72,-90]],"d=133 control");
  print("Both saturation matrices, both Manin rows and both control twists checked.");
}
iferr(main(),e,print(e);quit(1));
quit(0);
