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

main()={
  my(d=4740013,E=ellinit([0,16*d^3]),M,z,c);
  for(i=1,4,require(ellisoncurve(E,Q[i]),"invalid rational point"));
  require(ellap(E,7)==1 && ellap(E,13)==-5,"ordinary traces");
  saturation(E,7,[[41,42,[27,5],[1,1,1,1]],[79,63,[53,14],[1,6,5,5]],
    [83,84,[18,7],[1,5,2,0]],[163,189,[125,79],[1,6,2,3]]],1);
  saturation(E,13,[[43,52,[3,21],[1,8,2,6]],[97,117,[55,49],[1,5,0,2]],
    [103,117,[11,27],[1,11,6,1]],[139,117,[132,65],[1,3,8,3]]],12);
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
