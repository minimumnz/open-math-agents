\\ Reproduce the finite moving-prime descent surveys with PARI/GP.
\\ Run gp -fq check-bsd-fermat-moving.gp.
field = bnfinit(y^3 - 2);

cubic(s,v) = s^3 - 9*s^2*v + 81*s*v^2 - 243*v^3;
sextic(s,v) = s^6 + 9*s^5*v + 243*s^3*v^3 + 4374*s^2*v^4 + 19683*s*v^5 + 59049*v^6;
evaluate(a,r) = a[1] + a[2]*r + a[3]*r^2;
normform(a) = a[1]^3 + 2*a[2]^3 + 4*a[3]^3 - 6*a[1]*a[2]*a[3];

cubic_table(p) = {
  my(ideals = idealprimedec(field,p), roots = polrootsmod(x^3-2,p), table = List());
  if (#roots != 3, error("cubic prime did not split"));
  for (i=1, #ideals,
    my(a = bnfisprincipal(field,ideals[i])[2]);
    if (nfeltnorm(field,a) < 0, a = -a);
    a = Vec(nfalgtobasis(field,a));
    my(matches = select(r -> evaluate(a,r)==0, roots));
    if (#matches != 1, error("unmatched cubic generator"));
    listput(table,[lift(matches[1]),a])
  );
  Vec(table)
};

sextic_table(s,v,q) = {
  my(r = Mod(s^3+243*v^3,q)/(243*v^3), e = s/(3*v*(r^2-r+1)));
  [[lift(r),     [s^2+3*s*v-27*v^2, -3*s*v,         3*s*v+27*v^2]],
   [lift(r*e),   [s^2+3*s*v+27*v^2,  6*s*v+27*v^2, 3*s*v]],
   [lift(r*e^2), [s^2+3*s*v+27*v^2, -3*s*v+27*v^2, -6*s*v]]]
};

verify_table(T,p) = {
  if (!isprime(p) || #Set(vector(3,i,T[i][1])) != 3, error("invalid prime or roots"));
  for (i=1,3,
    my(r=T[i][1], a=T[i][2]);
    if ((r^3-2)%p || evaluate(a,r)%p || normform(a)!=p, error("invalid descent table"))
  )
};

passes(ps,tables,picks,unit,d) = {
  my(g = prod(i=1,2,if(picks[i],ps[i],1)));
  for (i=1,2,
    my(p=ps[i], T=tables[i], selected=picks[i]);
    for (j=1,3,
      if (selected==j,next);
      my(r=T[j][1], value=(r-1)^unit);
      for (k=1,2, if(picks[k],value *= evaluate(tables[k][picks[k]][2],r)));
      value *= if(selected,2*(d/g)*(r-T[selected][1]),g);
      if (kronecker(value,p)==-1, return(0))
    )
  );
  1
};

count_labels(s,v,corev,p,q) = {
  my(d=corev*p*q, ps=[p,q], tables=[cubic_table(p),sextic_table(s,v,q)]);
  if (!issquarefree(corev) || gcd(corev,p*q)!=1 || p==q || d%12!=1 || (s^3+243*v^3)^3-2*243^3*v^9!=2*p*q,
    error("incorrect normalization"));
  for(i=1,2,verify_table(tables[i],ps[i]));
  my(rows=0,labels=0);
  for (i=0,3,for (j=0,3,
    my(n=passes(ps,tables,[i,j],0,d)+passes(ps,tables,[i,j],1,d));
    rows+=n; labels+=(n>0)
  ));
  [rows,labels]
};

noncube_core(u) = {
  my(factors=factor(u)[,1]);
  for (i=1,#factors,
    my(l=factors[i]);
    if (!isprime(l) || l%3!=1 || Mod(2,l)^((l-1)/3)==1, return(0))
  );
  1
};

survey(shift,step,needed) = {
  my(found=0, histogram=Map());
  forstep (v=1,2000000000,step,
    if (v%2==0,next);
    my(u=core(v), s=12*v-shift, p=cubic(s,v)/2, q=sextic(s,v));
    if (u%3!=1 || !ispseudoprime(p) || !ispseudoprime(q) || !noncube_core(u), next);
    my(key=count_labels(s,v,u,p,q));
    mapput(histogram,key,1+if(mapisdefined(histogram,key),mapget(histogram,key),0));
    found++;
    if(found==needed,break)
  );
  if(found!=needed,error("sample limit reached"));
  print("s=12v-",shift,", v=1 modulo ",step,", ",found," observations [rows, labels]: ",Mat(histogram))
};

survey(7,301,45);
survey(1,91,180);
quit;
