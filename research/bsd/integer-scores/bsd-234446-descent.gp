\\ Reproduce the rational ranks and common 2-Selmer space of 234446.a1 and two twists.
\\ Run with gp -fq bsd-234446-descent.gp.
check(ok, message) = if (!ok, error(message));
setrand(1);
E = ellinit([1,-1,0,-79,289]);
rankData = ellrank(E);
check(rankData[1..3] == [4,4,0], "unexpected rank bounds or Cassels pairing");
check(elltors(E)[1] == 1, "nontrivial rational torsion");
covers = ell2cover(E);
check(#covers == 4, "expected a four-element basis of the 2-Selmer group");
{
  for (i=1, #covers,
    my(f=covers[i][1], image=covers[i][2], P=[], root);
    for (j=0,1, if (issquare(subst(f,x,-j),&root), P=[-j,root]; break));
    check(#P == 2, "missing rational point on a basis covering");
    check(P[2]^2 == subst(f,x,P[1]), "incorrect covering point");
    my(Q=subst(subst(image,x,P[1]),y,P[2]));
    check(ellisoncurve(E,Q), "covering image is off the curve");
    print([f,P,Q]);
  );
}
\\ The basis classes all come from rational points. The Kummer sequence gives
\\ Sha(E/Q)[2]=0, which rules out elements of every positive 2-power order.
print("rank(E/Q)=dim_F2 Sel_2(E/Q)=4; Sha(E/Q)[2^infinity]=0.");

T = ellminimalmodel(elltwist(E,41));
check(T[1..5] == [1,-1,0,-133114,18588104], "unexpected twist model");
check(ellglobalred(E)[1] == 2*117223, "unexpected conductor of E");
check(ellglobalred(T)[1] == 234446*41^2, "unexpected conductor of T");
check(ellrootno(E) == 1 && ellrootno(T) == 1, "unexpected functional equation sign");
check(isprime(117223) && isprime(41), "expected prime factors");
check(41%8 == 1 && 39645^2%117223 == 41, "quadratic field does not split at a bad prime");
check(polrootsmod(4*x^3-3*x^2-316*x+1156,41) == []~, "unexpected local 2-torsion");
check(ellrank(T)[1..3] == [0,0,4], "unexpected twist rank bounds or Cassels pairing");
check(elltors(T)[1] == 1 && #ell2cover(T) == 4, "unexpected torsion or Selmer rank");
\\ Mazur--Rubin, Lemma 2.10: the local 2-Kummer subspaces coincide everywhere.
\\ PARI's s=4 gives dim Sha[2]/2Sha[4]=4. Since dim Sha[2]=4, Sha[4]=Sha[2].
print("rank(T/Q)=0; both Sel_2 subspaces coincide; Sha(T/Q)[2^infinity]=(Z/2)^4.");

U = ellminimalmodel(elltwist(E,201));
check(U[1..5] == [1,-1,0,-3199254,2187017864], "unexpected twist by 201");
check(ellglobalred(U)[1] == 234446*201^2 && ellrootno(U) == 1, "wrong conductor or sign");
check(201 == 3*67 && isprime(67) && 201%8 == 1 && 10854^2%117223 == 201, "wrong splitting data");
check(polrootsmod(4*x^3-3*x^2-316*x+1156,3) == []~, "unexpected 2-torsion at 3");
check(polrootsmod(4*x^3-3*x^2-316*x+1156,67) == []~, "unexpected 2-torsion at 67");
points = [[842,9048],[1262,11950]];
check(ellisoncurve(U,points) == [1,1], "incorrect rational points on twist by 201");
check(ellrank(U,1,points)[1..3] == [2,2,2], "unexpected descent data for twist by 201");
check(elltors(U)[1] == 1 && #ell2cover(U) == 4, "unexpected torsion or Selmer rank");
print("rank(U/Q)=2; all three Sel_2 subspaces coincide; Sha(U/Q)[2^infinity]=(Z/2)^2.");
