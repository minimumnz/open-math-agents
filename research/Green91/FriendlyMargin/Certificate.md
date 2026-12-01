# An interval certificate for the Gaussian optimization in friendly graph bisections

This certificate addresses Assumption 1.5 of Minzer, Sah and Sawhney, *On perfectly friendly bisections of random graphs*. It follows their convention that an overlap class of weight zero contributes zero to the weighted logarithm. The calculations below replace the numerical optimization in Appendix B. The graph-theoretic implication uses their Theorem 1.3. Lean checks the analytic proof and all 440 outer interval comparisons. A separate interval verifier runs in Arb through python-flint. A Lean formalization of the graph theorem remains open. [Authors’ paper, Sections 1.2.3 and 6 and Appendix B](https://www.mit.edu/~asah/papers/2305.03543.pdf)

[Assumption.lean](Assumption.lean) states the complete variational result under the explicit hypotheses in `NumericalBounds`. It derives both attained suprema, the unique maximizing triple on the interior interval, and strictly negative second derivatives along every nonzero direction at that triple. [CheckedAssumption.lean](generated_outer/CheckedAssumption.lean) discharges the numerical hypotheses by covering [.001,.49] with 440 kernel-checked leaves. It proves the variational conclusion and its subcritical Gaussian-rate corollary with only propext, Classical.choice and Quot.sound. [GaussianProbabilityScore.lean](GaussianProbabilityScore.lean) states both attained suprema, uniqueness and directional curvature directly using the product Gaussian probability, including the zero-weight endpoint. Compile it after the generated final module. The critical bracket, first-moment lower bound and small-overlap scalar inequalities have standalone Lean proofs. The Lean and Python programs read the same [partition witnesses](partitions.json), which specify the exact dyadic test thresholds at every leaf. [Mesh.lean](Mesh.lean) proves coverage of both bisection trees and of the closed uniform grids used in the central calculation.

## Probability and derivatives

Write \(Q(z)=\operatorname{erfc}(z)/2\), \(z=\gamma+x\), and let \(f(b,z)\) be the paper's joint Gaussian probability with overlap \(b\) and threshold \(z\). Thus the second argument here includes the shift by \(\gamma\). For \(0<b<1\) put \(a=\sqrt{(1-b)/b}\). The two standardized normals have correlation \(2b-1\) and common threshold \(\sqrt2z\). Conditioning on one coordinate when differentiating the common threshold gives
\[
f_z=-e^{-z^2}\operatorname{erfc}(az)/\sqrt\pi,\qquad
f(b,0)=\arctan(1/a)/\pi .
\]
For the second equality, the event at zero threshold is a wedge in a rotationally invariant two-dimensional normal. The verifier integrates the first derivative from 0 to \(z\). The complex integrand is entire in the integration variable. Arb's integration routine encloses the integral, including its truncation error.

Differentiating in \(b\) gives
\[
f_b=\frac{e^{-z^2/b}}{2\pi\sqrt{b(1-b)}}.
\]
This can also be derived by differentiating the first display in \(b\): the \(z\)-derivative of the displayed expression for \(f_b\) equals \(\partial_b f_z\), and its value at zero agrees with the derivative of the wedge angle. In particular \(f\) increases in \(b\) and decreases in \(z\). At \(b=1\) it equals \(Q(z)\), and at \(b=1/2\) it equals \(Q(z)^2\).

Put \(H(b)=-b\log b-(1-b)\log(1-b)\) and
\[
g(b,w,x)=-2x^2+2w\log f(b,\gamma+x).
\]
Then \(F_2=2\log2+2H(b)+g(b,b,x)+g(1-b,1-b,y)\). For fixed \(b,w>0\), \(g_{xx}\le-4\) by log-concavity of the Gaussian probability in its threshold (MSS Lemma 6.3, also a direct consequence of Prékopa’s theorem). Each one-dimensional maximizer exists, since \(g\le-2x^2\), and is unique. At any test point \(v\),
\[
\sup_x g(b,w,x)\le g(b,w,v)+g_x(b,w,v)^2/8.
\]
Lean proves the requisite log-concavity by showing that a positive differentiable density with concave logarithm has a log-concave survival function, then applying the result twice. Maximizing the quadratic upper tangent gives the displayed bound. [TailConcavity.lean](TailConcavity.lean) The bisection used to select \(v\) only affects the sharpness of the bound. Acceptance uses the enclosed value and derivative at that point.

[GaussianSeries.lean](GaussianSeries.lean) gives an arbitrary-order Taylor enclosure for the scalar Gaussian integral. With 60 terms the error in the unnormalized integral is at most \(10^{-22}\) on \([-3,3]\), covering the scalar tail arguments at the stored outer test points. This supplies one ingredient for formal verification of the tangent comparisons. It can be checked after Gaussian.lean.

## Critical parameter

Here \(F_1(x)=-x^2+\log2+\log Q(\gamma+x)\) and \(F_1''\le-2\). By the definition of \(\gamma_{\rm crit}\) and strict monotonicity of \(\sup F_1\), it suffices to bracket its zero. At \(\gamma=.24841951\) the verifier evaluates a positive lower bound at \(x=-.445183267\). At \(\gamma=.24841959\) it evaluates a negative upper bound \(F_1(x)+F_1'(x)^2/4\) at \(x=-.44518333\). Thus the full interval \(\gamma_{\rm crit}\pm10^{-25}\) lies in \(I=[.24841950,.24841960]\). At the upper endpoint of \(I\), \(F_1(-.4451833)>-3.624\cdot10^{-8}\). Consequently both \(2\sup F_1\) and \(4\sup F_1\) exceed \(-3\cdot10^{-7}\) throughout \(I\).

[Critical.lean](Critical.lean) proves that the first-moment supremum is attained at a unique optimizer, varies continuously and strictly decreases with the threshold. Its `critical_window` theorem takes the two scalar comparisons above and proves the critical zero is unique and its entire perturbation interval lies inside the stated window. The two endpoint comparisons and the reference first-moment lower bound are proved by rational Taylor enclosures in [ScalarApprox.lean](ScalarApprox.lean) and [CriticalNumbers.lean](CriticalNumbers.lean). The theorem `certified_critical_parameter` gives the bracket without any numerical assumptions. Critical.lean also proves the exact center and endpoint candidate scores and uniqueness of the threshold pair at fixed overlap one half.

## Outer overlap intervals

The first supremum identity in Assumption 1.5 has an unconditional Lean proof. For \(0<b\le.001\), concavity and derivative signs let us restrict the second threshold to \([-.57,-.30]\). There \(z=\gamma+y\) lies in \([-1/3,0]\) and \(Q(z)\ge1/2\). The square-root probability loss therefore dominates the entropy gain all the way to .001. The score is strictly below the endpoint maximum throughout the punctured interval. At zero the maximizing pair attains twice the first-moment maximum. The six reduced Arb comparisons below remain an independent check. [Uniform comparison](EndpointInterval.lean) · [Attained endpoint maximum](Assumption.lean)

By symmetry it suffices to take \(b\le1/2\). On any \([l,u]\subset(0,1/2]\), the following is a uniform upper bound on \(F_2\):
\[
2\log2+2H(u)+\sup_x g(u,l,x)+\sup_y g(1-l,1-u,y).
\]
Indeed entropy increases here, the probability increases in overlap and decreases in threshold, and its logarithm is nonpositive. For an upper bound we evaluate at the lower endpoint of \(I\). The partition of \([.001,.49]\) was chosen adaptively with exact rational endpoints. The verifier replays the saved tree and its test thresholds. On all 440 accepted intervals this upper bound is below \(-3\cdot10^{-7}\). On \([10^{-6},.001]\) one can discard the nonpositive first supremum. Six intervals establish the same bound. The Lean theorems `certified_box_bound` and `reduced_box_bound` justify both rules for arbitrary test points and every overlap in each interval. Arb verifies the resulting scalar upper bounds. [Interior.lean](Interior.lean)

For \(0<b\le\delta=10^{-6}\), discard the first summand \(g(b,b,x)\). If \(|y|\ge1\), then \(F_2\le2\log2+2H(\delta)-2<2\sup F_1\). For \(|y|\le1\) put \(z=\gamma+y\), so \(|z|\le1.25\), and set
\[
q_0=Q(1.25),\qquad c=\exp(-1.25^2/(1-\delta))/\pi .
\]
Integrating \(f_b\) over \([1-b,1]\) gives \(Q(z)-f(1-b,z)\ge c\sqrt b\), since \(s^{-1/2}\ge1\) there and \(\int_{1-b}^1 (1-s)^{-1/2}\,ds=2\sqrt b\). Using \(q_0\le Q(z)\le1\), \(\log(1-t)\le-t\), and \(H(b)\le b(1-\log b)\), we get
\[
 F_2-2F_1(y)\le 2b(1-\log b-\log q_0)-2(1-b)c\sqrt b<0 .
\]
For the last inequality, \(\sqrt b(1-\log b-\log q_0)\) is increasing for \(0<b\le\delta\) by differentiation. The verifier checks the strict inequality at \(\delta\). [Boundary.lean](Boundary.lean) proves the loss bound by differentiating in \(u=\sqrt b\), and proves the full strict score comparison from the scalar tests at \(\delta\) and the threshold bound. Theorem `certified_near_zero` applies at every positive overlap up to that endpoint with no numerical assumption. [EndpointNumbers.lean](EndpointNumbers.lean) proves the scalar bounds using a lower Gaussian-tail integral on [1.25,2] and elementary exponential and entropy inequalities. At \(b=0\) the zero-weight class is omitted and \(F_2=-2x^2+2F_1(y)\). Taking \(x=0\) and maximizing in \(y\) attains the required endpoint value. The Lean theorem `near_endpoint_strict` combines the bounded- and large-threshold arguments for all real coordinate pairs.

## Central interval and Hessian

The theorem `certified_central_optimum` has no numerical assumptions. For every overlap in [0.49,0.51] and every allowed critical-window parameter, it gives the unique maximizing triple and negative curvature along each nonzero direction there. The proof anchors the Gaussian probability at overlap one half, where it equals the square of a scalar Gaussian tail. The mean value theorem encloses its change using the explicit overlap derivative. Elementary exponential bounds enclose the scalar tail and all derivatives. Rational arithmetic on the entire rectangle gives \(G_{xx}\le -5.65\), \(-2.13\le G_{bx}\le-0.88\), and \(G_{bb}\le3.12\). These bounds imply the required Schur complement comparison. [Mean-value and tail bounds](MidpointBounds.lean) · [Rational enclosures](CentralEnclosures.lean)

The independent Arb calculation uses a finer partition as follows.

Let \(G(b,x)=g(b,b,x)\). For each of the 20 overlap intervals of width .001 covering \([.49,.51]\), the verifier checks that \(G_x\) is positive at \(-.46\) and negative at \(-.43\), uniformly over \(\gamma\in I\). Strict concavity in the threshold coordinate therefore confines its maximizer to that interval. On all 600 cells of the resulting rectangle, the verifier checks
\[
G_{xx}<0,\qquad G_{bb}-G_{bx}^2/G_{xx}<4.
\]
The largest certified upper bound for the second expression is below 3.144.

For reproducibility, writing \(L=\log f\), the formulas evaluated are
\[
G_{xx}=-4+2b L_{zz},\quad G_{bx}=2L_z+2bL_{bz},\quad G_{bb}=4L_b+2b L_{bb}.
\]
The second derivatives of \(f\) are \(f_{zz}=-2zf_z+(2a/\pi)e^{-z^2/b}\), \(f_{bz}=(-2z/b)f_b\), and \(f_{bb}=f_b(z^2/b^2-1/(2b)+1/(2(1-b)))\). Interval bounds on \(f\) use its monotonicity in both arguments. [Curvature.lean](Curvature.lean) proves both mixed partials, the two pure second partials, and that these formulas give the directional curvature of the full score.

For \((b,x,y)\) in \([.49,.51]\times[-.46,-.43]^2\), the threshold block of the Hessian of \(F_2\) is diagonal with negative entries. Its Schur complement is the sum of the two contributions bounded above and the entropy curvature \(-2/[b(1-b)]\le -8\). It is strictly negative throughout the rectangle, so the full Hessian is negative definite and \(F_2\) is strictly concave there. The rectangle is compact and invariant under \((b,x,y)\mapsto(1-b,y,x)\). Its unique maximum must be fixed by this symmetry. At the resulting overlap \(1/2\), \(F_2=2F_1(x)+2F_1(y)\), giving the value \(4\sup F_1\) and the unique threshold pair \((\alpha(\gamma),\alpha(\gamma))\). The threshold derivative signs bound every exterior threshold by a threshold inside the rectangle at the same overlap. [Central.lean](Central.lean) proves the sharp central bound and its complete equality case from those slope and cell inequalities. It also proves that every nonzero affine direction at the optimizer has strictly negative second derivative. Together with the outer intervals this gives both supremum identities, uniqueness on the interior interval, and the Hessian assertion in Assumption 1.5 under the paper's endpoint convention.

Under MSS Theorem 1.3 the lower friendly margin is then a positive constant times the square root of the vertex count, with probability tending to one. This implies strict friendliness at every vertex for a balanced partition. On an odd number of vertices choose the smaller side as the distinguished set.

## Reproduction

Run from this directory with Python assertions enabled.

```sh
python fixed_outer.py
uv run --with python-flint==0.9.0 python verify_all.py --bits 100
uv run --with python-flint==0.9.0 python verify_all.py --bits 150
uv run --with python-flint==0.9.0 python crosscheck.py
```

The accompanying [Profile.lean](Profile.lean) checks the quadratic upper tangent, the Hessian Schur-complement implication, and the entropy curvature comparison with the Lean kernel. The Python implementation uses Arb for its Gaussian enclosures. Both precision runs passed with FLINT 3.6.0. Only outward-rounded inequalities decide acceptance. The separate cross-check compared the probability evaluator with an angular integral at 40 points. It supplements the interval proof.

[Gaussian.lean](Gaussian.lean) identifies the scalar tail with Gaussian measure, proves the angular and threshold integrals agree, and computes both partial derivatives of the overlap evaluator. [Envelope.lean](Envelope.lean) derives the profile curvature along a differentiable stationary branch and proves uniqueness of the center under symmetry and strict concavity. Using independent Gaussian coordinates of variance one half, [Joint.lean](Joint.lean) conditions on the sign-changing coordinate and proves the joint event with weak inequalities is exactly a one-dimensional Gaussian tail integral. [Conditional.lean](Conditional.lean) proves that the conditional integral equals the angular evaluator for every real threshold and every overlap in (0,1]. It computes their common threshold derivative by completing the square and fixes the integration constant from the limit at positive infinity. In the formal-conjectures Lean environment, include the source directory in `LEAN_PATH`, then compile Gaussian, Profile, Joint, Conditional, Boundary, TailConcavity, Interior, Critical, Curvature, Central, Mesh, EndpointNumbers, ScalarApprox, CriticalNumbers, MidpointBounds, RationalBoxes, CentralEnclosures, EndpointInterval and Assumption in that order with `lean -DautoImplicit=false -o MODULE.olean ./MODULE.lean` inside `lake env`. Envelope can be checked separately.

[fixed_outer.py](fixed_outer.py) evaluates the 440 outer comparisons at 880 witness thresholds using outward-rounded integer arithmetic. [AngularSeries.lean](AngularSeries.lean) bounds the truncation error for the angular integral. [AngleBounds.lean](AngleBounds.lean) bounds the arctangent approximation after argument reduction. [JointApprox.lean](JointApprox.lean) combines these estimates with [GaussianSeries.lean](GaussianSeries.lean) to bound the absolute error in the joint probability by 2 × 10⁻²² on the witness domain. [LogBounds.lean](LogBounds.lean) bounds the error in the normalized logarithm on [1,2] by 10⁻³⁸. To build these additional modules, compile GaussianSeries, AngularSeries, AngleBounds, JointApprox and LogBounds after Gaussian. The Python calculations and the generated Lean declarations independently verify the individual mesh comparisons.

The Lean interval replay begins with [DyadicBoxes.lean](DyadicBoxes.lean), which proves outward rounding onto a lattice of spacing 2⁻⁷⁶⁸ and an enclosure for square roots using integer square roots of the scaled endpoints. [IntervalLog.lean](IntervalLog.lean) encloses the logarithm series using rounded rational arithmetic. [LogTwo.lean](LogTwo.lean) executes this computation in the kernel and encloses log 2 in an interval of width 10⁻³⁷. [IntervalLogRange.lean](IntervalLogRange.lean) scales rational endpoints by integer powers of two, checks the normalized endpoints lie in [1,2], and extends their logarithm enclosures to the whole interval by monotonicity. [MeshEntropy.lean](MeshEntropy.lean) uses these bounds to enclose the entropy at 617/128000, the upper overlap of the first outer leaf. The Gaussian tangent contributions for the same leaf are checked in FirstOuterLeaf. Build these five modules in the order listed after RationalBoxes and LogBounds.

[FirstOuterLeaf.lean](FirstOuterLeaf.lean) proves the complete tangent inequality on the first outer leaf, from 1/1000 to 617/128000, using thresholds −379/8192 and −3689/8192. Lean evaluates both joint probabilities, both threshold derivatives, and the entropy and logarithms with outward rounding. [ReplayLeaf.lean](ReplayLeaf.lean) provides the same check for arbitrary rational endpoints and thresholds. [generate_outer_checks.py](generate_outer_checks.py) generates Lean declarations for all 440 comparisons, in groups of five. Python proposes short rational intervals for the probabilities and derivatives. Each emitted declaration requires the kernel to check those enclosures and the strict final inequality. Generating source alone does not verify a group.

After the prerequisites above, build IntervalGaussian, IntervalDerivative, MeshDerivative, IntervalAngular, IntervalAngle, IntervalJoint, MeshJoint, OuterLeaf, MeshLeafCheck, FirstOuterLeaf and ReplayLeaf. Run the generator, then compile the files in generated_outer/ with this directory on the Lean import path.

[MeshAssembly.lean](MeshAssembly.lean) proves that two adjacent checked halves certify their parent interval and that a checked range from 1/1000 to 49/100 suffices for Assumption 1.5. The generator also emits generated_outer/CheckedAssumption.lean, which applies those lemmas following the partition tree. Build MeshAssembly after ReplayLeaf. When compiling the final generated module, include both this directory and generated_outer/ in the Lean import path. Successful compilation and the axiom audit of checked_assumption_1_5 are the end-to-end check.

## Switching exceptional vertices in the graph

[GraphSwitch.lean](GraphSwitch.lean) bounds the change in a vertex's friendliness when a set U switches sides. For a retained vertex the reference is its old margin. For a moved vertex the reference is the negative of its old margin. In either case the absolute error is at most twice the number of its neighbors in U. [ExceptionalRepair.lean](ExceptionalRepair.lean) proves a converse as well. If every vertex outside E starts with margin at least h + 2r and h is positive, any switch of at most r vertices achieving margin h must lie entirely in E. A candidate supported there only needs margin checks on E and a cardinality check for balance.

[FourthRootRepair.lean](FourthRootRepair.lean) applies this criterion at the scales of the project's switching reduction. For 2m vertices with m at least 1,048,576, an exceptional set of at most m^(1/4) and ordinary margins at least sqrt(2m)/10, it characterizes exactly the margin-two repairs moving at most |E| vertices. [IndependentRepair.lean](IndependentRepair.lean) further shows that if E spans no edges the only possible switch supported on E moves precisely its negative-margin vertices. It succeeds on E exactly when balance is preserved and the absolute margins on E are large enough. These are deterministic criteria. The probability of a successful repair in the random graph remains to be established.

[GraphMargin.lean](GraphMargin.lean) identifies the paper's equipartition event with the formal-conjectures margin definition. [GraphDeletion.lean](GraphDeletion.lean), [GraphExtension.lean](GraphExtension.lean), [GraphProbability.lean](GraphProbability.lean) and [GraphParity.lean](GraphParity.lean) verify the parity transfer, including the exact one-vertex margin change and the induced fair graph law. The upstream project already has a proof of the vertex-deletion law. To reproduce these graph results, build the pinned formal-conjectures Green 91 module, compile these five modules in the listed order, then GraphSwitch, ExceptionalRepair, FourthRootRepair and IndependentRepair.

## From moment estimates to Green 91

The four-step reduction on the submission branch states the subcritical Gaussian rate, the lower first moment, the upper second moment at integer thresholds, and invariant graph expansion. Its main theorem derives the original Green 91 probability limit from those four inputs. The project checker accepted the main theorem locally. [Self-contained submission source](https://github.com/minimumnz/open-math-agents/blob/99374f8b23accd89e50a26bbca524c0ce1ff66c5/reductions/Green91.green_91.variants.all_friendly.R2.lean)

[GraphExpansion.lean](GraphExpansion.lean) iterates a doubling inequality for symmetric neighborhoods. [GraphEditDistance.lean](GraphEditDistance.lean) bounds the change in every margin by the number of incident edges edited at that vertex. [GraphEditBoundary.lean](GraphEditBoundary.lean) proves strict growth past the probability-one-half threshold using the connectivity of the graph space under single-edge edits. [MarginBoost.lean](MarginBoost.lean) verifies the required permutation invariance and the finite probability bound. [BisectionMoments.lean](BisectionMoments.lean) applies Cauchy–Schwarz on the support of the count. [FriendlyMomentLimit.lean](FriendlyMomentLimit.lean) and [GraphExpansionLimit.lean](GraphExpansionLimit.lean) turn these finite bounds into high-probability limits.

[MomentRates.lean](MomentRates.lean) absorbs the diagonal term using a positive uniform lower bound on the first-moment exponent and a lower bound for the central binomial coefficient. [LatticeMoments.lean](LatticeMoments.lean) proves that rounding the threshold up to the next integer leaves the witness count unchanged and keeps the normalized parameter in the certified window for all sufficiently large graph orders. [GraphConclusion.lean](GraphConclusion.lean) derives the target theorem from a checked mesh, the lattice moment estimates and invariant graph expansion. [NumericalRate.lean](NumericalRate.lean) identifies the Gaussian step with a consequence of the variational certificate. The moment estimates and expansion input remain mathematical hypotheses.

Build the modules in the order of the preceding two paragraphs after the previously listed graph and mesh modules. The final generated module now imports NumericalRate and checks both the variational statement and its Gaussian-rate corollary. After compiling the 88 generated groups, run `python finish_outer.py` inside the pinned Lake environment to audit all 440 axiom reports and compile that final module.

## The exact graph moments

For a balanced split of a graph on 2k vertices, the first moment counts all choices of its labeled first side. The second moment counts ordered pairs of such choices. Fixing one side leaves k+1 possible overlap sizes. Their exact multiplicities are the squares of the binomial coefficients. Equality of overlap size implies equality of the joint probabilities by a permutation of the four vertex classes. Compile FixedPartition, PairMoment, OverlapMultiplicity, OverlapOrbits and OverlapMoment in that order. [Exact overlap formula](OverlapMoment.lean)

The two endpoint overlap classes contribute exactly twice the first moment whenever k is positive. More generally, for each positive η there is a positive fraction δ such that the total contribution from overlaps within δk of either endpoint is at most 2(1+η)^k times the first moment. The proof bounds the joint probability by the single-partition probability and applies the binomial theorem with an exponential weight to the overlap multiplicities. The remaining joint-probability estimates concern overlaps bounded away from the endpoints. Build DiagonalMoment, OverlapReflection, NearDiagonal and NearDiagonalMoment in that order. [Endpoint bounds](NearDiagonalMoment.lean)

Flipping each edge status across a fixed balanced cut is an involution of the uniform graph space. After this change of variables, a friendly margin of m means that every vertex has degree at least k+m. For two cuts, the joint event requires the same minimum degree in the graph and after switching their symmetric difference. Positive association gives a finite lower bound via the product of the one-vertex degree tails. At zero margin each single-vertex probability is exactly one half. DegreeTail counts the single-vertex event by its exact binomial tail, giving a finite first-moment lower bound for every real margin. The bound does not establish the sharp critical-window estimate. Build SeidelMoment, DegreeAssociation, ZeroMargin and DegreeTail. [Switching identities](SeidelMoment.lean) · [Positive association](DegreeAssociation.lean) · [Zero-margin lower bound](ZeroMargin.lean) · [Binomial-tail lower bound](DegreeTail.lean)

## Reproducing the numerical audit

Use the formal-conjectures Lake environment at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with its Green 91 module built. Start the following shell block inside this certificate directory, within that Lake environment. The generated sources are provided so the kernel replay does not require Arb or Python interval arithmetic.

```bash
set -eu
export LEAN_PATH="$PWD:$PWD/generated_outer:$LEAN_PATH"
for mod in RationalBoxes DyadicBoxes LogBounds IntervalLog LogTwo IntervalLogRange MeshEntropy \
    Gaussian GaussianSeries IntervalGaussian AngularSeries AngleBounds JointApprox \
    IntervalAngular IntervalAngle Joint Conditional Boundary TailConcavity Profile \
    Interior Critical Curvature IntervalDerivative MeshDerivative IntervalJoint Central \
    ScalarApprox MidpointBounds CentralEnclosures Mesh EndpointInterval EndpointNumbers \
    CriticalNumbers Assumption OuterLeaf MeshLeafCheck ReplayLeaf MeshAssembly \
    GraphMargin GraphSwitch GraphExpansion GraphEditDistance GraphDeletion \
    GraphExtension GraphProbability GraphEditBoundary MarginBoost BisectionMoments \
    FriendlyMomentLimit MomentRates LatticeMoments NumericalRate
do
  lean -DautoImplicit=false -o "$mod.olean" "./$mod.lean"
done
for src in generated_outer/OuterGroup*.lean
do
  lean -DautoImplicit=false -o "${src%.lean}.olean" "$src" > "${src%.lean}.log" 2>&1
done
python3 finish_outer.py
```

The final graph implication uses the identical proposed four-step reduction included under OMAReductions. With the generated directory still on the import path, compile OMAReductions/R_Green91_green_91_variants_all_friendly_R2, ProposedRate and FinalGraph. The first step then has a closed proof. The three graph hypotheses are the first-moment lower estimate, the second-moment upper estimate, and invariant-family expansion. [First step and graph implication](FinalGraph.lean)

## Edit distance and the boundary of a graph family

For an invariant graph family A, the positive sensitivity of a graph outside A counts the individual edges whose flip returns it to A. Theorem doubling_from_sensitivity proves the finite probability-doubling implication from lower bounds on these boundary probabilities and explicit bounds on the number of edits per vertex. At each step one class of edge counts may be chosen. The classes can occur in any order. A class with few steps can spend one unit of its degree budget per step. For a class with many possible edits, the handshaking identity bounds the number of vertices whose recorded degree has reached its cap. One can then select an edit with both endpoints below the cap. The argument follows Proposition 2.3 of Minzer, Sah and Sawhney. Its remaining inputs include the Boolean-function sensitivity estimates and the choice of scales giving a total radius smaller than any fixed positive multiple of the square root of the graph order. Compile EdgeChoice, EditRecord, EditRecordClasses, ExpansionAccounting, ExpansionFromBoundary and BoundarySensitivity in order after MarginBoost. [Finite doubling theorem](BoundarySensitivity.lean)

## A shorter certificate for the same Gaussian theorem

A second proof covers overlaps from 0.45 to 0.55 by strict concavity. It bounds the threshold slopes at the two faces and the profile curvature on a grid of 100 rectangles using rational arithmetic. This leaves 100 outer intervals ending at 461173/1024000, which overlaps the concavity region. The resulting theorem has the same critical window and both attained optima as the 440-leaf certificate. To replay it after the prerequisites above, compile only OuterGroup000 through OuterGroup019, then WideCentral, WideGrid and CompactAssumption with both source directories on the Lean import path. [Curvature calculation](WideCentral.lean) · [Grid and uniqueness](WideGrid.lean) · [Shorter variational certificate](CompactAssumption.lean)

## A single Boolean inequality suffices for expansion

The theorem proposed_expansion_of_positive_talagrand derives the entire graph-expansion hypothesis H4 from the small-influence assertion of MSS Theorem 2.5, specialized to the graph cube. The remaining Boolean inequality bounds the expected square root of the positive sensitivity from below when the sum of squared edge influences is small. This inequality is a hypothesis of the Lean theorem. [Exact hypothesis and implication to H4](PositiveTalagrand.lean)

The proof uses two moments of positive sensitivity. Vertex relabeling gives all edges the same influence. Summing over flips identifies total influence with twice the expected positive sensitivity, which makes the squared-influence test explicit. At each dyadic scale, a lower bound on either the ordinary or square-root moment produces a boundary class with enough returning edge choices. The rate for a class decays geometrically with its distance in scales from the graph order, with common ratio based on 17/16. Summing these rates bounds the total edit radius by any fixed positive multiple of the square root of the order for all sufficiently large orders. The argument is uniform in the starting density throughout the doubling regime. [Influence identity](InfluenceSum.lean) · [Dyadic estimates](DyadicMoments.lean) · [Asymptotic implication](ExpansionSensitivityLimit.lean)

Build GraphInfluence, InfluenceSum, SensitivityMoments, SensitivityCriterion, DyadicRates, DyadicMoments, SensitivityAsymptotics, ExpansionSensitivityLimit and PositiveTalagrand in that order after the boundary modules, PairMoment and ProposedRate.

## Single-file replay of Assumption 1.5

The project's check.sh accepted the [standalone Lean submission](submission/Green91.green_91.variants.all_friendly.R2.H1.lean) locally with the proposed R2 reduction available. Elapsed time was 872.76 seconds and peak resident memory was 15,253,132 KiB. The final axiom audit lists propext, Classical.choice and Quot.sound. [Checker verdict and log](submission/verdict.json)

## Exact finite moments by deleting vertices

The [first-moment recursion](DegreeRecursion.lean) counts graphs satisfying an integer degree threshold at every vertex. Deleting a vertex exposes its neighborhood and lowers the remaining thresholds by one at its neighbors. The [second-moment recursion](SwitchedDegreeRecursion.lean) carries a second threshold vector for the graph switched across a cut. It proves the exact second moment after summing over bisection overlaps. Both recursions terminate at the unique empty graph. The uniform asymptotic estimates in H2 and H3 remain open.

An [exact arithmetic implementation](finite_moments.py) groups vertices of equal color and equal thresholds, weighting each neighborhood choice by a product of binomial coefficients. Its first and second moments agree with direct enumeration of all labeled graphs of orders 0, 2, 4 and 6 at margins −1, 0 and 1. At order 10 and margin 1 it gives E[X] = 20807293437/549755813888 and E[X²] = 21009554937/274877906944, where each bisection is counted with its two orientations for positive order.
