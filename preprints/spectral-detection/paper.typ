#set document(title: "Sharp Spectral Detection Bounds Under Deterministic Measurement Errors", author: "Nshipyard")
#set page(paper:"us-letter",margin:(top:0.95in,bottom:0.9in,x:0.95in),
header:context if counter(page).get().first()>1 [#text(size:8pt,fill:rgb("245a63"))[NSHIPYARD #h(1fr) SPECTRAL DETECTION / RESEARCH DRAFT] #line(length:100%,stroke:0.45pt+rgb("9db4b7"))],
footer:context [#text(size:8pt,fill:rgb("245a63"))[17 DECEMBER 2026  /  REVIEW DRAFT v0.5 #h(1fr) #counter(page).display("1 / 1",both:true)]])
#set text(size:11pt,font:"Libertinus Serif")
#set par(justify:true,leading:0.65em)
#let teal=rgb("175661")
#show heading: set text(fill:teal)
#let boxnote(body)=block(fill:rgb("eef5f4"),inset:11pt,width:100%,stroke:(left:2pt+teal),body)
#text(size:9pt,fill:teal,weight:"bold")[NSHIPYARD   /   SPECTRAL THEORY]
#v(10pt)
#text(size:22pt,weight:"bold",fill:teal)[Sharp Spectral Detection Bounds Under #linebreak() Deterministic Measurement Errors]
#v(6pt)
#text(size:14pt)[Nshipyard] #h(10pt) #text(size:10pt)[Research Director: Richardson Dackam] #h(1fr) #text(size:10pt)[17 December 2026]
#v(10pt)
*Abstract.* How much slow decay can a finite experiment miss? For normalized positive spectral measures we bound the weight beyond a specified transfer cutoff that can share a reported moment sequence with a faster spectrum. Each raw moment has its own absolute error allowance. We reduce the conditions for attaining the Chebyshev bound to a single weighted sum of those allowances. If the test fails, the formula overestimates the maximum hidden weight. We give a separate decision test for arbitrary error bounds.

#boxnote[*Example.* With three readings and the cutoffs of Section 6, exact data can hide $2/27$ of the initial weight. With error up to 0.1% of the initial total per reading, the maximum rises to about 10.99%. At 0.2% the formula gives about 14.58%, but no admissible pair reaches that value.]

= 1. Which question can a finite experiment answer?

Let $H$ be nonnegative and self-adjoint. We start from the scalar spectral representation of a unit vector $v$,
$ C(t)=⟨v, exp(-t H)v⟩ = integral_0^infinity exp(-t E) dif nu(E). $
Here $nu$ is the spectral probability of $v$. A vacuum component may be removed before normalization. For sampling interval $tau>0$ put $x=exp(-tau E)$ and let $mu$ denote the image measure. We observe
$ y_k = integral x^k dif mu(x), quad k=0,...,N, quad y_0=1. $
If the correlation exists only at positive times, divide $C(t_0+k tau)$ by $C(t_0)$ for fixed $t_0>0$. This changes the weights by exponential tilting and preserves the finite-energy support. All weight promises below concern the normalized measure actually sampled.

#boxnote[*Decision problem.* Fix $0<=a<r<s<1$. On $[a,1]$, class $A$ consists of all probabilities supported on $[a,r]$. Class $B_eta$ consists of those giving $[s,1]$ mass at least $eta$, where $0<eta<=1$. The data are promised to come from one of the two classes. A transfer value above $r$ corresponds to energy below $-log(r)/tau$.]

The point $a=0$ is a compactification allowing an infinite-energy endpoint. We treat its removal explicitly. A gapless visible spectrum has $sup "supp"(mu)=1$, possibly without an atom there. The larger class $B_eta$ also contains gapped spectra with a lower energy threshold. Rejecting $A$ alone does not establish gaplessness.

#pagebreak()
= 2. A minimum assumption for a robust decision

A robust finite test must correctly classify every admissible vector after any coordinate errors of magnitude at most some $epsilon>0$ in moments 1 through $N$. The zeroth moment is fixed. Throughout, robustness is uniform over the stated classes.

*Theorem 1 (visibility).* Let $B$ be any nonempty class of probabilities on $[a,1]$ disjoint from $A$. There exist a finite $N$, a positive tolerance and a robust test for $A$ versus $B$ if and only if there exist $s in (r,1)$ and $eta>0$ with $B subset.eq B_eta$.

*Proof.* Under the promise, $y_N<=r^N$ on $A$, whereas $y_N>=eta s^N$ on $B$. For sufficiently large $N$ the latter is larger. A midpoint test tolerates any error strictly below half the difference.

Conversely, if the promise fails, for any $delta in (0,1-r)$ choose $mu in B$ with $mu([r+delta,1])<delta$. Push it forward by $x mapsto min(x,r)$ to obtain a member of $A$. For $1<=k<=N$ the discrepancy is at most $k delta+delta$, by the derivative bound on $[r,r+delta]$ and the trivial bound on the remaining tail. Choose $delta$ so small that the two error boxes overlap. No decision at their common midpoint can be correct for both. #h(1fr) $square$

Without the promise, no finite set of continuous tests is robust. Near $r$ use continuity. On the remaining tail use boundedness. It uses the entire cutoff class on the null side. More restrictive parametric families can have different criteria. The result quantifies over some tolerance, not an externally fixed instrument resolution.

== 2.1 Exact data have exceptions

If $y_2=y_1^2$, zero variance forces a single transfer value. In contrast, every relative interior point $y$ (in $y_0=1$) of the moment body for $[a,r]$ admits an exact gapless imitation. Take $z$ to be the moments of a uniform law on $[s,1]$. For sufficiently small $u>0$, $(y-u z)/(1-u)$ remains in the body. Mixing its representing measure with weight $u$ of the uniform law gives precisely $y$. The imitator has no atom at one. At $N+1$ distinct nodes the moment map on weights is invertible by interpolation. Thus strictly positive weights give relative interior.

For example, the uniform discrete law on $1/8,1/4,3/8$ shares its first two moments with weights $89/300,5/12,83/300$ at the same points plus $1/100$ of the uniform probability on $[0,1]$. Both have mean $1/4$ and second moment $7/96$. One has a strictly positive lower energy edge and the other has edge zero.

#boxnote[The minimum in Theorem 1 is a condition on a class of possible alternatives. A single record cannot certify that the class satisfies it.]

#pagebreak()
= 3. How much weight can be hidden exactly?

Let $z(x)=(2x-a-r)/(r-a)$ and $P(x)=T_N(z(x))$, where $T_N(cos theta)=cos(N theta)$. Set $D=P(s)>1$ for $N>=1$. On $[a,r]$, $|P|<=1$. Beyond $r$ it is strictly increasing by the hyperbolic cosine formula.

#boxnote[*Theorem 2 (sharp finite threshold).* The largest possible mass on $[s,1]$ among measures matching moments 0 through $N$ of some member of $A$ is
$ eta_0 = 2/(1+D) = 1/(cosh^2(N/2 "arcosh"(z(s)))). $
Thus the two compact moment classes are disjoint precisely for $eta>eta_0$.]

*Proof.* Matching implies equality of integrals of every polynomial of degree at most $N$. On $A$ the expectation of $P$ is at most one. For an alternative with outer mass $h$ it is at least $h D-(1-h)$. Hence $h<=eta_0$.

For equality choose nodes $x_0<dots<x_N$ with $z(x_i)=-cos((i pi)/N)$. Write $ell_i$ for the Lagrange cardinal polynomials and $sigma_i=(-1)^(N-i)$. Then $P(x_i)=sigma_i$ and $ell_i(s)$ has sign $sigma_i$ by counting negative factors in its denominator. For every polynomial $f$ of degree at most $N$,
$ sum_(i=0)^N w_i f(x_i)=eta_0 f(s), quad w_i=eta_0 ell_i(s). $
Using $f=1$ and $f=P$ gives $sum w_i=eta_0$ and $sum |w_i|=eta_0 D$. The positive weights therefore sum to one. Form the null from those positive weights. The alternative takes the absolute negative weights and adds mass $eta_0$ at $s$. Both are probabilities with identical moments. #h(1fr) $square$

== 3.1 A genuine gapless imitation

At equality the upper-bound proof forces all outer mass onto $s$. For $s<1$ this excludes a gapless extremizer. Nevertheless every $0<eta<eta_0$ admits an exact gapless match. Use the outer measure $lambda=eta delta_s+u "Unif"[s,1]$ and put $w_i=integral ell_i dif lambda$. At $u=0$ the positive sum is $eta(1+D)/2<1$. By continuity the sum stays below one for small $u>0$. Split as before and pad both measures with the missing mass at $a$. The matched alternative carries at least $eta$ on $[s,1]$ and has no atom at one.

If zero transfer is disallowed and $a=0$, first increase $a$ slightly. Continuity preserves the strict inequality. Thus the threshold is still a supremum. At equality the closures touch. Match at promise $(eta_0-u)/(1-u)$, then mix weight $u$ of the uniform tail into the alternative. This reaches the promise $eta_0$ while changing each moment by at most $u$.

#pagebreak()
= 4. Measurement error and a sharp local formula

Assume simultaneous *bounds* $|hat(y)_k-y_k|<=e_k$ for $1<=k<=N$ with no probabilistic assumption or error on $y_0$. Write $P=sum p_k x^k$ and set $b=sum_(k=1)^N e_k |p_k|$. Two compatible true moment vectors can differ by twice each bound.

*Theorem 3 (small-error regime).* Set $h=(2+2b)/(1+D)$. Define the linear functional $L(f)=2 sum_(k=1)^N e_k "sgn"(p_k) f_k$ on polynomials $f=sum f_k x^k$, with $"sgn"(0)=1$, and weights
$ w_i=h ell_i(s)-L(ell_i). $
The largest outer mass that can share some reported record with a member of $A$ equals $h$ if and only if $sigma_i w_i>=0$ for every $i$. When attained, the pair of true laws is unique. The signs hold for all sufficiently small errors.

*Proof.* The difference of the alternative and null expectations of $P$ is at most $2b$ when their boxes meet. The inequality in the proof of Theorem 2 gives the upper bound $h$. Interpolation yields $sum w_i f(x_i)=h f(s)-L(f)$. Hence $sum w_i=h$ and $sum |w_i|=h D-2b$ under the sign condition. The positive weights sum to one. The negative part has mass $1-h$, which already implies $h<=1$. The same split as in Theorem 2 now gives true differences $L(x^k)$, so the two boxes contain their common midpoint. At zero errors the signs are strict and $h<1$. Continuity proves stability. The converse and uniqueness are proved on the next page.

== 4.1 Arbitrary boxes

For a polynomial $f$ of degree at most $N$ define
$ J(f)=eta min_([s,1]) f+(1-eta) min_([a,1]) f-max_([a,r]) f-2 sum_(k=1)^N e_k |f_k|. $
*Proposition 4.* A uniformly correct decision for the two closed classes and the prescribed errors exists exactly when some $f$ has $J(f)>0$.

*Proof.* Consider mixtures of a probability on $[s,1]$ with weight $eta$ and an arbitrary probability on $[a,1]$ with weight $1-eta$. These are admissible. Their moment set and the null moment set are compact and convex by weak compactness and continuity. Adding the error boxes preserves both properties. A correct classifier forces disjointness, hence strict linear separation. The separating functional integrates a polynomial. Atomic laws attain the three extrema, and each box costs $sum e_k |f_k|$, giving $J(f)>0$. Conversely every admissible alternative satisfies the same lower bound by integrating the two pointwise minima. A separating threshold therefore works on the entire class. #h(1fr) $square$

This criterion permits optimization over all degrees up to $N$. When a sign fails the Chebyshev upper bound is strictly unattainable.

#pagebreak()
== 4.2 When does the formula give the true maximum?

*Completion of Theorem 3.* Write $mu$ for the null law and $nu$ for the alternative. Put $t=nu([s,1])$. The entire bound is
$ t(1+D)-1 <= integral P dif nu <= integral P dif mu + 2b <= 1+2b. $
At $t=h$ all inequalities are equalities. Thus $mu$ lives on the contacts $P=1$ in $[a,r]$. Below $s$, $nu$ lives on $P=-1$, and above or at $s$ it is concentrated at $s$, by strict increase to the right of $r$.

Every root of $P$ lies strictly between $a$ and $r$ and is positive. The leading coefficient is positive. Expanding the product of linear factors therefore gives $"sgn"(p_k)=(-1)^(N-k)$ with no zero coefficients. Equality forces each raw moment of $nu$ minus that of $mu$ to equal $L(x^k)$, including coordinates of zero radius. Consequently the signed law $mu-nu+h delta_s$ integrates every polynomial $f$ of degree at most $N$ to $h f(s)-L(f)$. This law is supported on the grid. Testing the cardinal polynomials gives exactly $w_i$. Its two parts have disjoint contacts, forcing their signs and uniquely recovering both probability laws. #h(1fr) $square$

*Main criterion (consequence of Theorem 3).* For each node define
$ Q_i(u)=product_(j != i) (u+x_j)/(s-x_j), quad c_(i k)=[u^k]Q_i(u), quad A_k=(1+D)c_(0 k)-|p_k|. $
Then $A_k>0$ and the exact validity region of the formula is
#boxnote[$ sum_(k=1)^N A_k e_k <= 1. $]

*Proof.* By the cardinal product, $[x^k]ell_i(x)=ell_i(s)(-1)^(N-k)c_(i k)$. Hence $sigma_i w_i=|ell_i(s)|(h-2 sum_(k=1)^N e_k c_(i k))$. For $i<j$,
$ Q_i(u)-Q_j(u) = ((x_j-x_i)(s+u))/((s-x_j)(s-x_i)) product_(l != i,j) (u+x_l)/(s-x_l). $
Every coefficient is nonnegative. Thus the leftmost row imposes the strongest condition for any nonnegative error radii. Substituting $h$ gives the displayed inequality. Interpolation gives $|p_k|=sum_i |ell_i(s)| c_(i k)$ and $D=sum_i |ell_i(s)|$, so $A_k>=c_(0 k)>0$ since the product for $Q_0$ omits the only possible zero node. #h(1fr) $square$

The left side adds the individual error allowances with weights determined by the cutoffs and the number of moments. At or below one, some pair realizes the bound. Above one, every feasible pair has mass strictly below $h$. Weak compactness of the pair set and upper semicontinuity of mass on a closed tail ensure attainment of its true maximum. The formula does not compute that new maximum. The error coordinates here are raw powers. A change of polynomial basis generally changes a box into a correlated error set.

#pagebreak()
= 5. What three-time curvature can certify

Take a nonzero positive measure with support bounded below and Laplace transform $C$ finite for $t>0$. All logarithms here are natural unless the base is indicated. Define
$ Gamma(t) = frac(log(C(t)/C(2t)),log 2), quad M(t)=(log 2)/t Gamma(t), $
$ K(t) = 2 Gamma(t)-Gamma(2t)
= log_2 ((C(t)^2 C(4t))/(C(2t)^3)). $
The visible edge $m=inf "supp"(nu)$ obeys the following identity.

#boxnote[*Proposition 5 (dyadic loss).* For every $t>0$,
$ m=(log 2)/t (Gamma(t)-sum_(j=0)^infinity K(2^j t)/2^(j+1)). $
Every summand is nonnegative. If $K(2^j t)<=B$ for all $j>=0$, then $m>=(log 2)(Gamma(t)-B)/t$.]

*Proof.* Hölder gives convexity of $log C$. Thus the negatives of its secant slopes satisfy $M(t)>=M(2t)$. Also $-log C(t)/t$ tends to $m$. Indeed any interval $[m,m+delta]$ has positive mass, giving the lower bound on $C(t)$, while $C(t)<=C(u)exp(-m(t-u))$ for fixed $0<u<t$. Subtract at times $2t$ and $t$ to obtain $M(t) -> m$. Telescoping $M(t)-M(2t)=(log 2)K(t)/(2t)$ proves the result. #h(1fr) $square$

== 5.1 Why a rising exponent is insufficient

For $c>0$, take $C(t)=t^(-5) exp(-c sqrt(t))$. Positivity follows from the elementary Gaussian integral
$ exp(-c sqrt(t))=c/(2 sqrt(pi)) integral_0^infinity E^(-3/2) exp(-c^2/(4E)-t E) dif E $
and $t^(-5)=1/24 integral_0^infinity E^4 exp(-t E) dif E$. Multiplication convolves the positive measures. Their support reaches zero. Normalize at a positive time if a finite measure is needed. Here $Gamma(t)=5+c(sqrt(2)-1)sqrt(t)/(log 2)$ diverges while $M(t)$ tends to zero.

Multiplication by $exp(-d t)$ shifts the edge by $d>=0$ and leaves $K$ invariant. In particular $t^(-5)$ and $t^(-5) exp(-d t)$ both have $K=5$. Conversely $K$ can diverge even with a gap by shifting the stretched exponential above. A bound on all future curvatures is an additional theorem about a model. For every $B>5$ and finite list of positive times, small enough $c>0$ gives $K<B$ on the list by continuity at $c=0$, yet $K(t)$ eventually exceeds any bound.

#pagebreak()
= 6. A reproducible decision at three lags

Choose $a=0$, $r=1/2$, $s=3/4$, and $N=3$. The relevant polynomial is
$ P(x)=T_3(4x-1)=256x^3-192x^2+36x-1. $
It has $P(s)=26$. The exact threshold is $2/27$, or about 7.41%. The table gives two measures that agree through lag three.

#align(center)[#table(columns:6,align:center,stroke:0.4pt+rgb("b8cccc"),inset:6pt,
table.header([*Transfer*],[$0$],[$1/8$],[$3/8$],[$1/2$],[$3/4$]),
[Cutoff law],[$0$],[$4/9$],[$0$],[$5/9$],[$0$],
[Alternative],[$5/27$],[$0$],[$20/27$],[$0$],[$2/27$])]
The alternative at equality is itself gapped. For an explicit gapless example, use $1/54$ times a uniform law on $[3/4,1]$ as the entire outer measure in Section 3.1 and pad with common mass $11/24$. The endpoint zero can be avoided as explained there.

For equal errors $e_k=10^(-4)$, the coefficient cost is $484 e_k$. The signs in Theorem 3 hold and the threshold rises to $2621/33750$, about 7.77%. A promised 10% outer mass is therefore detectable. For a common radius $e$, $sum_(k=1)^3 c_(0 k)=196/5$ and $D=26$. The exact boundary is $e=5/2872$, where $h=49/359$. At $e_k=1/50$ the formula is strictly unattainable. The script checks both cases by rational arithmetic. For a promised 10% in the exact setting, the simple monomial test of Section 2 first separates at lag six.

== 6.1 Scope and related work

Chebyshev approximation and moment matching are classical tools. Wu and Yang use them for a different statistical target [1]. Lawrence develops convex duality for constraints on Euclidean spectra [2]. Positive mixtures of exponential relaxation rates, including stretched exponentials, have a long history [3]. The signed grid representation also occurs in optimal design [4]. In the monomial basis the functional $h f(s)-L(f)$ lies in the cone generated by signed contact evaluations exactly when the signs hold. Section 4.2 reduces this to one inequality and gives the two probability laws. No priority claim is made.

A direct sum with an unobserved gapless sector leaves every measured moment unchanged. A full operator gap requires, for example, a total family with a common positive lower edge, so the bounded spectral projection below it vanishes by density. No such family or visibility guarantee is derived here for Yang–Mills theory.

#text(size:9.5pt)[
*References* #linebreak()
#link("https://arxiv.org/abs/1504.01227")[[1] Y. Wu and P. Yang, _Chebyshev polynomials, moment matching, and optimal estimation of the unseen_, Annals of Statistics 47 (2019), 857–883.] #linebreak()
#link("https://arxiv.org/abs/2408.11766")[[2] S. Lawrence, _Model-free spectral reconstruction via Lagrange duality_, arXiv:2408.11766.] #linebreak()
#link("https://arxiv.org/abs/cond-mat/0609331")[[3] D. C. Johnston, _Stretched exponential relaxation arising from a continuous sum of exponential decays_, arXiv:cond-mat/0609331.] #linebreak()
#link("https://www.ism.ac.jp/editsec/aism/pdf/s10463-019-00736-0.pdf#page=4")[[4] H. Dette, V. B. Melas and P. Shpilev, _Ann. Inst. Stat. Math._ 73 (2021), 61–82, Thm. 1 (Elfving’s theorem).] #linebreak()
*Disclosure.* GPT-6.3 Astra via OpenAI Codex assisted with mathematics, code and writing. Gemini 4 Neon and Claude Opus 5.5 critiqued v0.2 and suggested the converse. Gemini computed the cubic boundary. See the Lean index for formal scope. Expert review and priority assessment remain open. Manuscript licensed under CC BY 4.0.
]
