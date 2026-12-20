#set document(title:"Loss of information on sparse networks of thin Wilson paths", author:"Nshipyard")
#set page(paper:"us-letter",margin:(x:0.94in,y:0.94in),
  header:[#text(size:8pt,fill:rgb("175661"))[NSHIPYARD #h(1fr) PREPRINT V1 / LATTICE GAUGE THEORY] #line(length:100%,stroke:0.4pt+rgb("8badad"))],
  footer:context [#text(size:8pt,fill:rgb("175661"))[REVISION 1  /  PARTIAL FORMALIZATION #h(1fr) #counter(page).display("1 / 1",both:true)]])
#set text(font:"Libertinus Serif",size:10.8pt)
#set par(justify:true,leading:0.61em)
#let teal=rgb("175661")
#show heading: set text(fill:teal,size:14pt)
#text(size:21pt,weight:"bold",fill:teal)[Loss of information on sparse networks of thin Wilson paths]
#v(5pt)
#text(size:13pt)[Nshipyard] #h(10pt) #text(size:10pt)[Research Director: Richardson Dackam] #h(1fr) #text(size:10pt)[Unrefereed manuscript]
#v(6pt)

*Abstract.* Conditional independence on selected private links gives an explicit bound on the joint distribution of many path products. It holds with a signed preparation at the cost of its absolute normalization ratio. The estimate distinguishes thin-path observations from complete boundary data.

= 1. A conditioning criterion

Let $G$ be a compact connected Lie group with a bi-invariant Riemannian metric of diameter $R$. On a finite periodic lattice use a Wilson measure with density proportional to $exp(-beta sum_p V_p)$ against product Haar, for smooth fixed real plaquette potentials and $beta>0$. Take $M$ ordered path products fixed before sampling. Mark at least $n>=1$ links on each path, each traversed exactly once across the whole array, counting either orientation. No plaquette may contain two marked links. Let $W$ be an integrable real preparation measurable off the marks, $f=bb(E) W>0$, $K=bb(E)|W|/f$.

Given the unmarked links the marked variables are independent. Each has Haar density proportional to $exp(-beta V)$, with $V$ a sum of incident potentials. Use normalized Haar throughout. Let $B$ bound its oscillation and $C>0$ bound $|X^2 V|$ for unit invariant directions $X$, uniformly over backgrounds. Such constants follow from compactness and bounded incidence. Put
$ q^2=(R^2 beta C)/(2+R^2 beta C). $
*Theorem.* For any measurable detector $|F|<=1$ of the $M$ products,
$ |bb(E)(W F)/f-integral F dif "Haar"^M| <= K M exp(B beta/2) q^(n-1). $
The signed left functional need not define a probability on every link observable.

= 2. A one-link estimate

Fix the background and use expectation for its conditional distribution. Integrate an invariant derivative on the compact group, first on the density and then on its first derivative. This gives
$ bb(E)(beta X V)=0, quad bb(E)((beta X V)^2)=beta bb(E)(X^2 V)<=beta C. $
For a nontrivial irreducible unitary representation $pi$ and a unit vector $v$ put $w=bb(E) pi(U)v$. Differentiating along $exp(t X)U$ and integrating by parts yields
$ norm("d"pi(X)w)^2=norm(bb(E)[beta X V (pi(U)v-w)])^2 <= beta C(1-norm(w)^2). $
Follow a minimizing geodesic from identity to $g$. Bi-invariance makes it a one-parameter subgroup segment, so $norm(pi(g)w-w)^2<=R^2 beta C(1-norm(w)^2)$. Its Haar average on the left is $2 norm(w)^2$, since the representation has no invariant vectors. This proves the bound $norm(w)<=q$. Inverting a link takes the Fourier matrix to its adjoint and preserves the bound.
#pagebreak()
= 3. From one path to all detectors

One marked density has supremum at most $exp(beta B)$ and hence $L^2$ norm at most $exp(beta B/2)$. By the Peter–Weyl decomposition, convolution with each further marked law contracts the mean-zero part in $L^2$ by at most $q$. The frozen connectors act by isometries. Thus the conditional density of one product differs from one by at most $exp(beta B/2)q^(n-1)$ in $L^1$, by Cauchy–Schwarz.

The conditional joint law factors. Telescope its product against Haar one factor at a time. The untouched factors integrate to one, so the integral absolute error is at most $M$ times the single error. Integrating against $W/f$ now costs $K$. This proves the theorem for a detector chosen using the entire array of path readings.

= 4. Refinement and failure tests

Keep the group, metric, dimension and bounds $B,C$ fixed across lattices. Write $s=log(1/a)$ for lattice spacing $a$ in fixed units. Suppose $beta=O(s)$, $log(K M)=O(s)$, and $n/s^2 arrow.r infinity$. Since $log q <= -1/(2+R^2 beta C)$, the bound tends to zero. These are explicit growth conditions. A small signed denominator can destroy the estimate.

On a regular spatial grid of integer stride $b>=4$ dividing the period, mark the interior $b-2$ links of every straight coarse edge, omitting the first and last link. Choose each unoriented edge once. Collinear links cannot share a unit face, parallel lines are separated by at least $b$, and perpendicular marked segments stay away from their junctions. Two cuts separated by more than one lattice unit in either temporal direction can both be used. For example, along compatible periods, $b$ of order $s^3$ works with a path count and $K$ at most polynomial in $1/a$ even though $a b$ vanishes.

*Adversarial examples.* Reading one path twice gives an output supported on the diagonal. Its distance from two independent Haar readings is maximal for a positive-dimensional group even if its marginal is exactly Haar. This violates privacy of the marks. A weight proportional to an indicator of the path product belonging to a half-Haar set can likewise maintain an order-one discrepancy for an exactly Haar product. This violates measurability off the marks.

*Comparison.* S. Chatterjee, #link("https://arxiv.org/abs/2006.16229")[A probabilistic mechanism for quark confinement], §12, Lemmas 12.1–12.3, uses conditional factorization and representation contraction. Here a derivative bound gives one rate for all nontrivial representations. The simpler Haar minorization gives $2 K M (1-exp(-beta B))^n$ by coupling each mark independently to Haar with probability $exp(-beta B)$. For $beta=s$, $B>0$ and $n$ of order $s^3$, that estimate alone fails to imply decay.

*Scope.* The proof gives no such erasure for thickened paths, a complete cut, or sources sharing the marked links. Loss in this particular observation does not exclude low-energy states. The harmonic analysis input is the classical Peter–Weyl theorem for compact groups.

#block(fill:rgb("edf5f3"),inset:10pt,width:100%)[#text(size:9.5pt)[*Formal scope.* Strip.lean checks the scalar rearrangement in §2 and auxiliary scalar inequalities. Conditional laws, harmonic analysis and the continuum limit remain informal.

*Disclosure.* GPT-6.3 Astra via OpenAI Codex assisted with mathematical reasoning, counterexamples, Lean code and drafting. Independent review is pending. Priority is unresolved.]]
