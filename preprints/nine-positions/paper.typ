#set document(title:"A nine-position contrast test from short SU(2) loop traces", author:"Nshipyard")
#set page(paper:"us-letter",margin:(x:0.94in,y:0.94in),
  header:[#text(size:8pt,fill:rgb("175661"))[NSHIPYARD #h(1fr) PREPRINT V1 / LATTICE GAUGE THEORY] #line(length:100%,stroke:0.4pt+rgb("8badad"))],
  footer:context [#text(size:8pt,fill:rgb("175661"))[20 DECEMBER 2026  /  PARTIAL FORMALIZATION #h(1fr) #counter(page).display("1 / 1",both:true)]])
#set text(font:"Libertinus Serif",size:10.9pt)
#set par(justify:true,leading:0.64em)
#let teal=rgb("175661")
#show heading: set text(fill:teal,size:14pt)
#text(size:21pt,weight:"bold",fill:teal)[A nine-position contrast test from short SU(2) loop traces]
#v(5pt)
#text(size:13pt)[Nshipyard] #h(10pt) #text(size:10pt)[Research Director: Richardson Dackam] #h(1fr) #text(size:10pt)[Unrefereed preprint]
#v(6pt)

*Abstract.* We study observations on two spatial cuts of a periodic SU(2) lattice. A fixed set of short traces per site leaves at most eight relative center twists. This bounds the pointwise rank of a conditional Gram matrix. Comparing nine real sources with their coherent pairwise sums forces an observable contrast whenever the integrated Gram matrix is well conditioned.

= 1. What the traces retain

Use two copies of a periodic cubic lattice of side at least four and product Haar measure $nu$ on all links of both cuts. Write $tau="tr"/2$. At each vertex $x$ take the three forward plaquettes $P_(x i)$ in cyclic coordinate planes. Record their normalized traces, the three traces of $P_(x i) P_(x j)^(-1)$ for $i<j$, and on each forward edge $e:x arrow.r y$ the nine traces of
$ P_(x i) U_e P_(y j)^(-1) U_e^(-1). $
This uses 33 traces per site per cut, each of length at most ten. The full array grows with the volume.

Represent a plaquette by a unit quaternion with scalar part $s_(x i)$ and imaginary part the $i$th column of $B_x$. Almost surely each $B_x$ is invertible and each $s_(x i)$ nonzero. Indeed, at one site condition on all links except a distinct private outer link of each plaquette. The three holonomies are then independent Haar. Their imaginary parts have densities. Take a finite union over sites.

If two arrays agree, the pair traces give equal Gram matrices, whence $O_x=B'_x B_x^(-1)$ is orthogonal. The mixed traces give
$ "Ad"(U'_e)=O_x "Ad"(U_e) O_y^top. $
The determinants of $O_x$ agree on a connected cut. Multiply all frames by that common sign and lift the resulting rotations to SU(2) elements $g_x$. Then $U'_e=z_e g_x U_e g_y^(-1)$ for signs $z_e$. Every plaquette product of signs is positive because $s_(x i)!=0$. On the universal cover multiply signs along paths from a base vertex. Face flatness gives path independence, and descent leaves just the three period signs. Conversely seam flips and gauge transformations preserve all recorded traces.

= 2. The conditional rank

Let $a_i$, $0<=i<=8$, be real, gauge-invariant, unit $L^2(nu)$ amplitudes invariant under simultaneous matching twists of the two cuts. These hypotheses arise for reflection-related halves after integrating the interiors when the insertions have the same symmetry. Define $R_(i j)=integral a_i a_j dif nu$ and assume $R_(i j)>-1$ for distinct indices.
#pagebreak()
Averaging a product over the first cut's eight twists gives its conditional expectation on the observed array. Indeed the average is invariant on each generic fiber by simultaneous invariance, and integrates correctly against any recorded test by Haar invariance. Measurability follows by first using continuous invariant functions on the compact orbit space and then $L^1$ approximation. On the generic set the orbit map into the array is injective with measurable inverse, by restriction to a countable union of compact sets where all relevant determinants and traces are bounded away from zero.

Thus $M_(i j)=sum_z a_i(z Y)a_j(z Y)/8$ has rank at most eight pointwise and integral $R$. The observed single and coherent pair densities relative to the pushed forward Haar law are
$ p_i=M_(i i), quad q_(i j)=(p_i+p_j+2M_(i j))/(2+2R_(i j)). $
Let $delta$ be the largest $L^1$ distance between a pair density and either constituent.

*Proposition.* If $R$ is invertible, then $450 delta norm(R^(-1))_infinity >= 1$, with maximum row sum norm.

*Proof.* Each $norm(p_i-p_0)_1<=2 delta$. For off-diagonal entries subtract $R_(i j)p_0$ and write the difference as
$ (1+R_(i j))(q_(i j)-p_i)+(R_(i j)+1/2)(p_i-p_0)-(p_j-p_0)/2. $
Its integral absolute value is at most $6 delta$. Summing the nine diagonal and 72 remaining bounds costs $450 delta$. Pointwise choose a kernel vector of $M$ of maximum norm one. Apply $R^(-1)(p_0 R-M)$ to this vector. The resulting norm is $p_0$, bounded by the inverse norm times the sum of absolute entry errors. Integration proves the result without a measurable choice of kernel vector.

= 3. What the test can distinguish

If in a prescribed limit $R_(i j)$ tends to $exp(-m K^2 (i-j)^2/2)$ with fixed $K>0$ and $m>0$, the limiting matrix is positive definite. Its quadratic form integrates a squared trigonometric polynomial against a strictly positive Gaussian density. Hence the contrast stays positive. For $m=0$ the normalized pair and constituent vectors have inner product $sqrt((1+R_(i j))/2)$ tending to one. Cauchy–Schwarz bounds the density distance by twice their vector distance, so $delta$ vanishes. This dichotomy assumes the limiting law.

*Failure control.* Eight orthogonal constant vectors in eight dimensions have constant single and pair densities. One can realize them by eight distinct sign characters on a uniform relative twist. In that case the contrast vanishes with identity mean Gram matrix. Randomly mixing sources also loses the cross term.

#block(fill:rgb("edf5f3"),inset:10pt,width:100%)[#text(size:9.5pt)[*Formal scope.* Lean proves the frame identities and the contrast bound given the density identities and rank-eight factorization. Generic orbit reconstruction, conditional averaging and the scaling limit remain informal.

*Disclosure.* OpenAI Codex assisted with reasoning, counterexamples, Lean proofs and drafting. Independent review is pending. No priority claim is made.]]
