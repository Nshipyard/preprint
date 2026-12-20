#set document(title:"Almost constant modulus in a soft spectral band", author:"Nshipyard")
#set page(paper:"us-letter",margin:(x:0.94in,y:0.94in),
  header:[#text(size:8pt,fill:rgb("175661"))[NSHIPYARD #h(1fr) PREPRINT V1 / REVERSIBLE MARKOV OPERATORS] #line(length:100%,stroke:0.4pt+rgb("8badad"))],
  footer:context [#text(size:8pt,fill:rgb("175661"))[VERSION 1  /  PARTIAL FORMALIZATION #h(1fr) #counter(page).display("1 / 1",both:true)]])
#set text(font:"Libertinus Serif",size:10.8pt)
#set par(justify:true,leading:0.61em)
#let teal=rgb("175661")
#show heading: set text(fill:teal,size:14pt)
#text(size:21pt,weight:"bold",fill:teal)[Almost constant modulus in a soft spectral band]
#v(5pt)
#text(size:13pt)[Nshipyard] #h(10pt) #text(size:10pt)[Research Director: Richardson Dackam] #h(1fr) #text(size:10pt)[Unrefereed manuscript]
#v(6pt)

*Abstract.* We give a sufficient condition for the full energy band $(0,m)$ for each fixed $m>0$ to contain unit vectors whose squared densities approach equilibrium in total variation. A real Gaussian superposition, clipping and projection allow a conclusion about the whole interval even when individual soft modes can be highly concentrated.

= 1. Hypotheses and conclusion

Consider a sequence of probability spaces with reversible Markov operators $T=exp(-tau H)$ on real $L^2$, with fixed $tau>0$, nonnegative self-adjoint $H$ and only constants fixed. Let $z_i$ be finite families of real functions, varying with the sequence. Define
$ w=sum_i z_i^2, quad Gamma_(i j)=⟨z_i,z_j⟩, quad D=sum_i ⟨z_i,(I-T)z_i⟩. $
Assume $epsilon=norm(w-1)_1 arrow.r 0$, $lambda=norm(Gamma)_"op" arrow.r 0$ and $D arrow.r 0$. For example, the last condition follows if the family lies below energies tending to zero and the first condition holds.

*Proposition.* For each fixed $m>0$, eventually the projection $P=bold(1)_((0,m))(H)$ contains a real unit vector $v$ in its range with $norm(v^2-1)_1 arrow.r 0$. In particular any measurable event carrying half its squared mass must have equilibrium probability at least $1/2-o(1)$. Events may be chosen after seeing the vector.

= 2. Randomization followed by clipping

Take independent standard real normals $g_i$ and put $Z=sum_i g_i z_i$. For $b>0$ let $f$ be $Z/b$ clipped to $[-1,1]$. Expectation below is over the normals. Where $w>=1/2$ the conditional Gaussian density of $Z$ is bounded by $1/sqrt(pi)$. The complement has probability at most $2 epsilon$. Consequently
$ bb(E)(1-norm(f)_2^2)<=2epsilon+2b/sqrt(pi). $
The scalar map $g arrow.r integral f$ is odd and Lipschitz with constant $sqrt(lambda)/b$. Indeed the $L^2$ difference of uncut sums is at most $sqrt(lambda)$ times the Euclidean coefficient distance. The Gaussian Poincaré inequality therefore gives
$ bb(E)(integral f)^2 <= lambda/b^2, $
where the left side means the expectation of the squared spatial mean. This classical inequality follows by expanding a smooth function in normalized Hermite polynomials. Each nonconstant coefficient contributes its square to the variance and its square times its total degree to the gradient integral. Smooth approximation extends the estimate to Lipschitz functions.
#pagebreak()
= 3. Projection and normalization

For a simple function on cells $A_i$, the Markov form is half the average squared difference with weights $⟨bold(1)_(A_i),T bold(1)_(A_j)⟩$. These nonnegative weights have equilibrium marginals. The resulting Lipschitz estimate extends by $L^2$ approximation since $I-T$ is bounded. Clipping is $1/b$-Lipschitz as a function of the original sum. Independence gives
$ bb(E)⟨f,(I-T)f⟩<=D/b^2. $
The complement of the band consists of the constant part and energies at least $m$. Hence
$ bb(E) norm(f-P f)_2^2<=lambda/b^2+D/(b^2(1-exp(-tau m))). $
Set $c=lambda+D/(1-exp(-tau m))$ and take $b=c^(1/3)$ once $c>0$, which holds eventually since the Gram trace tends to one. The sum of the bounds is $2 epsilon+(1+2/sqrt(pi))c^(1/3)$. Both errors are nonnegative, so some deterministic realization makes their sum tend to zero. For this choice $norm(P f)_2 arrow.r 1$. With $v=P f/norm(P f)_2$, the triangle inequality gives $norm(v-f)_2 arrow.r 0$. Thus
$ norm(v^2-1)_1<=2 norm(v-f)_2+1-norm(f)_2^2 arrow.r 0. $
For an event $A$ the error in its mass and that on its complement are opposite. Each absolute error is bounded by the integral absolute discrepancy on its own set. Adding yields a uniform event bound of half the displayed discrepancy.

= 4. What gaplessness alone misses

Let the equilibrium space be a single bit with probability $p$ for one, and take $T=(1-alpha)I+alpha Pi$ where $Pi$ redraws from equilibrium and $0<alpha<1$. As $alpha$ tends to zero the only positive energy $-log(1-alpha)/tau$ tends to zero. Yet the only real unit eigenvectors, up to sign, are the centered bit divided by $sqrt(p(1-p))$. Their squared mass on the rare state equals $1-p$. Letting $p$ tend to zero disproves a universal footprint conclusion based solely on the slow rate. A rank-one soft family cannot have both trace near one and vanishing Gram norm.

Conversely take many independent unbiased bits with independent refresh probability tending to zero. For $N$ bits let $z_i$ be the corresponding signs divided by $sqrt(N)$. Then $w=1$, $lambda=1/N$ and $D=alpha$. The hypotheses hold, and a single sign already gives a flat witness.

The method allows clipping to move a vector out of a narrow source band before projecting back to the full interval. It supplies an existence statement. A Wilson application would require a delocalized family with these three estimates under the same scaling limit and a valid Markov representation.

*Related work.* Compare Lee, Oveis Gharan and Trevisan, #link("https://arxiv.org/abs/1111.1055")[§4.1], on random projections of spectral embeddings. Classical hyperplane rounding also recovers our conclusion with a balance estimate and spectral projection. See PRIOR_ART.md. We claim no priority.

#block(fill:rgb("edf5f3"),inset:10pt,width:100%)[#text(size:9.5pt)[*Formal scope.* Footprint.lean checks the event discrepancy estimate and a scalar norm transfer. The Gaussian and spectral arguments and construction of a physical family remain outside Lean.

*Disclosure.* GPT-6.3 Astra via OpenAI Codex assisted with mathematical reasoning, counterexamples, Lean code and drafting. Independent review is pending.]]
