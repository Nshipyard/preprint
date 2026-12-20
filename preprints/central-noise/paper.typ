#set document(title:"Independent link noise preserves a critical SU(2) correlation", author:"Nshipyard")
#set page(paper:"us-letter",margin:(x:0.94in,y:0.94in),
  header:[#text(size:8pt,fill:rgb("175661"))[NSHIPYARD #h(1fr) PREPRINT V1 / LATTICE GAUGE THEORY] #line(length:100%,stroke:0.4pt+rgb("8badad"))],
  footer:context [#text(size:8pt,fill:rgb("175661"))[20 DECEMBER 2026  /  PARTIAL FORMALIZATION #h(1fr) #counter(page).display("1 / 1",both:true)]])
#set text(font:"Libertinus Serif",size:10.7pt)
#set par(justify:true,leading:0.63em)
#let teal=rgb("175661")
#show heading: set text(fill:teal,size:14pt)
#text(size:21pt,weight:"bold",fill:teal)[Independent link noise preserves a critical SU(2) correlation]
#v(5pt)
#text(size:13pt)[Nshipyard] #h(10pt) #text(size:10pt)[Research Director: Richardson Dackam] #h(1fr) #text(size:10pt)[Unrefereed preprint]
#v(6pt)

*Abstract.* A central noise kernel scales a disjoint plaquette covariance by an explicit positive factor. We construct a positive analytic finite-range gauge weight whose plaquette correlations dominate critical planar Ising correlations. The example isolates a limitation of any argument based solely on the final noise step in a blocking transformation.

= 1. A fixed noise step

For SU(2) write $tau(U)="tr"(U)/2$. Given any random link field $Q$, set $V_e=N_e Q_e$, with independent noise variables independent of $Q$ and density proportional to $exp(kappa tau(N))$ against normalized Haar for fixed $kappa>0$. Use the inverse of $V_e$ for the reverse orientation. Conjugation symmetry and Schur's lemma give $bb(E)N=r I$, where
$ r=(integral tau(g) exp(kappa tau(g)) dif g)/(integral exp(kappa tau(g)) dif g). $
Pairing $g$ with $-g$ gives $r>0$ and full support gives $r<1$. Inverse noise has the same mean. Integrating one link at a time around a simple plaquette gives conditional mean $r^4 tau(Q_P)$. For disjoint plaquettes $P,R$, conditional independence therefore gives the exact identity
$ "Cov"(tau(V_P),tau(V_R))=r^8 "Cov"(tau(Q_P),tau(Q_R)). $
At fixed strength this positive factor leaves the exponential rate unchanged. A backtracking path has product identity before and after noise, so counting its length in this formula would be incorrect. At $kappa=0$ the multiplier vanishes.

= 2. A link field with a slow channel

Use free boxes in a four-dimensional lattice. Draw a square graph in coordinates three and four with vertices $(2i,2j)$. At the midpoint of each graph edge $e$ place a plaquette in directions one and two with a common transverse basepoint. These plaquettes use mutually disjoint links. Under product Haar their normalized traces $x_e$ are independent and symmetric. The Haar angle density $2 sin^2(theta)/pi$ on $[0,pi]$ gives even moments $binom(2k,k)/((k+1)4^k)$ by integration.

Set
$ p(x)=(15x-10x^3+3x^5)/8, quad v=bb(E)p(x)^2=15709/32768, quad c=bb(E)[x p(x)]=175/512. $
The derivative $15(1-x^2)^2/8$ and endpoint values show $|p|<=1$. Take $t=sqrt(2)-1$ and $alpha=sqrt(t/v)<1$. Weight the Haar law of $Q$ by the product over graph vertices $i$ of
$ W_i=1/2 sum_(s in {1,-1}) product_(e "incident to" i) (1+alpha s p(x_e)). $
Every factor is strictly positive and gauge invariant. Its logarithm is real analytic and the interaction has bounded range. The construction singles out a plane and a two-step grid.
#pagebreak()
= 3. Integrating the hidden spins

Expand the sum at each vertex as an independent uniform sign $s_i$. Integrating the shared edge between vertices $i,j$ yields $1+t s_i s_j$. These are the square-lattice Ising weights at criticality since $t=tanh(J_c)$. Conditional on the signs the plaquettes remain independent, and symmetry gives
$ bb(E)[x_e mid s]=(alpha c(s_i+s_j))/(1+t s_i s_j)=(alpha c)/(1+t) (s_i+s_j). $
Indeed opposite signs make the numerator zero. The unconditional mean is zero by global spin flip. For two horizontal graph edges offset by $(n,n)$, the covariance is $(alpha c/(1+t))^2$ times the sum of the four spin correlations between their endpoints.

Each term is nonnegative by expanding the product of edge weights and retaining even powers after spin averaging. Two terms are diagonal correlations. In the infinite-volume critical planar Ising state these are asymptotic to a positive constant times $n^(-1/4)$ by the classical diagonal correlation formula. Use free boxes tending to the full plane and take a local weak subsequence for the compact link variables. The conditional identity passes to this limit. Consequently the noisy plaquette covariance for large $n$ is at least
$ C r^8 n^(-1/4) $
for some $C>0$ independent of $n$. Fixed positive noise strength can make the amplitude extremely small while preserving this lower bound.

= 4. Limitations and checks

Odd time planes through edge midpoints separate vertex factors into reflected halves on symmetric boxes. For functions of links internal to one closed half, condition on spatial links lying in the plane. The two halves then integrate separately with identical reflected factors, giving a squared modulus in the reflection form. This argument only addresses those site reflections in the input model.

The example has a deliberately designed action. It does not describe isotropic Wilson equilibrium or its renormalized prediction field. A different input law can already cluster exponentially. Moreover a sequence of noise strengths tending to zero need not preserve a nonzero continuum amplitude. The fixed-strength identity cannot decide this limit.

*Ising input.* D. Chelkak, C. Hongler and K. Izyurov, #link("https://arxiv.org/abs/1202.2838")[_Conformal invariance of spin correlations in the planar Ising model_], discussion of Wu's full-plane diagonal asymptotic.

#block(fill:rgb("edf5f3"),inset:10pt,width:100%)[#text(size:9.5pt)[*Formal scope.* Lean checks the channel, edge moments and covariance reduction given the single-block mean, and propagates a supplied spin bound. The gauge law, Haar inputs, Ising limit and reflection argument remain informal.

*Disclosure.* OpenAI Codex assisted with reasoning, counterexamples, Lean proofs and drafting. Independent review is pending. No priority claim is made.]]
