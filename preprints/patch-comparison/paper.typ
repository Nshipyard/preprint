#set document(title:"Orientation grouping in a stationary patch comparison", author:"Nshipyard")
#set page(paper:"us-letter",margin:(x:0.94in,y:0.83in),
  header:[#text(size:8pt,fill:rgb("175661"))[NSHIPYARD #h(1fr) PREPRINT V1 / FINITE-SIZE CRITERIA] #line(length:100%,stroke:0.4pt+rgb("8badad"))],
  footer:context [#text(size:8pt,fill:rgb("175661"))[REVISION 1  /  PARTIAL FORMALIZATION #h(1fr) #counter(page).display("1 / 1",both:true)]])
#set text(font:"Libertinus Serif",size:10.5pt)
#set par(justify:true,leading:0.56em)
#let teal=rgb("175661")
#show heading: set text(fill:teal,size:14pt)
#text(size:21pt,weight:"bold",fill:teal)[Orientation grouping in a stationary patch comparison]
#v(5pt)
#text(size:13pt)[Nshipyard] #h(10pt) #text(size:10pt)[Research Director: Richardson Dackam] #h(1fr) #text(size:10pt)[Unrefereed manuscript]
#v(6pt)

*Abstract.* For single-link conditional refreshes on a periodic four-dimensional lattice we derive a weighted finite-size criterion. Grouping the conflicting pairs by orientation reduces the asymptotic sufficient threshold for a sine patch by a factor of twelve relative to charging each plaquette conflict separately on the same patch. The criterion requires a separate lower bound on the stationary variance ratio.

= 1. A criterion with explicit overlap costs

Take one positively oriented representative per link and the usual plaquette action. Work in real $L^2$, or take real parts in pair estimates. Write $h_e=I-Q_e$ where $Q_e$ integrates link $e$ conditionally on all others in the Wilson law. Put $H=sum_e h_e$, $H_mu=sum_(e parallel mu) h_e$ and $E=⟨F,H F⟩$ for a square integrable centered function $F$. A translated patch $z$ contains $V$ links per orientation. Let $Q_z$ integrate those links jointly. Take nonnegative weights supported there with $sum_z w_(z e)=S$ and $sum_z w_(z e)^2=n$ independent of $e$. Define
$ B_z=sum_e w_(z e) h_e, quad A=sum_z norm(B_z F)^2, quad kappa= (V E)/(sum_z norm((I-Q_z) F)^2). $
Take $E>0$. Then the denominator is positive for patches covering the links. Since $B_z Q_z=0$, Cauchy–Schwarz applied to $S E=sum_z ⟨(I-Q_z)F,B_z F⟩$ gives $(S^2/V) kappa E<=A$.

Two distinct links conflict if they share a plaquette. For all conflicts assume the overlaps $sum_z w_(z e)w_(z f)$ equal $p$ across orientations and $s$ within orientations, $0<s<=p$. On other distinct pairs assume the corresponding upper bounds, allowing $s+delta$ for collinear neighbors, $delta>=0$. Then
$ ((S^2/V) kappa-(n-s+2delta)) E <= (3p+s)/4 norm(H F)^2. $

*Proof.* Nonconflicting links are conditionally independent given the others because the density has no joint factor. Their projections commute. Thus $⟨h_e F,h_f F⟩$ is nonnegative for these pairs. Conflicting pairs need no sign assumption because their coefficients match exactly. In expanding $A$, replace nonconflicting overlaps by their bounds and charge each exceptional pair by $delta(norm(h_e F)^2+norm(h_f F)^2)$. Their degree is two. Keeping the diagonal correction yields
$ A <= p norm(H F)^2-(p-s)sum_mu norm(H_mu F)^2+(n-s+2delta) E. $
Use $4 sum_mu norm(H_mu F)^2>=norm(H F)^2$ and the lower estimate. A strictly positive uniform coefficient on the left for all centered $F$ excludes spectrum of $H$ in a corresponding open interval by the spectral theorem.
#pagebreak()
= 2. Checking the sine patch

Fix $R>=2$, $theta=pi/(R+1)$, $c=cos theta$, and put
$ u_i=sqrt(2/(R+1)) sin(i theta) quad (1<=i<=R), quad v_i=(u_i+u_(i+1))/sqrt(2+2c), $
extending $u$ by zero. Index each link by its initial vertex relative to the patch translation. Use $v$ (indices zero through $R$) in the link direction and $u$ in the three transverse directions. Assume periods larger than twice the patch diameter. The sum of squared weights is one and $V=(R+1)R^3$. The nearest overlap of $u$ is $c$ by the sine recurrence. Thus parallel conflicts cost $s=c$. Perpendicular links sharing a vertex give two mixed overlaps each equal to $(1+c)/sqrt(2+2c)$, giving $p=(1+c)/2$.

Symmetric unimodal sequences are positive sums of indicators of centered intervals, so their cross-correlations decrease with distance from alignment. For $u$ the lag-two overlap is
$ C_2=2c^2-1+2sin^2(theta)/(R+1)<=c^2. $
Indeed apply the sine recurrence inside the sum, correcting the missing endpoint by $u_R^2$. For $v$ the lag-one correlation is $(2c+1+C_2)/(2+2c)=c+delta$ with $delta=sin^2(theta)/((R+1)(1+c))$. Writing $C_j=sum_i u_i u_(i+j)$, at lag two the numerator is $c+2C_2+C_3<=2c+2c^2$. For parallel links any transverse displacement costs at most $c$. For perpendicular links the mixed correlations peak at the two adjacent offsets since the centers differ by half a step. This checks all the required bounds.

The sine sum gives $sum_i u_i=sqrt(2/(R+1)) cot(theta/2)$ and $sum_i v_i=2 sum_i u_i/sqrt(2+2c)$. Hence $S^2/V arrow.r (8/pi^2)^4$. The sufficient threshold on $R^2 kappa$ tends to
$ pi^2/(2(8/pi^2)^4) approx 11.43. $
*Baseline derivation.* Compare $A$ directly with $norm(H F)^2$. Each nonconflict has overlap at most one and nonnegative product. For a conflict of overlap $a$, bound the excess by $(1-a)(norm(h_e F)^2+norm(h_f F)^2)$ per unordered pair. Each link has six parallel and twelve perpendicular conflicts, hence total penalty coefficient $6(1-c)+12(1-p)=12(1-c)$. This yields the limiting sufficient threshold $137.18$ (rounded). Grouping costs $1-c+2delta$ with $delta=(1-c)/(R+1)$. The factor twelve compares limiting sufficient thresholds for these two estimates only. It says nothing about the size of the actual spectral gap.

= 3. Scope and a failure test

For independent links take $F$ depending on one link with mean zero. Then $H F=F$, $kappa=1$ and $A=n E$. This checks the diagonal normalization. At $R=3$, removing $n-s$ in the orientation estimate would require $1<=c+2delta$, false since $2delta=(1-c)/2$. If the variance ratio only controls a restricted family, a spectral conclusion on the full space does not follow. Also $H$ updates spacetime links and is distinct from the physical Hamiltonian. Neither a uniform Wilson ratio nor physical-time comparison is established here.

*Related method.* Lemm and Xiang, §§3.2–3.4, already use translated squares, overlap classes and a degree-two correction. Here opposite plaquette edges can conflict despite disjoint endpoints. We keep their coefficient inside the orientation squares and use joint conditional variance for the lower bound. See #link("https://arxiv.org/abs/2112.07756")[arXiv:2112.07756].

#block(fill:rgb("edf5f3"),inset:10pt,width:100%)[#text(size:9.5pt)[*Formal scope.* Patch.lean proves the scalar orientation reduction from the upper, lower and four-direction estimates. Projection geometry and asymptotics remain informal.

*Disclosure.* GPT-6.3 Astra via OpenAI Codex assisted with mathematical reasoning, counterexamples, Lean code and drafting. Independent review is pending. Priority is unresolved.]]
