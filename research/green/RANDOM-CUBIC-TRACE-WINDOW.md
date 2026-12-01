# Random cubic graphs over binary fields

Let \(K=\mathbf F_{2^m}\), \(m\ge2\), and \(q=2^m\). Independently choose \(u_i\) uniformly from \(K^\times\) and \(b_i\) uniformly from \(K\), for \(1\le i\le n\). Fix offsets \(z_i\) and an exponent \(e\ge0\). Let \(P\) be the probability that the union of the individual graph self-sumsets of \(x\mapsto u_i x^3+b_i x^{2^e}+z_i\) contains every \((h,y)\) with \(h\ne0\). Put
\[
  H=\{h^{2^{e+m}-3}:h\in K^\times\},\qquad M=q|H|,\qquad \mu=M2^{-n}.
\]
Then \(1-\mu\le P\le(1+\mu)^{-1}\). In particular, for each integer \(t\ge0\), \(2^{n+t}\le M\) implies \(P\le2^{-t}\), and \(M2^t\le2^n\) implies \(1-P\le2^{-t}\). The transition has bounded width around \(\log_2 M\) for both parities of \(m\), uniformly in \(e\) and the offsets. [Coverage bounds](random-cubic-trace-window/Green51RandomCubicCoverageWindow.lean) · [Dyadic transition](random-cubic-trace-window/Green51TwoCoefficientThreshold.lean)

An uncovered point exists exactly when some \((s,t)\in H\times K\) satisfies all \(n\) equations
\[
  \operatorname{Tr}((b_i/u_i)s+t/u_i)=1+\operatorname{Tr}(1).
\]
The change of variables \((u_i,b_i)\mapsto(1/u_i,b_i/u_i)\) preserves the uniform distribution on \(K^\times\times K\). Each cell satisfies a single row with probability \(1/2\). Two distinct cells satisfy a common row with probability at most \(1/4\) by additive-character orthogonality. The number of surviving cells therefore has mean \(\mu\) and second moment at most \(\mu+\mu^2\). Markov's inequality and Cauchy–Schwarz on the positive support give the two probability bounds. [Trace equations](random-cubic-trace-window/Green51PhysicalTraceConstraints.lean) · [Two-cell count](random-cubic-trace-window/Green51BinaryTraceFibres.lean) · [Second moment](random-cubic-trace-window/Green51PuncturedTraceMoments.lean)

Direct finite checks compared the trace test with 240,096 literal graph-sum memberships in fields of orders 4, 8 and 16. They also tested 91,920 distinct cell pairs and the two probability bounds on 26 exact distributions, covering 7,051,301 labelled families. The earlier [prescribed-leading-coefficient theorem](RANDOM-FROBENIUS-SHEAR-COVERS.md) treats odd \(m\) with fixed \(u_i\). The present probability averages both coefficient families. The unrestricted Green 51 problem remains open.

Independent qualification checked 276 notebook source hashes and 279 kernel objects. There were 218 prior dependency-closed receipts and 61 fresh checks, including both pinned host modules and the literal comparison. The 8 new modules matched independently compiled objects byte for byte. All 20 new declarations and 909 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51TwoCoefficientThreshold
~~~
