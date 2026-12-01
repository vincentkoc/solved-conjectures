# The optimal Crane–Kedlaya parameter in the alternating group

Fix a point \(x\) and a subset \(I\) of \(n\) letters. The model family consists of even permutations \(\pi\) with \(\pi(x)\in I\) and \(\pi(I)\cap I=\varnothing\). For every \(n\ge6\), its largest size over all \(I\) occurs exactly when \(x\notin I\) and
\[
 |I|=s=\left\lfloor\frac{\sqrt{32n+24}+3}{8}\right\rfloor.
\]
Every fixed point admits such a set. At \(n=5\), sizes one and two both give twelve permutations when \(x\notin I\). [Finite upper bound, equality and witnesses](Green4MaximalAlternatingSets.lean.in)

For a nonempty model family write \(k=|I|\). Necessarily \(x\notin I\) and \(2k\le n\). At \(n\ge5\), twice its size is
\[
 W(n,k)=k(n-k)^{\underline{k}}(n-k-1)!.
\]
Choose the image of \(x\), inject \(I\) into its complement and extend this assignment to the remaining letters. A swap on two letters outside \(I\cup\{x\}\) pairs the two permutation parities. The counting and pairing proofs come from mattdorman’s OMA submission at commit `82e0b4ed8aa14123d1ac948d284ee7fc2ac0c451`, source blob `77fa6c587139a51aff7ef236b34312aaea7d7394`. The counting input here also handles \(2k=n\). [OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/36054) · [Adapted counting input](Green4CraneCountingInput.lean) · [Canonical cardinality](Green4ModelFamilyCardinality.lean.in)

For \(1\le k<\lfloor n/2\rfloor\), compare the successive sizes by cross multiplication. The sign is that of
\[
 (k+1)(n-2k)(n-2k-1)-k(n-k)(n-k-1).
\]
For \(n\ge6\) this is positive when \(4k^2+5k<2n\) and negative otherwise. The least integer \(k\) with \(2n\le4k^2+5k\) is therefore the unique maximizer. This sign calculation also treats square discriminants in the rounding formula. [Integer crossing](Green4CraneFamilyThreshold.lean) · [Recurrence](Green4AdjacentFamilySizes.lean) · [Strict maximum](Green4OptimalModelParameter.lean)

Keevash, Lifshitz and Minzer proved that for all sufficiently large \(n\), every maximum product-free set in \(A_n\) is a model family or its inverse. The pinned declaration `Green4.large_green_4` states this classification. Given precisely its proposition as a hypothesis, `from_large_green_4` yields \(2|S|=W(n,s)\) for every maximum product-free \(S\subseteq A_n\), eventually in \(n\). The finite result for model families is unconditional. The notebook gives no cutoff for the large-degree classification or answer for unrestricted small degrees. [Theorem 1.1](https://doi.org/10.1007/s00222-024-01273-1) · [Pinned declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/4.lean)

## Replay

Use the pinned Lean 4.33.1 environment. Compile the pinned `FormalConjectures.GreensOpenProblems.«4»` first. In a clean module root, copy the six linked modules, dropping the final `.in` suffix, and add the root to the Lean search path. Compile the counting input and the integer crossing, then the recurrence, canonical cardinality, strict maximum and final module. Each source prints its named axiom reports. The independent check rebuilt all six modules and replayed each object with its exact logical name. All 30 named reports used a subset of `propext`, `Classical.choice` and `Quot.sound`. The host comparison checked the original family definition, both upstream predicates and the quantified size transfer. Enumeration checked all even permutations in degrees five through nine and the adjacent integer threshold through degree 1,499. Replay log SHA-256 `7ae708a5bfa8cee8fca4f50cea319d809cf82003eb0d7d962ba5aec326515211`.
