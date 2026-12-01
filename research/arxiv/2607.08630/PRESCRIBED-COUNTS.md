# Counting binary matchings with prescribed differences

Fix a nonzero direction $a$ in $H=\mathbb F_2^h$. In $\mathbb F_2^{h+t}$ prescribe an ordered list of $2^{h+t-1}$ horizontal differences. For each $b\ne 0,a$, prescribe exactly $2u_b$ occurrences, and fill the remaining entries with $a$. Here $u$ is fixed with finite support and $m=\sum_b u_b$. Count each underlying perfect matching once, regardless of how its edges are ordered or oriented. [Original list and count](BinaryMatchingPrescribedCounts.lean) · [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2607.08630/BalisterGyoriSchelp.lean)

For $Q=2^t$, the count is a polynomial in the binomial coefficients $\binom Qj$ for $0\le j\le m$, with nonnegative integer coefficients. The coefficient of $\binom Qm$ is
$$\frac{m!}{\prod_b u_b!}\left(\frac{|H|}{4}\right)^m.$$
Consequently the count divided by $Q^m$ tends to $(|H|/4)^m/\prod_b u_b!$. For $m>0$ the leading term in the original cube is $(2^{h+t}/4)^m/\prod_b u_b!$, with error $O(Q^{m-1})$ from the lower binomial terms. The limit holds for any family of ordered lists eventually having this profile. For a horizontal profile with $2m$ minority edges and at least one odd direction multiplicity, the polynomial has degree at most $m-1$. [Exact polynomial](BinaryMatchingStableCounts.lean) · [Limit and odd-multiplicity bound](BinaryMatchingPrescribedCounts.lean)

Every edge lies within a coset of $H$. A matching can therefore be chosen independently on each coset after the individual direction counts are specified. A coset that differs from the matching in direction $a$ changes at least four vertices. At equality the four vertices form an affine square, and the two replacement edges have the same direction $b$. There are $|H|/4$ such squares for each $b$. Choosing $m$ distinct cosets and assigning one square to each gives the top coefficient. Counting lower-degree terms allows several changes within a single coset. [Minimum changes](BinaryMatchingMinimalSquares.lean) · [Affine square count](BinaryMatchingSquareMultiplicity.lean) · [Coset product](BinaryMatchingCosetCounts.lean)

The original Balister–Győri–Schelp question asks for existence for arbitrary nonzero prescribed differences summing to zero. Aryeh Lev Zabokritskiy (Yohananov) gives a proof of that existence statement. The result here counts matchings for the fixed horizontal profiles above. The Lean comparison below identifies the matching count directly with the original endpoint equivalences. [Two-hole formulation](https://arxiv.org/abs/2607.08630) · [Existence proof](https://arxiv.org/abs/2611.32557) · [OMA record](https://github.com/lefttosolve2/open-math-agents/pull/5854)

Independent elaboration and kernel replay on Lean 4.33.1 checked the original source and 19 notebook modules. All 43 embedded reports, 98 separately audited declarations and the three comparison reports used at most `propext`, `Classical.choice` and `Quot.sound`.

```lean
import BinaryMatchingPrescribedCounts

/-! Compare fixed-profile matching counts with the original endpoint equivalences. -/

set_option pp.fullNames true

open Arxiv.«2607.08630» Arxiv.«2607.08630».ProfileCounts Finset Filter
open scoped Topology

example : (type_of% @Arxiv.«2607.08630».balister_gyori_schelp_conjecture) =
    (∀ s : ℕ, 2 ≤ s → ∀ v : Fin (2^(s-1)) → 𝔽₂ s, (∀ i, v i ≠ 0) → ∑ i,v i=0 →
      ∃ e : Fin (2^(s-1)) × Fin 2 ≃ 𝔽₂ s, ∀ i, e (i,0)+e (i,1)=v i) := rfl

open Classical in
example {s : ℕ} (v : Fin (2^(s-1)) → 𝔽₂ s) : matchingCount v =
    (univ.filter (Witness v)).card := rfl

example {s : ℕ} (v : Fin (2^(s-1)) → 𝔽₂ s) (f : Pairing (𝔽₂ s)) :
    Witness v f ↔ ∃ e : Fin (2^(s-1)) × Fin 2 ≃ 𝔽₂ s,
      fromLabels e=f ∧ ∀ i, e (i,0)+e (i,1)=v i := Iff.rfl

example {h : ℕ} (a : 𝔽₂ h) (ha : a ≠ 0) (u : 𝔽₂ h →₀ ℕ)
    (hu : ∀ b ∈ u.support, b ≠ 0 ∧ b ≠ a)
    (v : (t : ℕ) → Fin (2^(h+t-1)) → 𝔽₂ (h+t))
    (hv : ∀ᶠ t in atTop, (∀ i, (splitCube h t (v t i)).2=0) ∧
      reducedHistogram a (fun i => (splitCube h t (v t i)).1)=2 • u) :
    Tendsto (fun t => (matchingCount (v t):ℝ)/((2:ℝ)^t)^u.degree) atTop
      (𝓝 (((u.multinomial * (2^h/4)^u.degree : ℕ):ℝ)/u.degree.factorial)) :=
  ordered_list_limit ha u hu v hv

#print axioms Arxiv.«2607.08630».ProfileCounts.cube_polynomial
#print axioms Arxiv.«2607.08630».ProfileCounts.ordered_list_limit
#print axioms Arxiv.«2607.08630».ProfileCounts.odd_edge_obstruction
```
