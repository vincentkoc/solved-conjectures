# Periodic factors of fixed-endpoint binary polynomials

Fix a nonconstant monic $f\in\mathbb Z[X]$ dividing $1+X+\cdots+X^{m-1}$ for some $m>0$, and put $d=\deg f$. In the degree-$n$ sample of Green 93, the leading coefficient and the constant coefficient are one and the interior coefficients are independent uniform bits. Along the full sequence of degrees,
$$
\Pr(f\mid P_n)=\sqrt{|\operatorname{disc}f|}\,(2/\pi)^{d/2}n^{-d/2}
  +O_f(n^{-d/2-1}).
$$
The error constant may depend on the fixed divisor. In every positive degree the event probability agrees exactly with the quotient of counts using the host's `Green93.monicPoly` and its nonzero-constant-term filter. Specializing the event to irreducibility recovers `Green93.irreducibleProb 1 n` by definition. [Pinned Green 93](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/93.lean)

If two nonconstant monic factors $f,g$ have product dividing one such geometric sum, both marginal probabilities are eventually positive and
$$
 \lim_{n\to\infty}\frac{\Pr(f\mid P_n,\ g\mid P_n)}
 {\Pr(f\mid P_n)\Pr(g\mid P_n)}=|\operatorname{Res}(f,g)|.
$$
Thus the limiting ratio is one precisely when the integer resultant has absolute value one. The product-divisibility hypothesis automatically makes the factors relatively prime over $\mathbb Q$. It allows non-unit integral resultants. The limit holds across every congruence class of the degree with the same leading coefficient.

## Why the discriminant appears

Let $R_{ij}$ be the coefficient of $X^i$ in the remainder of $X^j$ modulo $f$, with $0\le i<d$, $0\le j<m$. The following integer identity only requires $f\mid X^m-1$:
$$
 |\operatorname{disc} f|\det(RR^{\mathsf T})=m^d.
$$
For the distinct roots of $f$, the Vandermonde matrix $V$ satisfies $(VR)_{ij}=z_i^j$. Orthogonality of the rows gives $(VR)(VR)^*=mI_d$. Taking determinants and evaluating the squared absolute Vandermonde determinant gives the identity. The first $d$ columns of the integer table are the coordinate basis, as in the lattice-span condition in Kogler's proof. The determinant therefore belongs to the full remainder lattice. Substitution in Kogler's determinant local limit gives the first formula. Applying the product discriminant identity gives the second.

Constantin Kogler proved the Odlyzko–Poonen conjecture and the determinant form of the periodic-divisibility local limit, including its one-power error. His small cyclotomic calculations evaluate six Gram determinants; Remark 3.4 discusses further terms in the overall reducibility expansion. The present statements evaluate that determinant for every periodic divisor, transfer the event model, and give the joint-probability ratio. The OMA proof of the host's irreducibility limit is independently attributed to Kogler. [Kogler, Theorem 1.1 and Remark 3.4](https://arxiv.org/abs/2609.26771), [determinant local limit](https://github.com/ckkogler/odlyzko-poonen-lean/blob/e79540e23d591907eed55268f1ada10340d1de69/OdlyzkoPoonen/Asymptotics/MonicDeterminantLeadingTerm.lean), [six determinant evaluations](https://github.com/ckkogler/odlyzko-poonen-lean/blob/e79540e23d591907eed55268f1ada10340d1de69/OdlyzkoPoonen/Asymptotics/SmallCyclotomicDeterminants.lean), [OMA Green 93](https://github.com/lefttosolve2/open-math-agents/pull/6565).

## Lean declarations

The finite algebraic identities are `Green93RemainderDiscriminant.determinant` and `Green93ResultantProduct.abs_discr_mul`. The host comparison uses `Green93ConditionedCoefficientModel.irreducible` and `Green93PeriodicProbabilityComparison.probability_eq`. The probability conclusions are `Green93PeriodicDivisorLaw.divisor_probability`, `.eventual_positive`, `.joint_probability` and `.independent_iff`. An independent integer computation through period 24 checked 299 period/divisor pairs and 522 product-discriminant instances.

## Reproducing the analytic input

Kogler’s 0BSD source is pinned above. The source checkout uses Lean 4.35.0-rc2. For the Lean 4.33.1 replay, apply the five changes below with `git apply --unidiff-zero` in a disposable checkout of that exact revision. They change proof tactics and library lemma spellings. All declaration types and the 52 remaining inputs are byte-identical to the original sources. In the pinned Formal Conjectures Lake environment, compile the import closure of `OdlyzkoPoonen.Asymptotics.MonicDeterminantLeadingTerm` in dependency order. Add that object directory to `LEAN_PATH`, materialize the two supplemental `.lean.in` files under their original `.lean` module names, and compile the notebook sources in import order. The algebraic files and the conditioned coefficient model use ordinary notebook imports.

```diff
--- a/OdlyzkoPoonen/Analysis/CosineProductExpansion.lean
+++ b/OdlyzkoPoonen/Analysis/CosineProductExpansion.lean
@@ -28 +28 @@
-      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
+      exact Finset.prod_le_one (fun _ _ ↦ abs_nonneg _) (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
--- a/OdlyzkoPoonen/Analysis/CosineSquareBound.lean
+++ b/OdlyzkoPoonen/Analysis/CosineSquareBound.lean
@@ -34 +34 @@
-      Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ cosine_half_sq_le_gaussian (hx i))
+      Finset.prod_le_prod (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ cosine_half_sq_le_gaussian (hx i))
@@ -46 +46 @@
-      apply Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
+      apply Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
--- a/OdlyzkoPoonen/Analysis/GaussianMomentPolynomial.lean
+++ b/OdlyzkoPoonen/Analysis/GaussianMomentPolynomial.lean
@@ -46 +46 @@
-  · rw [ite_eq_left hjr, binomialHalfPowerPolynomial_eval_inverse_sqrt n (d + j) r hn
+  · rw [if_pos hjr, binomialHalfPowerPolynomial_eval_inverse_sqrt n (d + j) r hn
@@ -50 +50 @@
-  · rw [ite_eq_right hjr, eval_zero, hc r (Finset.mem_range.mp hr) j (by omega)]
+  · rw [if_neg hjr, eval_zero, hc r (Finset.mem_range.mp hr) j (by omega)]
--- a/OdlyzkoPoonen/Asymptotics/CentralBinomial.lean
+++ b/OdlyzkoPoonen/Asymptotics/CentralBinomial.lean
@@ -71 +71,4 @@
-    convert hmul using 1 <;> field_simp <;> ring
+    calc
+      _ = (2 * (n : ℝ) + 1) / (2 * n + 2) * (Real.pi / 2) *
+          ((2 * n + 1) * centralBinomialMass n ^ 2) := by field_simp
+      _ ≤ 1 := hmul
--- a/OdlyzkoPoonen/Probability/PrescribedBits.lean
+++ b/OdlyzkoPoonen/Probability/PrescribedBits.lean
@@ -26 +26 @@
-    exact dite_eq_left hi
+    exact dif_pos hi
@@ -31,2 +31,2 @@
-    · simpa only [dite_eq_left hi] using (w.property i hi).symm
-    · simp only [dite_eq_right hi]
+    · simpa only [dif_pos hi] using (w.property i hi).symm
+    · simp only [dif_neg hi]
@@ -35 +35 @@
-    simp only [dite_eq_right i.property]
+    simp only [dif_neg i.property]
```

## Kernel verification

Lean 4.33.1 independently rebuilt and kernel-replayed all 11 notebook modules and all 57 external inputs. The 332 named axiom reports agree with development, including 58 notebook reports. The generated comparison checked the two original endpoint constraints, the degree-index convention, the error power and the simultaneous-event ratio. The pinned host inventory contains 283 sources and 1,415 object components. Independent receipt SHA-256: `5d04b456e9b156279bc3f4713972b64fdd207aa5e3138adc4077a29dae05093e`.
