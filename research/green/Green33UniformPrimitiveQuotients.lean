import Green33PrimitiveCosetLaw

/-! All cyclic quotient tests with a bounded number of distinct
prime divisors are simultaneously accurate inside a critical coset. -/
namespace Green33Primitive
open Finset Filter
open scoped Classical Pointwise Topology

/-- The index d is fixed. After one threshold all surjective cyclic
quotients with at most R primes pass the same error tolerance. -/
theorem uniform_quotient_law {ι:Type} {l:Filter ι} (q N:ι→ℕ+) (d:ℕ+) (R:ℕ)
    (index:∀ i,(q i).val=d.val*(N i).val)
    (D:∀ i,Finset (ZMod (q i))) (full:∀ i,D i+D i=univ)
    (f:∀ i,ZMod (N i)→+ZMod (q i)) (inj:∀ i,Function.Injective (f i)) (c:∀ i,ZMod (q i))
    (grow:Tendsto (fun i=>(q i).val) l atTop)
    (crit:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (q i)) l (𝓝 (Real.sqrt 2))) (ε:ℝ) (positive:0<ε):
    ∀ᶠ i in l,∀ M:ℕ+,1<M.val → M.val.primeFactors.card≤R → ∀ π:ZMod (N i)→+ZMod M,Function.Surjective π →
      |(M:ℝ)*projectedPairs π (cosetLayer (f i) (c i) (D i)) (units M)/M.val.totient/(N i:ℝ)-2/(d:ℝ)|<ε := by
  let A i:=cosetLayer (f i) (c i) (D i)
  let a (i:ι):ℝ:=(A i).card
  let b (i:ι):ℕ:=errorBudget (q i) (D i).card
  have npos (i:ι):0<(N i:ℝ):=by positivity
  have dp:0<(d:ℝ):=by positivity
  have idx (i:ι):(q i:ℝ)=(d:ℝ)*(N i:ℝ):=by exact_mod_cast index i
  have mass:Tendsto (fun i=>a i^2/(N i:ℝ)) l (𝓝 (2/(d:ℝ))):=critical_coset_square q N d index D full f inj c grow crit
  have err:Tendsto (fun i=>(2:ℝ)^R*(b i/(N i:ℝ))) l (𝓝 0):=by
    have h:=budget_vanishes q (fun i=>(D i).card) grow crit
    have e (i:ι): (b i:ℝ)/(N i:ℝ)=(d:ℝ)*((b i:ℝ)/(q i:ℝ)):=by rw [idx];field_simp [dp.ne',(npos i).ne']
    simp_rw [e];simpa only [mul_zero] using (h.const_mul (d:ℝ)).const_mul ((2:ℝ)^R)
  have lim:Tendsto (fun i=>(2:ℝ)^R*(b i/(N i:ℝ))+|a i^2/(N i:ℝ)-2/(d:ℝ)|) l (𝓝 0):=by
    simpa using err.add ((mass.sub_const (2/(d:ℝ))).abs)
  filter_upwards [lim.eventually_lt_const positive] with i bound
  intro M large few π onto
  let y:ℝ:=(M:ℝ)*projectedPairs π (A i) (units M)/M.val.totient
  have fit:(D i).card^2+2*(D i).card≤2*Fintype.card (ZMod (q i))+b i:=by rw [ZMod.card];exact fits ..
  have raw:=projection_error M large π onto (f i) (inj i) (c i) (D i) (full i) (b i) fit
  have cap: |y-a i^2|≤(2:ℝ)^R*b i:=raw.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) few) (by positivity))
  have small: |y/(N i:ℝ)-a i^2/(N i:ℝ)|≤(2:ℝ)^R*(b i/(N i:ℝ)):=by
    rw [←sub_div,abs_div,abs_of_pos (npos i),←mul_div_assoc]
    exact div_le_div_of_nonneg_right cap (npos i).le
  change |y/(N i:ℝ)-2/(d:ℝ)|<ε
  calc
    _≤|y/(N i:ℝ)-a i^2/(N i:ℝ)|+|a i^2/(N i:ℝ)-2/(d:ℝ)|:=abs_sub_le ..
    _<ε:=by linarith only [small,bound]

#print axioms uniform_quotient_law
end Green33Primitive
