import Green33UniformPrimitiveQuotients
import Green33PrimeFactorSieveCost

/-! Under a power saving in the Fourier budget, all cyclic quotient
tests are accurate at once, including quotients with arbitrarily many primes. -/
namespace Green33Primitive
open Finset Filter
open scoped Classical Pointwise Topology

/-- Uniform finite estimate at exponent j+1. Its constant depends only on j. -/
theorem projection_power_error {G H:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (M:ℕ+) (large:1<M.val) (π:H→+ZMod M)
    (onto:Function.Surjective π) (f:H→+G) (inj:Function.Injective f) (c:G)
    (D:Finset G) (full:D+D=univ) (B:ℕ) (budget:D.card^2+2*D.card≤2*Fintype.card G+B)
    (j:ℕ) :
    let A:=cosetLayer f c D
    let N:ℝ:=Fintype.card H
    |(M:ℝ)*projectedPairs π A (units M)/M.val.totient/N-(A.card:ℝ)^2/N|^(j+1)≤
      ((2:ℝ)^(j+1))^(2^(j+1):ℕ)*(B:ℝ)^(j+1)/N^j := by
  let A:=cosetLayer f c D
  let N:ℝ:=Fintype.card H
  let r:=M.val.primeFactors.card
  let k:=2^(j+1)
  have pos:0<N:=by dsimp [N];exact_mod_cast Fintype.card_pos
  have size:(M:ℝ)≤N:=by
    have h:=Fintype.card_le_of_surjective π onto
    rw [ZMod.card] at h
    change (M.val:ℝ)≤(Fintype.card H:ℝ)
    exact_mod_cast h
  have ar:=Green33ParityVariance.prime_count_cost M.val k M.pos (Nat.one_le_pow _ _ (by decide))
  have cost:((2:ℝ)^r)^(j+1)≤((2:ℝ)^(j+1))^k*N:=by
    have eq:((2:ℝ)^r)^(j+1)=((2:ℝ)^(j+1))^r:=by simp only [←pow_mul,Nat.mul_comm r (j+1)]
    rw [eq]
    calc
      _≤((2:ℝ)^(j+1))^k*(M:ℝ):=by exact_mod_cast ar
      _≤_:=mul_le_mul_of_nonneg_left size (by positivity)
  let x:ℝ:=(M:ℝ)*projectedPairs π A (units M)/M.val.totient
  have raw:=projection_error M large π onto f inj c D full B budget
  have power:=pow_le_pow_left₀ (abs_nonneg (x-(A.card:ℝ)^2)) raw (j+1)
  rw [mul_pow] at power
  have cap: |x-(A.card:ℝ)^2|^(j+1)≤(((2:ℝ)^(j+1))^k*N)*(B:ℝ)^(j+1):=
    power.trans (mul_le_mul_of_nonneg_right cost (by positivity))
  change |x/N-(A.card:ℝ)^2/N|^(j+1)≤_
  rw [←sub_div,abs_div,abs_of_pos pos,div_pow,div_le_div_iff₀ (pow_pos pos _) (pow_pos pos _),pow_succ]
  calc
    _≤((((2:ℝ)^(j+1))^k*N)*(B:ℝ)^(j+1))*N^j:=mul_le_mul_of_nonneg_right cap (by positivity)
    _=_:=by dsimp only [k];ring

/-- One eventually valid bound controls every cyclic quotient, with
no restriction on its factorization. The hypothesis includes any fixed
power saving B = O(q^(1-δ)) by taking j+1 greater than 1/δ. -/
theorem all_quotient_law {ι:Type} {l:Filter ι} (q N:ι→ℕ+) (d:ℕ+) (j:ℕ)
    (index:∀ i,(q i).val=d.val*(N i).val)
    (D:∀ i,Finset (ZMod (q i))) (full:∀ i,D i+D i=univ)
    (f:∀ i,ZMod (N i)→+ZMod (q i)) (inj:∀ i,Function.Injective (f i)) (c:∀ i,ZMod (q i))
    (grow:Tendsto (fun i=>(q i).val) l atTop)
    (crit:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (q i)) l (𝓝 (Real.sqrt 2)))
    (saving:Tendsto (fun i=>(errorBudget (q i) (D i).card:ℝ)^(j+1)/(N i:ℝ)^j) l (𝓝 0))
    (ε:ℝ) (positive:0<ε):
    ∀ᶠ i in l,∀ M:ℕ+,1<M.val → ∀ π:ZMod (N i)→+ZMod M,Function.Surjective π →
      |(M:ℝ)*projectedPairs π (cosetLayer (f i) (c i) (D i)) (units M)/M.val.totient/(N i:ℝ)-2/(d:ℝ)|<ε := by
  let A i:=cosetLayer (f i) (c i) (D i)
  let B i:=errorBudget (q i) (D i).card
  let C:ℝ:=((2:ℝ)^(j+1))^(2^(j+1):ℕ)
  have mass:=critical_coset_square q N d index D full f inj c grow crit
  have ray:Tendsto (fun i=>C*(B i:ℝ)^(j+1)/(N i:ℝ)^j) l (𝓝 0):=by
    simpa only [mul_div_assoc,mul_zero] using saving.const_mul C
  have close:=Metric.tendsto_nhds.mp mass (ε/2) (half_pos positive)
  filter_upwards [close,ray.eventually_lt_const (pow_pos (half_pos positive) (j+1))] with i balance bound
  intro M large π onto
  let y:ℝ:=(M:ℝ)*projectedPairs π (A i) (units M)/M.val.totient/(N i:ℝ)
  let a:ℝ:=((A i).card:ℝ)^2/(N i:ℝ)
  have fit:(D i).card^2+2*(D i).card≤2*Fintype.card (ZMod (q i))+B i:=by rw [ZMod.card];exact fits ..
  have cap:=projection_power_error M large π onto (f i) (inj i) (c i) (D i) (full i) (B i) fit j
  simp only [ZMod.card] at cap
  have h:|y-a|^(j+1)<(ε/2)^(j+1):=lt_of_le_of_lt cap bound
  have small:|y-a|<ε/2:=by
    by_contra! opp
    exact (not_le_of_gt h) (pow_le_pow_left₀ (half_pos positive).le opp _)
  rw [Real.dist_eq] at balance
  change |a-2/(d:ℝ)|<ε/2 at balance
  change |y-2/(d:ℝ)|<ε
  linarith only [small,balance,abs_sub_le y a (2/(d:ℝ))]

#print axioms projection_power_error
#print axioms all_quotient_law
end Green33Primitive
