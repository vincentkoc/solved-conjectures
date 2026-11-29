import Green33ReducedResidueCount
import CunninghamPrimePeriodSupply
/-! Select a finite sieve in any fixed reduced prime progression. -/
namespace Green33OrderSieve
open Finset Filter
private theorem prime_totient_budget (S:Finset ℕ) (ok:∀ p∈S,p.Prime) :
    ((period S).totient:ℝ)*(1+∑ p∈S,(p:ℝ)⁻¹)≤period S := by
  induction S using Finset.induction_on with
  | empty => simp [period]
  | @insert p S hp ih =>
    have prime: p.Prime := ok p (mem_insert_self ..)
    have prev:∀ r∈S,r.Prime := fun r h=>ok r (mem_insert_of_mem h)
    have base:=ih prev
    have cop:p.Coprime (period S) := Nat.coprime_prod_right_iff.mpr (fun r hr=>
      (Nat.coprime_primes prime (prev r hr)).mpr (fun eq=>hp (eq ▸ hr)))
    have prd:period (insert p S)=p*period S := by simp [period,hp]
    rw [prd,Nat.totient_mul cop,Nat.totient_prime prime,sum_insert hp,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub prime.one_le,Nat.cast_one]
    have pp:(0:ℝ)<p := by exact_mod_cast prime.pos
    have pm:(1:ℝ)≤p := by exact_mod_cast prime.one_le
    have tn:(0:ℝ)≤(period S).totient := Nat.cast_nonneg _
    have cap:((period S).totient:ℝ)≤period S := by exact_mod_cast Nat.totient_le (period S)
    have x:=mul_le_mul_of_nonneg_left base (sub_nonneg.mpr pm)
    have scale:((p:ℝ)-1)*(p:ℝ)⁻¹≤1 := by
      have e:=mul_le_mul_of_nonneg_right (show (p:ℝ)-1≤p by linarith) (inv_nonneg.mpr pp.le)
      simpa [pp.ne'] using e
    have y:=mul_le_mul_of_nonneg_right scale tn
    nlinarith only [x,y,cap]

open scoped Classical

/-- Any set of primes with divergent reciprocal sum supplies products with
arbitrarily small totient ratio. -/
theorem sparse_period_of_reciprocals (Q:ℕ→Prop) (pr:∀ p,Q p → p.Prime)
    (ns:¬Summable (fun p=>if Q p then (p:ℝ)⁻¹ else 0)) {δ:ℝ} (pos:0<δ) :
    ∃ S:Finset ℕ,(∀ p∈S,Q p) ∧ ((period S).totient:ℝ)≤δ*period S := by
  classical
  let f (p:ℕ):ℝ:=if Q p then (p:ℝ)⁻¹ else 0
  have large:∃ T:Finset ℕ,δ⁻¹<∑ p∈T,f p := by
    by_contra! cap
    apply ns
    apply summable_of_sum_le (c:=δ⁻¹) _ cap
    intro p
    dsimp only [f];split <;> positivity
  obtain ⟨T,high⟩:=large
  let S:=T.filter Q
  have ok (p:ℕ) (hp:p∈S):Q p:=(mem_filter.mp hp).2
  have sum_eq:(∑ p∈S,(p:ℝ)⁻¹)=∑ p∈T,f p := by simp [S,f,sum_filter]
  have budget:=prime_totient_budget S (fun p hp=>pr p (ok p hp))
  rw [sum_eq] at budget
  have large':δ⁻¹≤1+∑ p∈T,f p := by linarith
  have bound:((period S).totient:ℝ)*δ⁻¹≤period S :=
    (mul_le_mul_of_nonneg_left large' (Nat.cast_nonneg _)).trans budget
  rw [←div_eq_mul_inv,div_le_iff₀ pos,mul_comm] at bound
  exact ⟨S,ok,bound⟩

/-- Any reduced residue class of primes has a finite product with arbitrarily small totient ratio. -/
theorem sparse_period_above {M:ℕ} [NeZero M] (a D:ℕ) (unit:IsUnit (a:ZMod M)) {δ:ℝ} (pos:0<δ) :
    ∃ S:Finset ℕ,(∀ p∈S,p.Prime ∧ p≡a [MOD M] ∧ D < p) ∧ ((period S).totient:ℝ)≤δ*period S := by
  classical
  let f (p:ℕ):ℝ:=if p.Prime ∧ (p:ZMod M)=a ∧ D < p then (p:ℝ)⁻¹ else 0
  have ns:¬Summable f := by
    intro good
    apply CunninghamChain.PrimePeriodSupply.progression_reciprocals (a:ZMod M) unit
    apply (summable_congr_atTop ?_).mp good
    filter_upwards [eventually_gt_atTop D] with p big
    simp [f,big]
  obtain ⟨S,ok,thin⟩:=sparse_period_of_reciprocals (fun p:ℕ=>p.Prime ∧ (p:ZMod M)=a ∧ D<p)
    (fun _ h=>h.1) (by
      intro h;apply ns
      apply h.congr;intro p
      by_cases keep:p.Prime ∧ (p:ZMod M)=a ∧ D<p <;> simp [f,keep]) pos
  exact ⟨S,fun p hp=>⟨(ok p hp).1,(ZMod.natCast_eq_natCast_iff p a M).mp (ok p hp).2.1,(ok p hp).2.2⟩,thin⟩

/-- Any reduced residue class of primes has a finite product with arbitrarily small totient ratio. -/
theorem sparse_period_class {M:ℕ} [NeZero M] (a:ℕ) (unit:IsUnit (a:ZMod M)) {δ:ℝ} (pos:0<δ) :
    ∃ S:Finset ℕ,(∀ p∈S,p.Prime ∧ p≡a [MOD M]) ∧ ((period S).totient:ℝ)≤δ*period S := by
  obtain ⟨S,ok,thin⟩:=sparse_period_above a 0 unit pos
  exact ⟨S,fun p hp=>⟨(ok p hp).1,(ok p hp).2.1⟩,thin⟩

/-- Prime divisors in the progression one modulo M yield a period with arbitrarily small totient ratio. -/
theorem sparse_period_modulus (M:ℕ) [NeZero M] {δ:ℝ} (pos:0<δ) :
    ∃ S:Finset ℕ,(∀ p∈S,p.Prime ∧ p≡1 [MOD M]) ∧ ((period S).totient:ℝ)≤δ*period S :=
  sparse_period_class 1 (by simpa using (isUnit_one : IsUnit (1:ZMod M))) pos

#print axioms sparse_period_of_reciprocals
#print axioms sparse_period_above
#print axioms sparse_period_class
#print axioms sparse_period_modulus
end Green33OrderSieve
