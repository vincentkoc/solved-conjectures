import FeitThompsonPrimeRowCount

/-! # Certificates bounded in terms of the individual prime argument -/

open Finset Real Filter
namespace FeitThompsonPrimeConjecture.PrimeRows

/-- A possible row argument for which no prime up to the `r`th root
of the argument witnesses the cyclotomic nondivisibility. -/
def misses (p r q : ℕ) : Prop :=
  p<q ∧ q.Prime ∧ ∀ ℓ ∈ q.primesBelow, ℓ^r ≤ q → ¬ℓ ∣ row q p

open scoped Classical in
noncomputable def missed (p r N : ℕ) := (range N).filter (misses p r)

theorem small_cover (p r N z : ℕ) :
    missed p r N ⊆ range (z^r+1) ∪ uncertified p z N := by
  classical
  intro q hq
  obtain ⟨hn,ltq,pr,all⟩ := mem_filter.mp hq
  by_cases small : q≤z^r
  · exact mem_union_left _ (mem_range.mpr (by omega))
  · refine mem_union_right _ (mem_filter.mpr ⟨hn,ltq,pr,?_⟩)
    intro ℓ hl hlt
    exact all ℓ (Nat.mem_primesBelow.mpr ⟨hlt,Nat.prime_of_mem_primesLE hl⟩)
      ((Nat.pow_le_pow_left (Nat.le_of_mem_primesLE hl) r).trans (by omega))

theorem small_power {K r : ℕ} (hk : 0<K) (hr : r≤K) :
    ∀ᶠ N : ℕ in atTop, (((cutoff K N)^r:ℕ)+1:ℝ)*(log N)^2 ≤ 2*N := by
  have slow := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop (1:ℕ),tendsto_natCast_atTop_atTop.eventually slow]
    with N n1 hlog
  have x : 1≤(N:ℝ) := by exact_mod_cast n1
  have xp : 0<(N:ℝ) := zero_lt_one.trans_le x
  let b := 1/(16*(K:ℝ))
  have Kp : 0<(K:ℝ) := by exact_mod_cast hk
  have bpos : 0<b := by dsimp [b]; positivity
  have bsmall : b*(r:ℝ)≤1/2 := by
    have le : (r:ℝ)≤K := by exact_mod_cast hr
    have h : b*(K:ℝ)=(1:ℝ)/16 := by dsimp [b]; field_simp
    linarith only [mul_le_mul_of_nonneg_left le bpos.le,h]
  have fl : (cutoff K N:ℝ) ≤ (N:ℝ)^b := Nat.floor_le (rpow_nonneg xp.le _)
  have pwr := pow_le_pow_left₀ (Nat.cast_nonneg (cutoff K N)) fl r
  rw [←rpow_mul_natCast xp.le] at pwr
  have sm := pwr.trans (rpow_le_rpow_of_exponent_le x bsmall)
  have one := one_le_rpow x (by norm_num : (0:ℝ)≤1/2)
  have sum : (cutoff K N:ℝ)^r+1≤2*(N:ℝ)^((1:ℝ)/2) := by linarith only [sm,one]
  have grow : (log N)^2 ≤ (N:ℝ)^((1:ℝ)/2) := by
    simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log (N:ℝ))),
      abs_of_nonneg (rpow_nonneg xp.le _)] using hlog
  have prod := mul_le_mul sum grow (sq_nonneg _) (by positivity)
  push_cast
  exact prod.trans_eq (by rw [mul_assoc,←rpow_add xp]; norm_num)

theorem root_certificate_count {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ((missed p r N).card:ℝ)*(log N)^2 ≤ C*N := by
  let K := max p r
  obtain ⟨C,cp,h⟩ := certificate_count hp (le_max_left p r)
  refine ⟨2+C,by positivity,?_⟩
  filter_upwards [h,small_power (hp.pos.trans_le (le_max_left p r)) (le_max_right p r)]
    with N regular small
  let z := cutoff K N
  have sub := (card_le_card (small_cover p r N z)).trans (card_union_le ..)
  rw [card_range] at sub
  have c : ((missed p r N).card:ℝ) ≤ ((z^r:ℕ):ℝ)+1+(uncertified p z N).card := by exact_mod_cast sub
  have times := mul_le_mul_of_nonneg_right c (sq_nonneg (log (N:ℝ)))
  change (((z^r:ℕ):ℝ)+1)*(log N)^2 ≤ 2*N at small
  change ((uncertified p z N).card:ℝ)*(log N)^2 ≤ C*N at regular
  linarith only [times,small,regular]

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.small_cover
#print axioms FeitThompsonPrimeConjecture.PrimeRows.small_power
#print axioms FeitThompsonPrimeConjecture.PrimeRows.root_certificate_count
