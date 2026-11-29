import Green51OrdinaryLowerMass
import Green51OrdinaryExceptionalMass

/-! # Conditional ordinary density of completely realized squarefree products -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Filter Finset Real Green51PrimeTupleSpectra Green51FullDivisorSpectra Green51RootSizeSieve
open scoped Classical Topology BigOperators

noncomputable def population (r X : ℕ) := (range (X+1)).filter (fun k =>
  Squarefree k ∧ k.primeFactors.card = r)

noncomputable def missing_fraction (r X : ℕ) : ℝ := (failed r X).card/(population r X).card

theorem partition (r X : ℕ) :
    (population r X).card = (eligible r X).card+(failed r X).card := by
  have eq : population r X = eligible r X ∪ failed r X := by
    ext k
    simp only [population,eligible,failed,mem_filter,mem_union,mem_range]
    constructor
    · rintro ⟨le,sf,ct⟩
      by_cases h : Captures r k
      · exact Or.inl ⟨le,h⟩
      · exact Or.inr ⟨le,sf,ct,h⟩
    · rintro (⟨le,hit⟩|⟨le,sf,ct,_⟩)
      · exact ⟨le,hit.2.1,hit.2.2.1⟩
      · exact ⟨le,sf,ct⟩
  rw [eq,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro k ha hb
  exact (mem_filter.mp hb).2.2.2 (mem_filter.mp ha).2

theorem conditional_rate (pnt : PrimeCountLaw) (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, missing_fraction (j+2) X ≤ C / mass X := by
  obtain ⟨A,ap,good⟩ := lower_mass pnt (r:=j+1) (by omega)
  obtain ⟨B,bp,bad⟩ := upper_mass pnt j
  refine ⟨A*B,mul_pos ap bp,?_⟩
  filter_upwards [good,bad,eventually_ge_atTop 2] with X lo hi two
  let g : ℝ := (eligible (j+2) X).card
  let b : ℝ := (failed (j+2) X).card
  let h := mass X
  have hp : 0<h := mass_pos two
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have lp : 0<log (X:ℝ) := log_pos (by exact_mod_cast (show 1<X by omega))
  change (X:ℝ)*h^(j+1) ≤ A*(g*log X) at lo
  change b*log X ≤ B*X*h^j at hi
  have gp : 0<g := by
    have lhs : 0<(X:ℝ)*h^(j+1) := by positivity
    by_contra ng
    have hz := mul_nonpos_of_nonneg_of_nonpos ap.le (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ng) lp.le)
    linarith only [hz,lo,lhs]
  have bn : 0≤b := by unfold b; positivity
  have lb := mul_le_mul_of_nonneg_left lo bp.le
  have ub := mul_le_mul_of_nonneg_left hi (mul_pos ap hp).le
  rw [pow_succ] at lb
  have scaled : (b*h)*(A*log X) ≤ ((A*B)*g)*(A*log X) := by
    calc
      _ ≤ (A*B)*((X:ℝ)*h^j*h) := by nlinarith only [ub]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left lb ap.le]
  have hbr := (le_of_mul_le_mul_right scaled (mul_pos ap lp))
  unfold missing_fraction
  rw [partition,Nat.cast_add]
  change b/(g+b) ≤ A*B/h
  apply (div_le_div_iff₀ (by linarith) hp).mpr
  nlinarith only [hbr,mul_nonneg (mul_pos ap bp).le bn]

theorem conditional_limit (pnt : PrimeCountLaw) (j : ℕ) :
    Tendsto (missing_fraction (j+2)) atTop (𝓝 0) := by
  obtain ⟨C,_,rate⟩ := conditional_rate pnt j
  apply squeeze_zero' (Eventually.of_forall fun X => by unfold missing_fraction; positivity) rate
    ((tendsto_const_nhds (x:=C)).div_atTop mass_grows)

theorem single_prime_limit :
    Tendsto (missing_fraction 1) atTop (𝓝 0) := by
  have inc (X : ℕ) : failed 1 X ⊆ range 10 := by
    intro k h
    obtain ⟨_,sf,ct,bad⟩ := mem_filter.mp h
    obtain ⟨p,hp⟩ := card_eq_one.mp ct
    have eq := Nat.prod_primeFactors_of_squarefree sf
    rw [hp] at eq
    simp at eq
    have pm : p∈k.primeFactors := hp ▸ mem_singleton_self _
    have pr := (Nat.mem_primeFactors.mp pm).1
    apply mem_range.mpr
    by_contra small
    apply bad
    exact stratum_prime (eq ▸ pr) (by omega)
  have lower (X : ℕ) : X.primeCounting ≤ (population 1 X).card := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p h
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr.squarefree,by simp [pr]⟩
  have growing : Tendsto (fun X : ℕ => ((population 1 X).card:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun X : ℕ => (X.primeCounting:ℝ)) (fun X => by exact_mod_cast lower X)
    exact tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  apply squeeze_zero' (Eventually.of_forall fun X => by unfold missing_fraction; positivity) _
    ((tendsto_const_nhds (x:=(10:ℝ))).div_atTop growing)
  exact Eventually.of_forall fun X => div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card (inc X)).trans_eq (card_range 10)) (by positivity)

theorem ordinary_almost_primes (pnt : PrimeCountLaw) {r : ℕ} (rp : 0 < r) :
    Tendsto (missing_fraction r) atTop (𝓝 0) := by
  obtain _|r := r
  · omega
  obtain _|j := r
  · exact single_prime_limit
  · exact conditional_limit pnt j

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.population
#print axioms Green51OrdinaryPrimeSpectra.missing_fraction
#print axioms Green51OrdinaryPrimeSpectra.partition
#print axioms Green51OrdinaryPrimeSpectra.conditional_rate
#print axioms Green51OrdinaryPrimeSpectra.conditional_limit
#print axioms Green51OrdinaryPrimeSpectra.single_prime_limit
#print axioms Green51OrdinaryPrimeSpectra.ordinary_almost_primes
