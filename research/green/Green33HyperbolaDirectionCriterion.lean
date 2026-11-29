import Green33PrimePlaneNormalization

/-! A robust geometric equivalent to Green 33 on unbounded prime fields. -/

open Finset Filter Green33StrictReduction Green33ApproximateCovers
open scoped Topology Classical

namespace Green33Hyperbola

/-- At prime field order p, allow o(√p) points off the split hyperbola and o(p)
missing nonzero directions. Both axes can also be absent. -/
def AlmostDirections : Prop :=
  ∃ Q : ℕ → PrimePeriod, Tendsto (fun n => (Q n).period.val) atTop atTop ∧
    ∃ P : (n : ℕ) → Finset (PrimeField (Q n).period × PrimeField (Q n).period),
      Tendsto (fun n => ((P n).card:ℝ)/Real.sqrt (((Q n).period:ℝ)+1)) atTop (𝓝 (Real.sqrt 2)) ∧
      Tendsto (fun n => ((outliers (P n)).card:ℝ)/Real.sqrt (((Q n).period:ℝ)+1)) atTop (𝓝 0) ∧
      Tendsto (fun n => ((missingSlopes (P n)).card:ℝ)/(((Q n).period:ℝ)+1)) atTop (𝓝 0)

/-- The forward construction gives actual covers of every direction, including both axes. -/
def FullDirections : Prop :=
  ∃ Q : ℕ → PrimePeriod, Tendsto (fun n => (Q n).period.val) atTop atTop ∧
    ∃ P : (n : ℕ) → Finset (PrimeField (Q n).period × PrimeField (Q n).period),
      Tendsto (fun n => ((P n).card:ℝ)/Real.sqrt (((Q n).period:ℝ)+1)) atTop (𝓝 (Real.sqrt 2)) ∧
      ∀ n, AllDirections (P n) ∧ (outliers (P n)).card ≤ 1

theorem green_to_full_directions (h : OrdinaryLimit) : FullDirections := by
  have W (n : ℕ) : ∃ Q : PrimePeriod, n ≤ Q.period.val ∧
      ∃ P : Finset (PrimeField Q.period × PrimeField Q.period), AllDirections P ∧
        (outliers P).card ≤ 1 ∧ |(P.card:ℝ)/Real.sqrt Q.period-Real.sqrt 2| < 1/((n:ℝ)+1) := by
    let ε := 1/((n:ℝ)+1)
    have he : 0<ε := by dsimp [ε]; positivity
    obtain ⟨M,A,hA,near⟩ := ((ordinary_iff_strict.mp h) (ε/2) (half_pos he)).exists
    obtain ⟨L,large⟩ := eventually_atTop.mp (seed_prime_planes hA (ε/2) (half_pos he))
    obtain ⟨Q,big,dvd⟩ := prime_multiple M (max L (Nat.succPNat n))
    have hL := (le_max_left L (Nat.succPNat n)).trans big
    have hn : n ≤ Q.period.val := (Nat.le_succ n).trans ((le_max_right L (Nat.succPNat n)).trans big)
    obtain ⟨P,full,off,hp⟩ := large _ hL dvd Q.prime
    refine ⟨Q,hn,P,full,off,?_⟩
    change |(P.card:ℝ)/Real.sqrt Q.period-Real.sqrt 2| < ε
    exact (abs_sub_le _ ((A.card:ℝ)/Real.sqrt M) _).trans_lt
      ((add_lt_add hp near).trans_eq (add_halves ε))
  choose Q big P full off near using W
  have grow := tendsto_atTop_mono big tendsto_id
  refine ⟨Q,grow,P,(sqrt_normalization grow _ _).mp ?_,fun n => ⟨full n,off n⟩⟩
  apply (tendsto_iff_dist_tendsto_zero).mpr
  simpa only [Real.dist_eq] using squeeze_zero (fun n => abs_nonneg _)
    (fun n => (near n).le) tendsto_one_div_add_atTop_nhds_zero_nat

theorem full_to_almost (h : FullDirections) : AlmostDirections := by
  obtain ⟨Q,grow,P,sz,exactCover⟩ := h
  refine ⟨Q,grow,P,sz,?_,?_⟩
  · apply (sqrt_normalization grow _ _).mp
    have limit := (Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)).const_div_atTop (1:ℝ)
    apply squeeze_zero (fun _ => by positivity) _ limit
    intro n
    exact div_le_div_of_nonneg_right (by exact_mod_cast (exactCover n).2) (Real.sqrt_nonneg _)
  · have z (n : ℕ) : missingSlopes (P n)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun t ht => (mem_filter.mp ht).2 ((exactCover n).1.1 _)
    simp [z]

theorem almost_directions_to_green (h : AlmostDirections) : OrdinaryLimit := by
  obtain ⟨Q,grow,P,sz,thin,miss⟩ := h
  replace sz := (sqrt_normalization grow _ _).mpr sz
  replace thin := (sqrt_normalization grow _ _).mpr thin
  replace miss := (order_normalization grow _ _).mpr miss
  let A := fun n => cyclicPart (Q n).period (P n)
  have budget (n : ℕ) := cyclic_part_budget (Q n).period (P n)
  apply green_iff_approximate_strict.mpr
  refine ⟨fun n => (Q n).period,grow,A,?_,?_⟩
  · have limit := sz.sub thin
    rw [sub_zero] at limit
    refine limit.congr (fun n => ?_)
    change _ = ((cyclicPart (Q n).period (P n)).card:ℝ)/Real.sqrt (Q n).period
    rw [← sub_div]
    congr 1
    have eq : ((cyclicPart (Q n).period (P n)).card:ℝ)+(outliers (P n)).card=(P n).card := by
      exact_mod_cast (budget n).1
    linarith
  · have limit := miss.add (thin.mul sz)
    simp only [zero_mul,add_zero] at limit
    apply squeeze_zero (fun _ => by positivity) _ limit
    intro n
    have hn : 0 < ((Q n).period:ℝ) := by positivity
    have le : ((strictSums (A n))ᶜ.card:ℝ) ≤
        (missingSlopes (P n)).card+((outliers (P n)).card:ℝ)*(P n).card := by
      exact_mod_cast (budget n).2
    change _ ≤ _/_ + (_/Real.sqrt _)*(_/Real.sqrt _)
    rw [div_mul_div_comm,← sq,Real.sq_sqrt hn.le,← add_div]
    exact div_le_div_of_nonneg_right le hn.le

theorem green_iff_almost_directions : OrdinaryLimit ↔ AlmostDirections :=
  ⟨fun h => full_to_almost (green_to_full_directions h),almost_directions_to_green⟩

theorem green_iff_full_directions : OrdinaryLimit ↔ FullDirections :=
  ⟨green_to_full_directions,fun h => almost_directions_to_green (full_to_almost h)⟩

end Green33Hyperbola

#print axioms Green33Hyperbola.green_iff_almost_directions
#print axioms Green33Hyperbola.green_iff_full_directions
