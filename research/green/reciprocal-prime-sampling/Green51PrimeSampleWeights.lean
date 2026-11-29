import Green51LogWeightedPrimes
import HosoyaPrimeHarmonicBounds

/-! # The reciprocal-prime sampling weights and their uniform window bounds -/

open scoped Pointwise

namespace Green51PrimeTupleSpectra

open Finset Real Filter
open scoped Classical Topology BigOperators

noncomputable def mass (X : ℕ) : ℝ := ∑ p∈X.primesLE, (p:ℝ)⁻¹

theorem mass_pos {X : ℕ} (large : 2≤X) : 0 < mass X := by
  have h : 2∈X.primesLE := Nat.mem_primesLE.mpr ⟨large,Nat.prime_two⟩
  have lb := single_le_sum (f:=fun p : ℕ => (p:ℝ)⁻¹) (fun i _ => by positivity) h
  exact lt_of_lt_of_le (by norm_num : 0 < ((2:ℕ):ℝ)⁻¹) lb

theorem mass_grows : Tendsto mass atTop atTop := by
  have xx : Tendsto (fun X : ℕ => (X:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have loglim := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp xx)
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_atTop.mp loglim (b+2)),eventually_ge_atTop 1] with X hh hx
  have w := Arxiv.«2211.10788».DivisorWindows.log_log_le_prime_weight hx
  have inc : (∑ p∈(X+1).primesBelow, 1/((p:ℝ)+1)) ≤ mass X := by
    change _≤∑ p∈X.primesLE, (p:ℝ)⁻¹
    rw [show (X+1).primesBelow=X.primesLE from rfl]
    apply sum_le_sum
    intro p h
    have pp : (0:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp h).2.pos
    rw [←one_div (p:ℝ)]; exact one_div_le_one_div_of_le pp (by linarith)
  push_cast at w
  change b+2≤log (log ((X:ℝ)+1)) at hh
  linarith only [w,inc,hh]

noncomputable def sampleWeight (X : ℕ) (p : ↥X.primesLE) : ℝ := ((p.val:ℝ)⁻¹)/mass X

theorem weight_nonneg (X : ℕ) (p : ↥X.primesLE) : 0 ≤ sampleWeight X p := by
  exact div_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)

theorem weight_total {X : ℕ} (large : 2≤X) : ∑ p,sampleWeight X p=1 := by
  unfold sampleWeight
  rw [←sum_div]
  have eq : ∑ p : ↥X.primesLE,(p.val:ℝ)⁻¹=mass X := by
    simpa only [mass,attach_eq_univ] using sum_attach X.primesLE (fun p : ℕ => (p:ℝ)⁻¹)
  rw [eq,div_self (mass_pos large).ne']

theorem prime_weight_filter (X : ℕ) (P : ℕ→Prop) [DecidablePred P] :
    (∑ p : ↥X.primesLE, sampleWeight X p * (if P p.val then 1 else 0))=
      (∑ p∈X.primesLE.filter P,(p:ℝ)⁻¹)/mass X := by
  calc
    _ = (∑ p : ↥X.primesLE, if P p.val then (p.val:ℝ)⁻¹ else 0)/mass X := by
      rw [sum_div]
      apply sum_congr rfl
      intro p _
      by_cases h : P p.val <;> simp [sampleWeight,h]
    _ = _ := by
      rw [sum_filter]
      exact congrArg (fun x : ℝ => x/mass X) (sum_attach X.primesLE (fun p : ℕ => if P p then (p:ℝ)⁻¹ else 0))

theorem small_weight {X : ℕ} (large : 2≤X) (K : ℕ) :
    (∑ p : ↥X.primesLE, sampleWeight X p*(if p.val≤K then 1 else 0)) ≤ mass K/mass X := by
  rw [prime_weight_filter X (fun p => p≤K)]
  apply div_le_div_of_nonneg_right _ (mass_pos large).le
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro p h
  obtain ⟨mem,le⟩ := mem_filter.mp h
  exact Nat.mem_primesLE.mpr ⟨le,(Nat.mem_primesLE.mp mem).2⟩

theorem window_weight {X : ℕ} (large : 2≤X) (p : ↥X.primesLE) (e : ℕ) :
    (∑ q : ↥X.primesLE, sampleWeight X q*(if p.val≤q.val ∧ q.val≤p.val^e then 1 else 0))≤
      (2*e:ℝ)/mass X := by
  rw [prime_weight_filter X (fun q => p.val≤q ∧ q≤p.val^e)]
  apply div_le_div_of_nonneg_right _ (mass_pos large).le
  apply le_trans _ (power_band_bound (Nat.mem_primesLE.mp p.property).2.two_le e)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro q h
  obtain ⟨mem,lo,hi⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hi,(Nat.mem_primesLE.mp mem).2⟩,lo⟩

end Green51PrimeTupleSpectra

#print axioms Green51PrimeTupleSpectra.mass
#print axioms Green51PrimeTupleSpectra.mass_pos
#print axioms Green51PrimeTupleSpectra.mass_grows
#print axioms Green51PrimeTupleSpectra.sampleWeight
#print axioms Green51PrimeTupleSpectra.weight_nonneg
#print axioms Green51PrimeTupleSpectra.weight_total
#print axioms Green51PrimeTupleSpectra.prime_weight_filter
#print axioms Green51PrimeTupleSpectra.small_weight
#print axioms Green51PrimeTupleSpectra.window_weight
