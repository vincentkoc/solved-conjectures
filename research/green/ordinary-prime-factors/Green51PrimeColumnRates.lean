import Green51PrimeProductColumns
import Green51DilatedPrimeCounts

/-! # Uniform prime-count estimates inside integer product columns -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Filter Finset Real Green51RootSizeSieve
open scoped Classical Topology BigOperators

theorem dyadic_rate (pnt : PrimeCountLaw) :
    Tendsto (fun n : ℕ => ((primeInterval (n/2) n).card:ℝ)*log n/n) atTop (𝓝 (1/2)) := by
  have lim := pnt.sub (dilated_count pnt (s:=2) (by decide))
  norm_num at lim
  convert lim using 1
  funext n
  rw [primeInterval_card _ _ (Nat.div_le_self ..),Nat.cast_sub (Nat.monotone_primeCounting (Nat.div_le_self ..))]
  ring

theorem column_cutoffs (pnt : PrimeCountLaw) : ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
    ((primeInterval (n/2) n).card:ℝ)*log n ≥ n/4 ∧ (n.primeCounting:ℝ)*log n ≤ 2*n := by
  have low := (dyadic_rate pnt).eventually_const_lt (by norm_num : (1/4:ℝ)<1/2)
  have hi := pnt.eventually_lt_const (by norm_num : (1:ℝ)<2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (low.and hi)
  refine ⟨max N 2,le_max_right ..,?_⟩
  intro n hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨a,b⟩ := hN n ((le_max_left ..).trans hn)
  exact ⟨by linarith [(lt_div_iff₀ np).mp a], by linarith [(div_lt_iff₀ np).mp b]⟩

theorem column_upper {X Y a : ℕ} (yp : 2≤Y) (ap : 0<a)
    (rate : ∀ n ≥ Y, (n.primeCounting:ℝ)*log n ≤ 2*n) :
    ((highPrimes X Y a).card:ℝ) * log Y ≤ 2*(X:ℝ)*(a:ℝ)⁻¹ := by
  by_cases ok : Y≤X/a
  · have cnt : (highPrimes X Y a).card≤(X/a).primeCounting := by
      rw [←Nat.primesLE_card_eq_primeCounting]
      exact card_filter_le ..
    have sy : (1:ℝ)≤Y := by exact_mod_cast (show 1≤Y by omega)
    have logs := log_le_log (by linarith : (0:ℝ)<Y) (by exact_mod_cast ok : (Y:ℝ)≤(X/a:ℕ))
    have rc : ((highPrimes X Y a).card:ℝ) ≤ (X/a).primeCounting := by exact_mod_cast cnt
    have ap' : (0:ℝ)<a := by exact_mod_cast ap
    have flo : ((X/a:ℕ):ℝ)*(a:ℝ) ≤ X := by exact_mod_cast Nat.div_mul_le_self X a
    have bound := mul_le_mul rc logs (log_nonneg sy) (by positivity)
    apply (bound.trans (rate _ ok)).trans
    rw [←div_eq_mul_inv,le_div_iff₀ ap']
    linarith
  · have empty : highPrimes X Y a=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨mem,lo⟩ := mem_filter.mp h
      exact ok (lo.trans (Nat.mem_primesLE.mp mem).1)
    rw [empty]; simp; positivity

theorem column_lower {X Y a : ℕ} (yp : 2≤Y) (ap : 0<a) (yfit : Y≤X/a)
    (rate : ∀ n ≥ Y, ((primeInterval (n/2) n).card:ℝ)*log n ≥ n/4) :
    (X:ℝ)*(a:ℝ)⁻¹ / 8 ≤ ((primeInterval (X/a/2) (X/a)).card:ℝ)*log X := by
  have ua : X/a≤X := Nat.div_le_self ..
  have up : (0:ℝ)<(X/a:ℕ) := by exact_mod_cast (show 0<X/a by omega)
  have lg := log_le_log up (by exact_mod_cast ua : ((X/a:ℕ):ℝ)≤X)
  have low := (rate _ yfit).trans (mul_le_mul_of_nonneg_left lg (by positivity))
  have lt := Nat.lt_mul_div_succ X ap
  have upper : (X:ℝ) < (a:ℝ)*(((X/a:ℕ):ℝ)+1) := by exact_mod_cast lt
  have apos : (0:ℝ)<a := by exact_mod_cast ap
  have fir : (X:ℝ)/a ≤ 2*((X/a:ℕ):ℝ) := by
    rw [div_le_iff₀ apos]
    have unit : 1≤((X/a:ℕ):ℝ) := by exact_mod_cast (show 1≤X/a by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr unit) apos.le]
  rw [←div_eq_mul_inv]
  linarith

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.dyadic_rate
#print axioms Green51OrdinaryPrimeSpectra.column_cutoffs
#print axioms Green51OrdinaryPrimeSpectra.column_upper
#print axioms Green51OrdinaryPrimeSpectra.column_lower
