import FormalConjectures.Wikipedia.ColossallyAbundantNumber
import Mathlib.Tactic

/-! Common maximizers delimit an interval in the original non-strict sequence. -/

set_option pp.fullNames true

open scoped ArithmeticFunction.sigma
open Real

namespace ColossallyAbundantNumber.PrimeTransitions

noncomputable def weight (ε : ℝ) (n : ℕ) : ℝ := (σ 1 n : ℝ)/(n:ℝ)^(1+ε)

def Maximizes (ε : ℝ) (n : ℕ) : Prop := 1<n ∧ ∀ k : ℕ, 1<k → weight ε k ≤ weight ε n

theorem original_iff (n : ℕ) : IsColossallyAbundant n ↔ ∃ ε : ℝ, 0<ε ∧ Maximizes ε n := by
  constructor
  · rintro ⟨hn,ε,hε,h⟩
    exact ⟨ε,hε,hn,h⟩
  · rintro ⟨ε,hε,hn,h⟩
    exact ⟨hn,ε,hε,h⟩

private theorem log_weight {n : ℕ} (hn : 0<n) (ε : ℝ) :
    log (weight ε n)=log (σ 1 n : ℝ)-(1+ε)*log n := by
  have ns : 0 < (σ 1 n:ℝ) := by exact_mod_cast ArithmeticFunction.sigma_pos 1 n hn.ne'
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  rw [weight,log_div ns.ne' (Real.rpow_pos_of_pos pos _).ne',Real.log_rpow pos]

private theorem compare_logs {m n : ℕ} (hm : 0 < m) (hn : 0<n) {ε : ℝ}
    (cmp : weight ε m ≤ weight ε n) :
    log (σ 1 m : ℝ)-(1+ε)*log m ≤ log (σ 1 n : ℝ)-(1+ε)*log n := by
  rw [←log_weight hm,←log_weight hn]
  apply Real.log_le_log _ cmp
  unfold weight
  positivity

/-- An interior maximizer of the weak sequence between two maximizers at ε can
be supported only at ε. -/
theorem interior_parameter {m n z : ℕ} {ε δ : ℝ} (hm : Maximizes ε m)
    (hn : Maximizes ε n) (hz : Maximizes δ z) (a : m<z) (b : z<n) : δ=ε := by
  have pm : 0 < m := by have := hm.1; omega
  have pz : 0<z := by omega
  have pn : 0<n := by omega
  have l := Real.log_lt_log (by exact_mod_cast pm : (0:ℝ) < m) (by exact_mod_cast a : (m:ℝ)<z)
  have u := Real.log_lt_log (by exact_mod_cast pz : (0:ℝ)<z) (by exact_mod_cast b : (z:ℝ)<n)
  rcases lt_trichotomy δ ε with lt|eqn|gt
  · have x := compare_logs pz pn (hn.2 z hz.1)
    have y := compare_logs pn pz (hz.2 n hn.1)
    nlinarith only [x,y,mul_pos (sub_pos.mpr lt) (sub_pos.mpr u)]
  · exact eqn
  · have x := compare_logs pz pm (hm.2 z hz.1)
    have y := compare_logs pm pz (hz.2 m hm.1)
    nlinarith only [x,y,mul_pos (sub_pos.mpr gt) (sub_pos.mpr l)]

/-- If no other maximizer at the common parameter lies between two tied values,
they are consecutive for the original non-strict convention. -/
theorem consecutive_of_common {m n : ℕ} {ε : ℝ} (hε : 0<ε) (lt : m<n)
    (hm : Maximizes ε m) (hn : Maximizes ε n)
    (gap : ∀ z : ℕ, m<z → z<n → ¬Maximizes ε z) : AreConsecutiveColossallyAbundant m n := by
  refine ⟨lt,(original_iff m).mpr ⟨ε,hε,hm⟩,(original_iff n).mpr ⟨ε,hε,hn⟩,?_⟩
  intro z a b h
  obtain ⟨δ,_,hz⟩ := (original_iff z).mp h
  obtain rfl := interior_parameter hm hn hz a b
  exact gap z a b hz

end ColossallyAbundantNumber.PrimeTransitions

#print axioms ColossallyAbundantNumber.PrimeTransitions.interior_parameter
#print axioms ColossallyAbundantNumber.PrimeTransitions.consecutive_of_common
