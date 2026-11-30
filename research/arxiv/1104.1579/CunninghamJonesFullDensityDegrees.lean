import CunninghamJonesPrimeGridDensity
import CunninghamJonesTypicalBinaryOrders

/-! The square-root order criterion selects a set of prime degrees of relative density one. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Classical Topology
noncomputable section

theorem sufficient_order_density {L : ℕ→ℕ} (grow : Tendsto L atTop atTop) :
    Tendsto (fun X : ℕ => (((range (X+1)).filter (sufficientOrder L)).card:ℝ)/X.primeCounting)
      atTop (𝓝 1) := by
  have rare := small_relative_prime_count (prime_grid_interpolate (short_degrees_mono L) (short_degrees_grid grow))
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub rare
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
  let P := (range (X+1)).filter Nat.Prime
  have pp : P.card=X.primeCounting := by simp [P,Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  have split := card_filter_add_card_filter_not (s:=P) (p:=sufficientOrder L)
  have pos : (X.primeCounting:ℝ)≠0 := by
    exact_mod_cast (fun h => by have := Nat.primeCounting_eq_zero_iff.mp h;omega : X.primeCounting≠0)
  have eq : P.filter (sufficientOrder L)=(range (X+1)).filter (sufficientOrder L) := by
    ext q
    simp only [P,mem_filter]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,z.2.1⟩,z.2⟩⟩
  have neg : P.filter (fun q => ¬sufficientOrder L q)=shortDegrees L X := by
    ext q
    simp [P,shortDegrees,and_assoc]
  rw [eq,neg,pp] at split
  have re : ((((range (X+1)).filter (sufficientOrder L)).card:ℝ)+(shortDegrees L X).card)=X.primeCounting := by
    exact_mod_cast split
  change 1-_/((X.primeCounting:ℝ))=_/_
  field_simp
  linarith only [re]

#print axioms sufficient_order_density
end
end CunninghamChain.JonesFactorCounting
