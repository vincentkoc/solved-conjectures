import Erdos478EarlyFactorialObservations
import Erdos478ShortMomentIdentifiability

/-! A population of size at most 2^(10j) with factorial pair energy
has its whole occupied histogram determined by O((j+1)2^(3j)) counts. -/
namespace Erdos478.ProfileRecovery
open Finset FiberLogSurvival BirthdayBounds
open scoped Classical

def sampleCutoff (j : ℕ) : ℕ := 20*2^(3*j)+2*2^(3*j)*(10*j+2)+1

theorem cutoff_size (j : ℕ) : sampleCutoff j=(24+20*j)*2^(3*j)+1 := by
  unfold sampleCutoff
  ring

theorem dyadic_budgets {N j : ℕ} (size : N≤2^(10*j)) :
    N+N<2^(10*j+2) ∧ 2*(10*N*N.sqrt)≤(20*2^(3*j))*(2^(3*j))^4 := by
  have p : 0<(2:ℕ)^(10*j) := by positivity
  have sq : (2:ℕ)^(10*j)=(2^(5*j))^2 := by rw [←pow_mul];congr 1;omega
  have root := Nat.sqrt_le_sqrt size
  rw [sq,Nat.sqrt_eq'] at root
  refine ⟨by rw [pow_add];omega,?_⟩
  calc
    _ ≤ 2*(10*2^(10*j)*2^(5*j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ size) root)
    _ = 20*(2^(10*j)*2^(5*j)) := by ring
    _ = _ := by
      rw [←pow_add,←pow_mul,Nat.mul_assoc,←pow_add]
      congr 2
      omega

variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

omit [DecidableEq α] in
theorem occupied_histogram_count (V : Finset α) (f : α → β) (i : ℕ) :
    (histogram V f (V.image f)).count i=frequency (V.image f) (fun y ↦ (fiber V f y).card) i := by
  rw [histogram,Multiset.count_map]
  change ((V.image f).val.filter (fun y ↦ i=(fiber V f y).card)).card=
    ((V.image f).val.filter (fun y ↦ (fiber V f y).card=i)).card
  simp only [eq_comm (a:=i)]

omit [DecidableEq α] in
theorem histogram_zero (V : Finset α) (f : α → β) : (histogram V f (V.image f)).count 0=0 := by
  apply Multiset.count_eq_zero.mpr
  intro h
  obtain ⟨y,hy,eq⟩ := Multiset.mem_map.mp h
  have hit : y∈V.image f := hy
  have pos := occupied_card V f hit
  omega

theorem bounded_energy_recovery (V : Finset α) (f : α → β) (W : Finset γ) (g : γ → δ)
    {N j : ℕ} (vs : V.card=N) (ws : W.card=N) (size : N≤2^(10*j))
    (energy : pairMass (V.image f) (excess V f)≤10*N*N.sqrt)
    (dataEq : ∀ k,k≤sampleCutoff j → (collisionFree V f k).card=(collisionFree W g k).card) :
    histogram V f (V.image f)=histogram W g (W.image g) := by
  let a := fun y ↦ (fiber V f y).card
  let b := fun y ↦ (fiber W g y).card
  have elementaryEq (k) (hk : k≤sampleCutoff j) :
      elementary (V.image f) (fun y ↦ (a y:ℝ)) k=elementary (W.image g) (fun y ↦ (b y:ℝ)) k := by
    rw [elementary_sample V f k,elementary_sample W g k,dataEq k hk]
  have two : 2≤sampleCutoff j := by rw [cutoff_size];have := Nat.two_pow_pos (3*j);nlinarith
  have eq := energy_from_two (V.image f) a (W.image g) b two elementaryEq
  have ee : profileEnergy (V.image f) a≤10*N*N.sqrt := (pair_energy_eq V f) ▸ energy
  have bounds := dyadic_budgets size
  have unique := positive_histogram_unique (V.image f) a (W.image g) b (2^(3*j)) (10*j+2) (20*2^(3*j)) (by positivity)
    (by change (∑ y∈V.image f,(fiber V f y).card)+(∑ y∈W.image g,(fiber W g y).card)<_
        rw [sum_fiber_sizes,sum_fiber_sizes,vs,ws];exact bounds.1)
    (by rw [←eq];exact (show _+_≤2*(10*N*N.sqrt) by omega).trans bounds.2) elementaryEq
  apply Multiset.ext.mpr
  intro i
  cases i with
  | zero => rw [histogram_zero,histogram_zero]
  | succ i => rw [occupied_histogram_count,occupied_histogram_count];exact unique _ (by omega)

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.sampleCutoff
#print axioms Erdos478.ProfileRecovery.cutoff_size
#print axioms Erdos478.ProfileRecovery.dyadic_budgets
#print axioms Erdos478.ProfileRecovery.occupied_histogram_count
#print axioms Erdos478.ProfileRecovery.histogram_zero
#print axioms Erdos478.ProfileRecovery.bounded_energy_recovery
