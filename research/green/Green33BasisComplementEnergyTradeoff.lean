import Green33DoubledBasisEnergy
import Green33SeparateExcessPowers
import Green33ComplementAveragedRows
import Green33ComplementSecondOrder

/-! A two-parameter obstruction to a basis having an efficient translate cover. -/

namespace Green33ComplementEnergy

open Finset Green33Projection Green33MixedKernel Green33Multiplicity Green33ReflectionRigidity
open scoped Pointwise Classical

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem two_costs (B C : Finset G) (BB : B+B=univ) (BC : B+C=univ)
    (k : ℕ) (fiber : ∀ z,(univ.filter (fun x : G => x+x=z)).card ≤ k)
    (t u : ℝ) (ht : 1 ≤ t) (hu : 1 ≤ u)
    (basis : (B.card:ℝ)^2+B.card-2*Fintype.card G ≤ t*B.card)
    (mixCost : (B.card:ℝ)*C.card-Fintype.card G ≤ u*B.card) :
    (B.card:ℝ) ≤ 65536*max (((k:ℝ)+1)*t^4) (t^2*u^3) := by
  obtain ⟨s,_,maxR⟩ := exists_max_image univ (reps B) univ_nonempty
  obtain ⟨y,_,maxM⟩ := exists_max_image univ (fun z => (shiftOverlap B C z).card) univ_nonempty
  let r := reps B s
  let m := (shiftOverlap B C y).card
  let e := B.card*C.card-Fintype.card G
  let g := (exceptional B C s).card
  have mass := mixed_surplus B C BC
  have ecount : B.card*C.card=Fintype.card G+e := by dsimp [e]; omega
  have mc : m ≤ C.card := card_filter_le ..
  have mo := shift_overlap_cost B C BC y
  change m^2+_ ≤ m+_ at mo
  rw [ecount,Nat.mul_add] at mo
  have mq : m^2 ≤ m+2*e := by omega
  have rr : ∀ z,reps B z ≤ r := fun z => maxR z (mem_univ _)
  have one : 1 ≤ r := (cover_counts_le B BB s).1
  have row := averaged_row_bound B C s BB BC m (fun z => maxM z (mem_univ _))
  rw [mix_self] at row
  change C.card*(2*C.card+r) ≤ B.card*C.card+m*e+g+2*C.card at row
  have ener : g^4 ≤ k*C.card^5 * B.addEnergy B := calc
    _ ≤ _ := exceptional_energy B C s
    _ ≤ C.card^5*(k * B.addEnergy B) := Nat.mul_le_mul_left _ (doubled_energy B k fiber)
    _ = _ := by ring
  have cap := basis_energy_budget B BB r rr
  have eneR : (g:ℝ)^4 ≤ (k:ℝ)*C.card^5 * B.addEnergy B := by exact_mod_cast ener
  have rawR : (B.addEnergy B:ℝ)+2*r*Fintype.card G ≤
      2*(B.card:ℝ)^2+r*((B.card:ℝ)^2+B.card) := by exact_mod_cast cap
  have bound : (B.addEnergy B:ℝ) ≤ 2*(B.card:ℝ)^2+r*((B.card:ℝ)^2+B.card-2*Fintype.card G) := by
    linarith only [rawR]
  have countR : (B.card:ℝ)*C.card = Fintype.card G+(e:ℝ) := by exact_mod_cast ecount
  exact separated_budget (b := (B.card:ℝ)) (c := (C.card:ℝ)) (n := (Fintype.card G:ℝ))
    (r := (r:ℝ)) (e := (e:ℝ)) (m := (m:ℝ)) (g := (g:ℝ)) (k := (k:ℝ))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast one) (Nat.cast_nonneg _) ht hu (by exact_mod_cast mc) countR
    (by exact_mod_cast order_bound B BB) basis (by linarith only [mixCost,countR])
    (cap_surplus B BB r rr) (by exact_mod_cast mq)
    (eneR.trans (mul_le_mul_of_nonneg_left bound (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)))) (by exact_mod_cast row)

/-- Every cover with at most b repeated pairs satisfies the same fourth-power
basis obstruction as an exact tiling. -/
theorem near_tiling (B C : Finset G) (BB : B+B=univ) (BC : B+C=univ)
    (k : ℕ) (fiber : ∀ z,(univ.filter (fun x : G => x+x=z)).card ≤ k)
    (t : ℝ) (ht : 1 ≤ t)
    (basis : (B.card:ℝ)^2+B.card-2*Fintype.card G ≤ t*B.card)
    (eff : B.card*C.card ≤ Fintype.card G+B.card) :
    (B.card:ℝ) ≤ 65536*((k:ℝ)+1)*t^4 := by
  have effR : (B.card:ℝ)*C.card ≤ Fintype.card G+B.card := by exact_mod_cast eff
  have calcBound := two_costs B C BB BC k fiber t 1 ht le_rfl basis
    (by linarith only [effR] : (B.card:ℝ)*C.card-Fintype.card G ≤ 1*B.card)
  have high : t^2 ≤ ((k:ℝ)+1)*t^4 :=
    (pow_le_pow_right₀ ht (show 2 ≤ 4 by decide)).trans
      (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans ht) _) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  simpa only [one_pow,mul_one,max_eq_left high,mul_assoc] using calcBound

theorem cover_cost_when_basis_is_small (B C : Finset G) (BB : B+B=univ) (BC : B+C=univ)
    (k : ℕ) (fiber : ∀ z,(univ.filter (fun x : G => x+x=z)).card ≤ k)
    (t u : ℝ) (ht : 1 ≤ t) (hu : 1 ≤ u)
    (basis : (B.card:ℝ)^2+B.card-2*Fintype.card G ≤ t*B.card)
    (mixCost : (B.card:ℝ)*C.card-Fintype.card G ≤ u*B.card)
    (large : 65536*(((k:ℝ)+1)*t^4)<B.card) :
    (B.card:ℝ) ≤ 65536*t^2*u^3 := by
  have main := two_costs B C BB BC k fiber t u ht hu basis mixCost
  rcases le_total (((k:ℝ)+1)*t^4) (t^2*u^3) with h|h
  · simpa only [max_eq_right h,mul_assoc] using main
  rw [max_eq_left h] at main
  linarith only [main,large]

#print axioms two_costs
#print axioms near_tiling
#print axioms cover_cost_when_basis_is_small

end Green33ComplementEnergy
