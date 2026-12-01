import Erdos478UniformQuotientLaw
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The number of distinct sign cosets divides both the number of reduced
classes and the size of the sign alphabet. -/
namespace Erdos478.ParityResolved
open Function LowGapAction
open scoped Classical
noncomputable section

theorem card_dvd_of_onto {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (onto : Surjective f) : Fintype.card H ∣ Fintype.card G := by
  refine ⟨Fintype.card f.ker,?_⟩
  simpa only [Fintype.card_prod] using Fintype.card_congr (groupFibres f onto)

theorem quotient_orders {m : ℕ} [NeZero m] (W : Subgroup (Fin 14 → ℤˣ))
    (ψ : (ZMod m)ˣ →* (Fin 14 → ℤˣ) ⧸ W) (onto : Surjective ψ) :
    Fintype.card ((Fin 14 → ℤˣ) ⧸ W) ∣ m.totient ∧
      Fintype.card ((Fin 14 → ℤˣ) ⧸ W) ∣ 16384 := by
  constructor
  · simpa only [ZMod.card_units_eq_totient] using card_dvd_of_onto ψ onto
  · have size : Fintype.card (Fin 14 → ℤˣ)=16384 := by
      rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card ℤˣ=2 from by decide]
      decide
    rw [←size]
    exact card_dvd_of_onto (QuotientGroup.mk' W) (QuotientGroup.mk'_surjective W)

#print axioms card_dvd_of_onto
#print axioms quotient_orders
end
end Erdos478.ParityResolved
