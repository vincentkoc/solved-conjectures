import Mathlib

/-! Cardinality of a power fibre in a finite cyclic group. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open scoped Classical

variable {G : Type*} [CommGroup G] [IsCyclic G] [Finite G]

theorem power_range (n : ℕ) :
    (powMonoidHom n : G →* G).range =
      (powMonoidHom (Nat.card G/(Nat.card G).gcd n) : G →* G).ker := by
  let M := Nat.card G
  let g := M.gcd n
  have gm : g∣M := Nat.gcd_dvd_left ..
  have gn : g∣n := Nat.gcd_dvd_right ..
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨b,rfl⟩
    change (b^n)^(M/g)=1
    rw [←pow_mul,←orderOf_dvd_iff_pow_eq_one]
    apply (orderOf_dvd_natCard (x:=b)).trans
    obtain ⟨s,hs⟩ := gn
    refine ⟨s,?_⟩
    calc n*(M/g) = (M/g*g)*s := by rw [hs];ring
         _ = M*s := by rw [Nat.div_mul_cancel gm]
  · rw [IsCyclic.card_powMonoidHom_ker,IsCyclic.card_powMonoidHom_range,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd gm)]

theorem power_fibre_card (n : ℕ) (a : G) :
    Nat.card {b : G // b^n=a} =
      if (Nat.card G).gcd n ∣ Nat.card G/orderOf a then (Nat.card G).gcd n else 0 := by
  let f : G →* G := powMonoidHom n
  have hit : (∃ b : G,b^n=a) ↔ (Nat.card G).gcd n ∣ Nat.card G/orderOf a := by
    change a∈f.range ↔ _
    rw [show f.range=_ from power_range (G:=G) n]
    change a^_ = 1 ↔ _
    rw [←orderOf_dvd_iff_pow_eq_one,Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left ..),
      Nat.dvd_div_iff_mul_dvd (orderOf_dvd_natCard (x:=a)),Nat.mul_comm]
  split
  · rename_i dvd
    obtain ⟨b,rfl⟩ := hit.mpr dvd
    exact (Nat.card_congr (f.fiberEquivKer b)).trans (IsCyclic.card_powMonoidHom_ker G n)
  · rename_i nd
    let : IsEmpty {b : G // b^n=a} := ⟨fun b => nd (hit.mp ⟨b,b.property⟩)⟩
    simp

#print axioms power_range
#print axioms power_fibre_card
end Arxiv.«2211.10788».HosoyaCoindexFibres
