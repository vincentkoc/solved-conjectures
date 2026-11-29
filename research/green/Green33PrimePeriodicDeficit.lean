import Green33PrimeQuadraticForms
import Green33QuadraticResidueCovers

/-! Periodic covers for all bounded-deficit sizes at a fixed prime three modulo four. -/
namespace Green33PeriodicDeficit
open Finset Green33RationalTrace Green33AbelianDefect
open scoped Classical
/-- At a fixed prime divisor three modulo four and any bounded deficit,
eligible exact sizes admit periodic covers of arbitrarily small density. -/
theorem prime_periodic (H p:ℕ) (prime:p.Prime) (cls:p%4=3) : PeriodicNull (occursAt H p) := by
  classical
  obtain ⟨L,C,enc⟩:=prime_quadratics H p prime cls
  let U:=(Icc (-(p:ℤ)) (p:ℤ)).erase 0
  let E:=Icc (-(C:ℤ)) (C:ℤ)
  let hit (u e:ℤ) (k:ℕ):Prop:=∃ z:ℤ,z^2=(k:ℤ)*u^2+e
  have null:= PeriodicNull.finite_union U (fun u k=>∃ e∈E,hit u e k) (by
    intro u hu; exact PeriodicNull.finite_union E (hit u) (fun e _=>quadratic_periodic u e (mem_erase.mp hu).1))
  apply ((periodic_initial L).union null).mono
  intro k ex
  rcases lt_or_ge k L with small|late
  · exact Or.inl small
  · obtain ⟨u,z,e,non,_,ub,_,eq,_,eb⟩:=enc k late ex
    exact Or.inr ⟨u,mem_erase.mpr ⟨non,mem_Icc.mpr (abs_le.mp (ub.trans (by omega)))⟩,e,mem_Icc.mpr (abs_le.mp eb),z,eq⟩
#print axioms prime_periodic
end Green33PeriodicDeficit
