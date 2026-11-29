import Green51SlopeTransport

/-! # The squared excess in a field-slope lift -/

open Finset
open scoped Classical
namespace Green51SlopeFibres
local notation "F" => ZMod 2

variable {I G K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Module F G] [DecidableEq G]
  [Fintype G] [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem energy_lift (f : I → G) (s : I ↪ K) (origin : mass f 0=2) :
    excessEnergy (lineLabel f s) = (Fintype.card K)^2*excessEnergy f +
      (Fintype.card K)^2*Fintype.card I*(Fintype.card K-1) := by
  let q := Fintype.card K
  have point (p : G×K×K) : (mass (lineLabel f s) p-2)^2 =
      (mass f p.1-2)^2+(if p∈spikes (G:=G) s then q^2 else 0) := by
    rcases p with ⟨w,u,v⟩
    simp only [mass_lift,spike_mem]
    by_cases active : w=0 ∧ u≠0 ∧ ∃ i,s i*u=v
    · simp [active,origin,q]
    · simp [active]
  have first : (∑ p:G×K×K,(mass f p.1-2)^2) = q^2*excessEnergy f := by
    simp [Fintype.sum_prod_type,excessEnergy,q,pow_two,mul_sum,Nat.mul_assoc]
  have second : (∑ p:G×K×K,if p∈spikes (G:=G) s then q^2 else 0) =
      (spikes (G:=G) s).card*q^2 := by rw [←sum_filter];simp
  change (∑ p,(mass (lineLabel f s) p-2)^2)=_
  simp_rw [point]
  rw [sum_add_distrib,first,second,spike_count]
  dsimp only [q]
  ring

end Green51SlopeFibres
#print axioms Green51SlopeFibres.energy_lift
