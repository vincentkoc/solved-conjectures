import Green33QuintupleMultiplier
import Green33QuintupleSurplusPeak
import Green33EvenOrderDoublingCosets

/-! When the coefficient of the second dilation vanishes modulo five,
the exact energy forces a forbidden multiplier of the centered basis. -/
namespace Green33TopOrders
open Finset Green33CrossDilation Green33Multiplicity Green33ReflectionRigidity Green33EvenOrderDefect
open scoped Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem moore_prime_to_three (q k:ℕ) (size:2*q=k^2+1):q.Coprime 3:=by
  have sq:k^2%3=0 ∨ k^2%3=1:=by
    rw [pow_two,Nat.mul_mod]
    have b:=Nat.mod_lt k (by decide:0<3)
    interval_cases k%3 <;> decide
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)).symm

theorem singular_fifth_excluded (D:Finset G) (st:reflectedPart D 0=D) (big:20≤D.card)
    (size:2*Fintype.card G=D.card^2+1) (phase:D.card%5=1)
    (two:Function.Bijective (twice:G→G))
    (prof:∀ z:G,reps D z+diagonalReps D z=if z=0 then D.card+1 else 2) : False := by
  let g:=slopeCount D fourfold
  let b (z:G):=(D.filter (fun a=>5 • a=z)).card
  let φ:=(doubling G).comp (doubling G)
  have k5:(D.card:ZMod 5)=1:=by apply ZMod.val_injective;change D.card%5=1;exact phase
  have sq:D.card^2%5=1:=by rw [pow_two,Nat.mul_mod,phase]
  have order:Fintype.card G%5=1:=by omega
  have q5:(Fintype.card G:ZMod 5)=1:=by apply ZMod.val_injective;change Fintype.card G%5=1;exact order
  have cop5:(Nat.card G).Coprime 5:=by
    rw [Nat.card_eq_fintype_card]
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide:Nat.Prime 5)).mpr (by omega)).symm
  have cop3:(Nat.card G).Coprime 3:=by rw [Nat.card_eq_fintype_card];exact moore_prime_to_three _ _ size
  have inj5:=cop5.nsmul_right_bijective (G:=G) |>.1
  have single (z:G):b z≤1:=card_le_one.mpr fun _ ha _ hb=>inj5 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have bm:(∑ z,b z)=D.card:=by simpa [b] using sum_card_fiberwise_eq_card_filter D univ (fun a:G=>5 • a)
  have gm:(∑ z,g z)=D.card^2:=by rw [pow_two];exact labeled_mass D D φ
  have law (z:G):(g z+b z)%5=2:=by
    have h:=exact_coefficient D 1 two prof z
    dsimp only at h
    rw [k5,q5] at h
    norm_num at h
    have rr:((g z+b z:ℕ):ZMod 5)=2:=by
      push_cast;dsimp only [g,b];linear_combination h
    exact congrArg ZMod.val rr |>.trans (by rfl)
  have off (z:G) (nz:z≠0):reps D z≤2:=by have e:=prof z;rw [if_neg nz] at e;omega
  have en:=(automorphic_moments D φ (two.comp two) st off).1
  obtain ⟨s,h⟩:=single_quintuple_surplus g b D.card big phase single size gm bm law en
  apply no_quintuple_peak D st (by omega) two.1 cop3.nsmul_right_bijective.1 inj5 s
  intro z;have v:=h z;by_cases eq:z=s <;> simpa [eq,g,b] using v

#print axioms moore_prime_to_three
#print axioms singular_fifth_excluded
end Green33TopOrders
