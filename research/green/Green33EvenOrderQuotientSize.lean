import Green33EvenOrderDoublingCosets

/-! At one unit of squared deficit the binary quotient has order two
or four according to the number of reflection-fixed labels. -/
namespace Green33EvenOrderDefect
open Finset Green33TorsionDeficit Green33Multiplicity Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem kernel_size : Nat.card (doubling G).ker=(twoTorsion G).card:=by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1;ext x;simp [twoTorsion,doubling,AddMonoidHom.mem_ker]

theorem binary_size (D:Finset G) (st:reflectedPart D 0=D) (full:D+D=univ)
    (size:D.card^2=2*Fintype.card G+1) (odd:D.card%2=1):
    (twoTorsion G).card=diagonalReps D 0+1 := by
  obtain ⟨kind,cap,_⟩:=one_surplus_profile D st full odd size
  have qeven:2∣Fintype.card G:=by
    have eq:=congrArg (fun n:ℕ=>n%4) size
    have sq:D.card^2%4=(D.card%4)*(D.card%4)%4:=by rw [pow_two,Nat.mul_mod]
    change D.card^2%4=(2*Fintype.card G+1)%4 at eq
    rw [sq] at eq
    have small:=Nat.mod_lt D.card (by decide:0<4)
    interval_cases D.card%4 <;> omega
  let _ : Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  obtain ⟨a,order⟩:=exists_prime_addOrderOf_dvd_card 2 qeven
  have hp:2 • a=0:=by rw [←order,addOrderOf_nsmul_eq_zero]
  have mem:a∈(doubling G).ker:=by change a+a=0;simpa only [two_nsmul] using hp
  have div:2∣(twoTorsion G).card:=by
    rw [←kernel_size,←order]
    exact (doubling G).ker.addOrderOf_dvd_natCard mem
  have count:diagonalReps D 0≤(twoTorsion G).card:=
    card_le_card (fun x hx=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
  omega

omit [Fintype G] [DecidableEq G] in
theorem projection_binary (v:DoubleQuot G):v+v=0:=by
  obtain ⟨x,rfl⟩:=QuotientAddGroup.mk'_surjective (doubling G).range v
  change projection G x+projection G x=0
  rw [←map_add,projection_zero]
  exact ⟨_,rfl⟩

#print axioms binary_size
#print axioms projection_binary
end Green33EvenOrderDefect
