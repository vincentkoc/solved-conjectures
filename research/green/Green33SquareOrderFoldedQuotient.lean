import Green33SquareOrderProjectedLaws
import Green33AbelianTorsionObstruction

/-! The projected mask lives on a group of order precisely m².
The projection kills the unique nonzero involution of the original group. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect Green33TorsionDeficit Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem fold_at_square (m:ℕ) (size:Fintype.card G=2*m^2) (D:Finset G)
    (dc:D.card=2*m) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ):
    ∃ S:AddSubgroup G,Nat.card (G⧸S)=m^2 ∧ (twoTorsion G).card=2 ∧
      ∀ [Fintype (G⧸S)],Nonempty (Profile (G⧸S) (2*m:ℕ)):=by
  have eq:D.card^2=2*Fintype.card G:=by rw [dc,size];ring
  have cap:=reflected_budget D c stable full 0 (by omega)
  have small:(twoTorsion G).card≤2:=by norm_num at cap;omega
  let _ : Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  obtain ⟨u,hu⟩:=exists_prime_addOrderOf_dvd_card (G:=G) 2 (size ▸ dvd_mul_right _ _)
  have ne:u≠0:=by rintro rfl;simp at hu
  have uz:u+u=0:=by rw [←two_nsmul,←hu];exact addOrderOf_nsmul_eq_zero _
  have inc:({0,u}:Finset G)⊆twoTorsion G:=by
    intro a ha
    rcases mem_insert.mp ha with h|h
    · subst a;simp [twoTorsion]
    · rw [mem_singleton.mp h];exact mem_filter.mpr ⟨mem_univ _,uz⟩
  have lower:=card_le_card inc
  simp [Ne.symm ne] at lower
  have tc:(twoTorsion G).card=2:=by omega
  let S:=(doubling G).ker
  have sc:Nat.card S=2:=by
    rw [←tc,Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1;ext x;simp [S,AddMonoidHom.mem_ker,doubling,twoTorsion]
  have count:=AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S
  rw [Nat.card_eq_fintype_card,size,sc] at count
  refine ⟨S,by omega,tc,?_⟩
  intro inst
  rw [←dc]
  apply folded_basis D c stable full (by omega) eq (QuotientAddGroup.mk' S) (QuotientAddGroup.mk'_surjective S)
  intro t ht
  change QuotientAddGroup.mk t=(0:G⧸S)
  rw [QuotientAddGroup.eq_zero_iff]
  exact ht

#print axioms fold_at_square
end
end Green33SquareOrder
