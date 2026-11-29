import Green33BinaryPopulationColors
import Green33BinaryPopulationMass
import Green33EvenOrderQuotientSize

/-! The representation profile chooses one of the two binary tables,
and its rare coset is determined by the basis itself. -/
namespace Green33EvenOrderDefect
open Finset Green33Multiplicity Green33ReflectionRigidity Green33TorsionDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype (DoubleQuot G)]

theorem exact_colors (D:Finset G) (st:reflectedPart D 0=D) (full:D+D=univ)
    (odd:D.card%2=1) (size:D.card^2=2*Fintype.card G+1) :
    let π:=projection G
    let j:Fin 60:=⟨D.card%60,Nat.mod_lt _ (by decide)⟩
    ∃ (u:Fin 2) (s:G) (a:DoubleQuot G), (twoTorsion G).card=quotientCard u ∧
      Fintype.card (DoubleQuot G)=quotientCard u ∧ s+s=0 ∧ π s=0 ∧ (u=0 → s≠0) ∧
      (∀ z,reps D z+diagonalReps D z=(if z=0 then D.card+fixedCount u else 2)+
        (if z=s then 3-fixedCount u else 0)) ∧
      (∀ i,(quotientCard u:ℤ)*(cell D π i).card-D.card=if i=a then bias u j 0 else bias u j 1) := by
  let π:=projection G
  have onto:Function.Surjective π:=QuotientAddGroup.mk'_surjective _
  have binary:∀ v:DoubleQuot G,v+v=0:=projection_binary
  obtain ⟨kind,_,s,tors,snz,prof⟩:=one_surplus_profile D st full odd size
  obtain ⟨u,eq⟩:∃ u:Fin 2,fixedCount u=diagonalReps D 0:=by
    obtain one|three:=kind
    · exact ⟨0,one.symm⟩
    · exact ⟨1,three.symm⟩
  rw [←eq] at prof snz
  have card:(twoTorsion G).card=quotientCard u:=by
    rw [binary_size D st full size odd,←eq];fin_cases u <;> decide
  have order:Fintype.card (DoubleQuot G)=quotientCard u:=by
    rw [←Nat.card_eq_fintype_card,double_index,card]
  have extra:fixedCount u+(3-fixedCount u)=3:=by fin_cases u <;> decide
  obtain ⟨mom,projected⟩:=binary_population_law D π onto binary s (fixedCount u) (3-fixedCount u) extra size prof
  have vol:=equal_fibers π onto 0
  rw [order] at vol
  have trace:quotientCard u*(∑ i:DoubleQuot G,(cell D π i).card^2)+1=D.card^2+quotientCard u:=by
    rw [mom,size];nlinarith only [vol]
  obtain ⟨a,colors⟩:=population_colors (fun i=> (cell D π i).card) D.card u order odd (cell_mass D π) trace
  by_cases zero:u=0
  · subst u
    exact ⟨0,s,a,card,order,tors,projected (by decide),fun _=>snz rfl,prof,colors⟩
  · have second:u=1:=by fin_cases u <;> simp_all
    subst u
    refine ⟨1,0,a,card,order,zero_add _,map_zero _,fun h=>False.elim ((by decide : (1:Fin 2)≠0) h),?_,colors⟩
    intro z
    simpa [fixedCount] using prof z

#print axioms exact_colors
end Green33EvenOrderDefect
