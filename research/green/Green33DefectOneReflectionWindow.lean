import Green33FiniteDefectReflection
import Green33PairedCountParity
import Green33OddResidualMass

/-! An odd-sized basis in the finite reflection range admits a
translation by one of its own labels that realizes an undirected
connection set of degree one less, on the same group. -/
namespace Green33FiniteDefectOne
open Finset Green33SquareOrder Green33ReflectionRigidity Green33Multiplicity Green33OddResidual Green33FifthDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem translate_center (D:Finset G) (c d:G) (fixed:d+d=c) (st:reflectedPart D c=D) (full:D+D=univ):
    let A:Finset G:={-d}+D
    reflectedPart A 0=A ∧ A+A=univ:=by
  let A:Finset G:={-d}+D
  change reflectedPart A 0=A ∧ A+A=univ
  constructor
  · apply Subset.antisymm (filter_subset ..)
    intro x hx
    obtain ⟨s,hs,a,ha,eq⟩:=mem_add.mp hx
    have sc:s= -d:=mem_singleton.mp hs
    have ref:a∈reflectedPart D c:=by rw [st];exact ha
    apply mem_filter.mpr
    exact ⟨hx,mem_add.mpr ⟨-d,mem_singleton_self _,c-a,(mem_filter.mp ref).2,by rw [←eq,sc,←fixed];abel⟩⟩
  calc A+A=({-d}+{-d}:Finset G)+(D+D):=by dsimp only [A];ac_rfl
       _=({-d+-d}:Finset G)+univ:=by rw [full,singleton_add_singleton]
       _=univ:=by apply eq_univ_of_card;rw [card_singleton_add,card_univ]

theorem reflected_witness (D:Finset G) (odd:D.card%2=1) (full:D+D=univ) (c:G) (st:reflectedPart D c=D):
    ∃ d∈D,let A:Finset G:={-d}+D
      0∈A ∧ reflectedPart A 0=A ∧ A+A=univ:=by
  have par:=paired_count_even D c
  rw [←card_reflectedPart,st] at par
  have pos:0<diagonalReps D c:=by omega
  obtain ⟨d,hd⟩:=card_pos.mp pos
  obtain ⟨mem,fixed⟩:=mem_filter.mp hd
  exact ⟨d,mem,mem_add.mpr ⟨-d,mem_singleton_self _,d,mem,neg_add_cancel d⟩,translate_center D c d fixed st full⟩

theorem inverse_closed_window (D:Finset G) (H:ℕ) (odd:D.card%2=1) (full:D+D=univ)
    (budget:D.card^2≤2*Fintype.card G+H) (near:5*H+10<2*D.card):
    ∃ d∈D,∃ S:Finset G,insert 0 S={-d}+D ∧ 0∉S ∧ S.card+1=D.card ∧
      (∀ x∈S,-x∈S) ∧ insert 0 S+insert 0 S=univ:=by
  obtain ⟨c,st⟩:=finite_reflection D full H budget near
  obtain ⟨d,mem,zero,center,all⟩:=reflected_witness D odd full c st
  let A:Finset G:={-d}+D
  have z:0∈A:=zero
  change reflectedPart A 0=A at center
  have card:A.card=D.card:=card_singleton_add _ _
  refine ⟨d,mem,A.erase 0,insert_erase z,notMem_erase 0 A,(card_erase_add_one z).trans card,?_,?_⟩
  · intro x hx
    obtain ⟨ne,h⟩:=mem_erase.mp hx
    have neg:-x∈A ↔ x∈A:=by simpa only [center,zero_sub] using reflect_mem_iff A 0 x
    exact mem_erase.mpr ⟨neg_ne_zero.mpr ne,neg.mpr h⟩
  rwa [insert_erase z]

theorem even_degree_window (m d:ℕ) (large:3≤ m) (ord:Fintype.card G+d=2*m*(m+1)+1)
    (near:10*d+3<4*m) (S:Finset G) (zero:0∉S) (size:S.card=2*m)
    (full:insert 0 S+insert 0 S=univ):
    ∃ x∈insert 0 S,∃ U:Finset G,insert 0 U={-x}+insert 0 S ∧ 0∉U ∧ U.card=2*m ∧
      (∀ a∈U,-a∈U) ∧ insert 0 U+insert 0 U=univ:=by
  have ct:(insert 0 S).card=2*m+1:=by rw [card_insert_of_notMem zero,size]
  have sq:(insert 0 S).card^2+1=2*Fintype.card G+2*d:=by rw [ct];nlinarith only [ord]
  obtain ⟨x,hx,U,tx,zu,cs,inv,cov⟩:=inverse_closed_window (insert 0 S) (2*d-1) (by omega) full (by omega) (by omega)
  exact ⟨x,hx,U,tx,zu,by omega,inv,cov⟩

#print axioms even_degree_window
#print axioms reflected_witness
#print axioms inverse_closed_window
end Green33FiniteDefectOne
