import Green51CircuitRowStability
import Green51ObstructedCircuitRows

/-! # Labelled presentations of an obstructed shortest odd circuit -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51NearThreshold Green51GirthFrame Green51CircuitMatching Green51CircuitBoundary
open scoped BigOperators Classical
namespace Green51RowPacking

variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

def Presented (D : Finset G) (g loss : ℕ) : Prop :=
  ∃ C Z : Finset G,ShortestOddCircuit D C ∧ g≤C.card ∧ Z⊆D ∧ Z.card+C.card≤Module.finrank F G+1 ∧
    (∃ p∈C,∃ H : Finset G,C.erase p⊆H ∧ H⊆D ∧ LinearIndepOn F id (H : Set G) ∧ Z=H\C.erase p) ∧
    ∃ S A : (↑D : Type _) → Finset G,(∀ i,S i⊆C) ∧ (∀ i,A i⊆Z) ∧
      (∀ i,Odd ((S i).card+(A i).card) ∧ (∑ u∈S i,u)+(∑ z∈A i,z)=i.val) ∧
      Nonempty (Packing C Z S A loss)

theorem obstructed_presentation (D : Finset G) (g : ℕ) (positive : 0<g)
    (girth : ∀ R⊆D,Odd R.card → (∑ r∈R,r)=0 → g≤R.card)
    (no : ¬∃ f : G →ₗ[F] F × F,∀ x∈D,f x≠0) :
    Presented D g (3*Module.finrank F G+6-5*g) := by
  classical
  rcases choose_circuit D with ⟨f,one⟩|⟨C,m⟩
  · exact False.elim (no ⟨f.prod 0,fun x hx h => one_ne_zero ((one x hx).symm.trans (congrArg Prod.fst h))⟩)
  have gl := girth C m.1 m.2.1 m.2.2.1
  obtain ⟨p,hp⟩ := card_pos.mp (show 0< C.card by omega)
  obtain ⟨H,bh,hd,ih,hr,reps⟩ := coordinates m hp
  let Z := H\C.erase p
  have eq : Z.card+(C.erase p).card=H.card := card_sdiff_add_card_eq_card bh
  rw [card_erase_of_mem hp] at eq
  choose A az S sc odd rep using fun x : D => reps x.val x.property
  have sub : Z⊆D := sdiff_subset.trans hd
  have ct := contract_family m sub Subtype.val S A (fun x => x.property) sc az odd rep
  have read (i : G) (hi : i∈C) : ∃ f : G →ₗ[F] F,∀ x : D,f x.val=if i∈S x then 0 else 1 := by
    obtain ⟨f,_,probe⟩ := read_any m hp bh ih hi
    refine ⟨f,fun x => ?_⟩
    simpa only [rep x] using probe (S x) (A x) (sc x) (az x) (odd x)
  have pair := Green51BoundaryRank.covered_pairs D C S read no
  have dim : Z.card+C.card≤Module.finrank F G+1 := by omega
  have close : 3*Z.card+3≤2*C.card+(3*Module.finrank F G+6-5*g) := by omega
  exact ⟨C,Z,m,gl,sub,dim,⟨p,hp,H,bh,hd,ih,rfl⟩,S,A,sc,az,fun i => ⟨odd i,rep i⟩,row_structure C Z S A sc az pair ct _ close⟩

end Green51RowPacking

#print axioms Green51RowPacking.obstructed_presentation
