import Green51BoundaryCoordinates
import Green51TwoBitExpansion

/-! # The row family supplied by a shortest odd circuit -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51NearThreshold Green51GirthFrame Green51CircuitMatching Green51CircuitBoundary
open scoped Classical
namespace Green51BoundaryRank

variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem covered_pairs (D C : Finset G) (S : (↑D : Type _) → Finset G)
    (read : ∀ i∈C,∃ f : G →ₗ[F] F,∀ x : D,f x.val=if i∈S x then 0 else 1)
    (no : ¬∃ f : G →ₗ[F] F × F,∀ x∈D,f x≠0) :
    ∀ P⊆C,P.card=2 → ∃ x,P⊆S x := by
  intro P pc two
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp two
  obtain ⟨f,rf⟩ := read i (pc (mem_insert_self _ _))
  obtain ⟨l,rl⟩ := read j (pc (mem_insert_of_mem (mem_singleton_self _)))
  by_contra! miss
  apply no
  refine ⟨f.prod l,?_⟩
  intro x hx zero
  let d : (↑D : Type _) := ⟨x,hx⟩
  have a := rf d
  have b := rl d
  rw [show f d.val=0 from congrArg Prod.fst zero] at a
  rw [show l d.val=0 from congrArg Prod.snd zero] at b
  have hi : i∈S d := by by_contra h;simp [h] at a
  have hj : j∈S d := by by_contra h;simp [h] at b
  exact miss d (insert_subset hi (singleton_subset_iff.mpr hj))

theorem obstruction_rows (D : Finset G) (g : ℕ) (positive : 0< g)
    (girth : ∀ R⊆D,Odd R.card → (∑ r∈R,r)=0 → g≤ R.card)
    (no : ¬∃ f : G →ₗ[F] F × F,∀ x∈D,f x≠0) :
    ∃ C Z : Finset G,g≤ C.card ∧ Z.card+C.card≤ Module.finrank F G+1 ∧
      ∃ S A : (↑D : Type _) → Finset G,(∀ i,S i⊆C) ∧ (∀ i,A i⊆Z) ∧
        (∀ P⊆C,P.card=2 → ∃ i,P⊆S i) ∧ ∀ X,(bits S X).card≤ X.card+(bits A X).card := by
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
  have pair := covered_pairs D C S read no
  exact ⟨C,Z,gl,by omega,S,A,sc,az,pair,ct⟩

end Green51BoundaryRank

#print axioms Green51BoundaryRank.covered_pairs
#print axioms Green51BoundaryRank.obstruction_rows
