import Green51BoundaryCoordinates
import Green51TwoBitExpansion

/-! # Reading any prescribed number of circuit positions by a linear map -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51NearThreshold Green51GirthFrame Green51CircuitMatching Green51CircuitBoundary
open scoped BigOperators Classical
namespace Green51HigherCircuitCovers

variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem covered_sets (D C : Finset G) (S : (↑D : Type _) → Finset G) (k : ℕ)
    (read : ∀ i∈C,∃ f : G →ₗ[F] F,∀ x : D,f x.val=if i∈S x then 0 else 1)
    (no : ¬∃ f : G →ₗ[F] (Fin k → F),∀ x∈D,f x≠0) :
    ∀ P⊆C,P.card=k → ∃ u,P⊆S u := by
  intro P pc sz
  let e := P.equivFinOfCardEq sz
  choose f test using fun x : (↑P : Type _) => read x.val (pc x.property)
  let L : G →ₗ[F] (Fin k → F) := LinearMap.pi (fun j => f (e.symm j))
  by_contra! missing
  apply no
  refine ⟨L,?_⟩
  intro x hx zero
  let u : (↑D : Type _) := ⟨x,hx⟩
  apply missing u
  intro p hp
  let i : (↑P : Type _) := ⟨p,hp⟩
  have z := congrFun zero (e i)
  change f (e.symm (e i)) x=0 at z
  rw [Equiv.symm_apply_apply] at z
  have eval := test i u
  change f i x=(if p∈S u then 0 else 1) at eval
  by_contra h
  simp [h,z] at eval

theorem obstruction_rows (D : Finset G) (g k : ℕ) (hg : 0< g) (hk : 0< k)
    (girth : ∀ R⊆D,Odd R.card → (∑ r∈R,r)=0 → g≤ R.card)
    (no : ¬∃ f : G →ₗ[F] (Fin k → F),∀ x∈D,f x≠0) :
    ∃ C Z : Finset G,g≤ C.card ∧ Z.card+C.card≤ Module.finrank F G+1 ∧
      ∃ S A : (↑D : Type _) → Finset G,(∀ i,S i⊆C) ∧ (∀ i,A i⊆Z) ∧
        (∀ P⊆C,P.card=k → ∃ i,P⊆S i) ∧ ∀ X,(bits S X).card≤ X.card+(bits A X).card := by
  classical
  rcases choose_circuit D with ⟨f,one⟩|⟨C,m⟩
  · apply False.elim (no ⟨LinearMap.pi (fun _ : Fin k => f),?_⟩)
    intro x hx zero
    have z : f x=0 := congrFun zero ⟨0,hk⟩
    exact one_ne_zero ((one x hx).symm.trans z)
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
  exact ⟨C,Z,gl,by omega,S,A,sc,az,covered_sets D C S k read no,ct⟩

end Green51HigherCircuitCovers

#print axioms Green51HigherCircuitCovers.covered_sets
#print axioms Green51HigherCircuitCovers.obstruction_rows
