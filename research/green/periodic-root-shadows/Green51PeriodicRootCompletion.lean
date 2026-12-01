import Green51TwoFibreRepresentations

/-! # The unique periodic completion of a near-maximum root -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51PeriodicRoots

variable {Q H : Type*} [AddCommGroup Q] [AddCommGroup H] [Fintype Q] [Fintype H]
  [DecidableEq Q] [DecidableEq H]

def level {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G) (k : ℕ) :
    Finset (Finset G) := univ.filter fun A => A+A=S ∧ A.card=k

theorem level_mem {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S A : Finset G} {k : ℕ} : A ∈ level S k ↔ A+A=S ∧ A.card=k := by simp [level]

theorem projection_root {S : Finset Q} (A : Finset (Q × H)) (eq : A+A = lift S) :
    proj A + proj A = S := by rw [←projection_double,eq,proj_lift]

theorem completion {S : Finset Q} {M j : ℕ} (upper : ∀ B : Finset Q,B+B=S → B.card ≤ M)
    (hj : j < Fintype.card H) (A : Finset (Q × H)) (eq : A+A=lift S)
    (cost : A.card+j = M * Fintype.card H) :
    proj A ∈ level S M ∧ (lift (proj A) \ A).card=j := by
  have root := projection_root A eq
  have hi := upper (proj A) root
  have inc := subset_lift A
  have cap := card_le_card inc
  rw [lift_card] at cap
  have exactSize : (proj A).card=M := by
    by_contra ne
    have z := Nat.mul_le_mul_right (Fintype.card H) (show (proj A).card+1 ≤ M by omega)
    rw [Nat.add_mul,one_mul] at z
    omega
  exact ⟨level_mem.mpr ⟨root,exactSize⟩,by rw [card_sdiff_of_subset inc,lift_card,exactSize];omega⟩

theorem maximal_extension {S : Finset Q} {M j : ℕ} (upper : ∀ B : Finset Q,B+B=S → B.card ≤ M)
    (two : ∀ x : Q,x+x=0) (large : 1 < M) (hj : j < Fintype.card H) (B : Finset Q)
    (maximal : B ∈ level S M) (A : Finset (Q × H)) (inc : A ⊆ lift B)
    (cost : A.card+j = M * Fintype.card H) :
    A+A=lift S ∧ proj A=B := by
  obtain ⟨root,sz⟩ := level_mem.mp maximal
  have loss : ((lift B) \ A).card = j := by
    rw [card_sdiff_of_subset inc,lift_card,sz];omega
  have good : A+A=lift S := (robust_double two B (by omega) A inc (by rwa [loss])).trans (congrArg lift root)
  have full := (level_mem.mp (completion upper hj A good cost).1).2
  refine ⟨good,eq_of_subset_of_card_le ?_ (by omega)⟩
  intro x hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  exact lift_mem.mp (inc hw)

end Green51PeriodicRoots

#print axioms Green51PeriodicRoots.level_mem
#print axioms Green51PeriodicRoots.projection_root
#print axioms Green51PeriodicRoots.completion
#print axioms Green51PeriodicRoots.maximal_extension
