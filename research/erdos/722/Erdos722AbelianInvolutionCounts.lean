import Erdos722InvolutionUnionCounts
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic

/-! Involution counts for cyclic, elementary abelian and mixed abelian groups at the same orders. -/
namespace Erdos722.RegularPoisson
open Finset
open scoped Classical
noncomputable section

def squareUnits (G : Type*) [Group G] [Fintype G] : Finset G := univ.filter fun g => g^2=1

theorem mem_squareUnits {G : Type*} [Group G] [Fintype G] (g : G) : g∈squareUnits G ↔ g^2=1 := by simp [squareUnits]

theorem squareUnits_count (G : Type*) [Group G] [Fintype G] :
    (squareUnits G).card=(involutions G).card+1 := by
  have eq : squareUnits G=insert 1 (involutions G) := by
    ext g
    simp only [squareUnits,involutions,mem_filter,mem_univ,true_and,mem_insert]
    rw [←orderOf_dvd_iff_pow_eq_one, Nat.dvd_prime Nat.prime_two,orderOf_eq_one_iff]
  rw [eq,card_insert_of_notMem]
  simp [involutions]

theorem squareUnits_prod (G H : Type*) [Group G] [Fintype G] [Group H] [Fintype H] :
    (squareUnits (G×H)).card=(squareUnits G).card*(squareUnits H).card := by
  have eq : squareUnits (G×H)=squareUnits G ×ˢ squareUnits H := by
    ext ⟨x,y⟩
    simp [squareUnits,Prod.ext_iff]
  rw [eq,card_product]

theorem cyclic_squareUnits {G : Type*} [Group G] [Fintype G] [IsCyclic G] (even : 2∣Fintype.card G) :
    (squareUnits G).card=2 := by
  have h := IsCyclic.card_orderOf_eq_totient (α:=G) even
  rw [squareUnits_count]
  change (univ.filter (fun g : G => orderOf g=2)).card+1=2
  rw [h];decide

abbrev BinaryPart (n : ℕ) := Fin n → Multiplicative (ZMod 2)
abbrev CyclicPart (n : ℕ) := Multiplicative (ZMod n)

theorem binary_card (n : ℕ) : Fintype.card (BinaryPart n)=2^n := by
  simp [BinaryPart]

theorem binary_squares (n : ℕ) : (squareUnits (BinaryPart n)).card=2^n := by
  have eq : squareUnits (BinaryPart n)=univ := by
    apply eq_univ_of_forall
    intro x
    exact (mem_squareUnits x).mpr (funext fun i => (by decide : ∀ a : Multiplicative (ZMod 2),a^2=1) (x i))
  rw [eq,card_univ,binary_card]

theorem cyclic_card (n : ℕ) [NeZero n] : Fintype.card (CyclicPart n)=n := by simp [CyclicPart]

theorem cyclic_squares (n : ℕ) [NeZero n] (en : 2∣n) : (squareUnits (CyclicPart n)).card=2 :=
  cyclic_squareUnits (by rwa [cyclic_card])

abbrev MixedPart (a n : ℕ) := CyclicPart (2^(a+1)) × BinaryPart n

theorem mixed_card (a n : ℕ) : Fintype.card (MixedPart a n)=2^(a+1+n) := by
  rw [Fintype.card_prod,cyclic_card,binary_card,pow_add (2:ℕ) (a+1) n]

theorem mixed_squares (a n : ℕ) : (squareUnits (MixedPart a n)).card=2*2^n := by
  rw [squareUnits_prod,binary_squares,cyclic_squares]
  exact dvd_pow_self 2 (by omega)

#print axioms mem_squareUnits
#print axioms squareUnits_count
#print axioms squareUnits_prod
#print axioms cyclic_squareUnits
#print axioms binary_card
#print axioms binary_squares
#print axioms cyclic_card
#print axioms cyclic_squares
#print axioms mixed_card
#print axioms mixed_squares
end
end Erdos722.RegularPoisson
