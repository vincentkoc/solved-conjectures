import Green51PopularShellTransfer

/-! # A common lower threshold for representation multiplicities after editing a symmetric input -/

open scoped Pointwise

namespace Green51PopularLayers

open Finset Green50Downsets Green50Sharp Green51SymmetricLayers
open scoped Classical Pointwise

def reserve (n w : ℕ) : ℕ := 2^(n-w) / (4*(n+1)^2)

def frequent {n : ℕ} (A : Finset (Cube n)) (m : ℕ) : Finset (Cube n) :=
  univ.filter fun z => m < (representatives A z).card

theorem finite_transfer {n w : ℕ} (D A : Finset (Cube n)) (inv : PermutationInvariant D)
    (budget : (D\A).card ≤ reserve n w) :
    trim w D + trim w D ⊆ frequent A (reserve n w) := by
  intro z hz
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have mass := popular_transfer D A inv hz
  have floor := Nat.div_mul_le_self (2^(n-w)) (4*(n+1)^2)
  change reserve n w * (4*(n+1)^2) ≤ _ at floor
  by_contra! small
  have mul := Nat.mul_le_mul_left ((n+1)^2)
    (show (representatives A z).card + 2*(D\A).card ≤ 3*reserve n w by omega)
  have lim := floor.trans (mass.trans mul)
  have pos : 0 < (n+1)^2 := by positivity
  have zero : reserve n w = 0 := by
    by_contra! notzero
    have prod := Nat.mul_pos (Nat.pos_of_ne_zero notzero) pos
    nlinarith
  rw [zero] at mul
  have nz : 0 < 2^(n-w) := by positivity
  omega

theorem frequent_subset {n : ℕ} (A : Finset (Cube n)) (m : ℕ) : frequent A m ⊆ A+A := by
  intro z hz
  have high := (mem_filter.mp hz).2
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt high)
  obtain ⟨ax,ay⟩ := mem_filter.mp hx
  refine mem_add.mpr ⟨x,ax,z+x,ay,?_⟩
  ext i
  simp only [Pi.add_apply]
  rw [add_left_comm,ZModModule.add_self,add_zero]

end Green51PopularLayers

#print axioms Green51PopularLayers.reserve
#print axioms Green51PopularLayers.frequent
#print axioms Green51PopularLayers.finite_transfer
#print axioms Green51PopularLayers.frequent_subset
