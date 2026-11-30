import Erdos722DenseContactCensus
import Erdos722DenseUntouchedWinners
import Erdos722DenseCollisionMomentSplit

/-! On an event determined by prescribed point images, combine the exact
untouched orbit bound with the single-power saving for touching source pairs. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def remainingOrbit (v u k : ℕ) := (v-u).choose k * (v-u-k).choose k

def contactAllowance (v u r k : ℕ) := ((k+1)^2*(2^u)^2)*v^(2*r-k)*(k.factorial*2^(2*k))

theorem conditional_count_total {r k : ℕ} (rank : 0<r) (rk : r≤k) (dense : k≤2*r)
    (D : Finset (Finset G)) (uniform : ∀ A∈D, A.card=k)
    (thin : ∀ A∈D, ∀ B∈D, A≠B → (A∩B).card<r) (U : Finset G)
    (room : 2*(U.card+2*k)≤Fintype.card G) (P T : Finset (Finset G × Finset G))
    (source : ∀ z∈P, z.1∈D ∧ z.2∈D) (apart : ∀ z∈P, Disjoint z.1 z.2)
    (target : ∀ t∈T, ∃ a : G, t.1.map (Equiv.mulRight a).toEmbedding=t.2)
    (V : Finset (Perm G)) (stable : ∀ g∈V, ∀ h∈pinnedFibre U g, h∈V) :
    let v := Fintype.card G
    let N := remainingOrbit v U.card k
    N*(∑ g∈V, markedCount P T g) ≤ (N*contactAllowance v U.card r k + P.card*T.card)*V.card := by
  let v := Fintype.card G
  let N := remainingOrbit v U.card k
  let C := contactAllowance v U.card r k
  let meets (z : Finset G × Finset G) := 0<(z.1∩U).card+(z.2∩U).card
  let Q := P.filter meets
  let R := P.filter (fun z => ¬meets z)
  have touch := conditional_contact_winners rank rk dense D uniform thin U room Q T
    (fun z hz => source z (mem_filter.mp hz).1) (fun z hz => apart z (mem_filter.mp hz).1)
    (fun _ hz => (mem_filter.mp hz).2) target V stable
  have clear (z : Finset G × Finset G) (hz : z∈R) : z.1⊆Uᶜ ∧ z.2⊆Uᶜ := by
    have no : ¬0<(z.1∩U).card+(z.2∩U).card := (mem_filter.mp hz).2
    constructor
    · intro x hx
      apply mem_compl.mpr
      intro h
      have pos := card_pos.mpr (⟨x,mem_inter.mpr ⟨hx,h⟩⟩ : (z.1∩U).Nonempty)
      omega
    · intro x hx
      apply mem_compl.mpr
      intro h
      have pos := card_pos.mpr (⟨x,mem_inter.mpr ⟨hx,h⟩⟩ : (z.2∩U).Nonempty)
      omega
  have shapes : R⊆ambientPairs G k := by
    intro z hz
    have mem := (mem_filter.mp hz).1
    exact mem_ambientPairs.mpr ⟨uniform _ (source z mem).1,uniform _ (source z mem).2,apart z mem⟩
  have far := untouched_winner_count U R T shapes clear V stable
  have parts (g : Perm G) : markedCount P T g = markedCount Q T g + markedCount R T g := by
    simp only [markedCount, markedWinners, card_filter]
    exact (sum_filter_add_sum_filter_not P meets _).symm
  change N*(∑ g∈V, markedCount P T g) ≤ (N*C+P.card*T.card)*V.card
  calc
    _ = N*(∑ g∈V, markedCount Q T g) + N*(∑ g∈V, markedCount R T g) := by
      simp only [parts, sum_add_distrib, Nat.mul_add]
    _ ≤ N*(C*V.card) + R.card*T.card*V.card :=
      Nat.add_le_add (Nat.mul_le_mul_left N touch) far
    _ ≤ N*(C*V.card) + P.card*T.card*V.card :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_filter_le ..))) _
    _ = _ := by ring

#print axioms remainingOrbit
#print axioms contactAllowance
#print axioms conditional_count_total
end
end Erdos722.DenseRegularCollisions
