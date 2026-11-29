import Erdos478SpacedPairWindows
import Erdos478PrimeSeparatedHalves
import Erdos478CompleteEvenCeiling

/-! Sum the prescribed even gaps inside an index set after erasing small-diameter sets. -/
namespace Erdos478.RobustHalves
open Finset EffectiveResolvent
open scoped Classical
noncomputable section

def inside (J : Finset ℕ) (p k : ℕ) :=
  (starts k p).filter fun i => i ∈ J ∧ i+k ∈ J

theorem assemble_half {p n H : ℕ} (prime : p.Prime) (J : Finset ℕ)
    (size : (H + 2 * (2*n) + 2) ^ ((2*n) * (2*n)) < p)
    (counts : ∀ r : Fin n, r.val + 1 ≤ (inside J p (2*(r.val+1))).card)
    (W : Finset (Finset ℕ)) (width : ∀ w ∈ W, ∀ x ∈ w, ∀ y ∈ w, x ≤ y + H) :
    let S := J \ W.biUnion id
    (S.image (fun i => i.factorial % p)).card + pairCount n ≤ S.card + W.card := by
  let k (r : Fin n) := 2*(r.val+1)
  let row (r : Fin n) := (inside J p (k r)).product {k r}
  let E := univ.biUnion row
  have mem {e : ℕ × ℕ} (he : e ∈ E) :
      PrimeSpacing.Collision p e.1 e.2 ∧ e.2 ≤ 2*n ∧ e.1 ∈ J ∧ e.1 + e.2 ∈ J := by
    obtain ⟨r,_,hit⟩ := mem_biUnion.mp he
    obtain ⟨inJ,single⟩ := mem_product.mp hit
    have eq : e.2 = k r := mem_singleton.mp single
    obtain ⟨st,hJ⟩ := mem_filter.mp inJ
    rw [eq]
    exact ⟨mem_starts.mp st,by dsimp [k]; have := r.isLt; omega,hJ⟩
  have distinct : ∀ i ∈ (univ : Finset (Fin n)), ∀ j ∈ univ, i ≠ j → Disjoint (row i) (row j) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro e a b
    have ai : e.2 = k i := mem_singleton.mp (mem_product.mp a).2
    have bj : e.2 = k j := mem_singleton.mp (mem_product.mp b).2
    apply ne
    apply Fin.ext
    dsimp [k] at ai bj
    omega
  have card : pairCount n ≤ E.card := by
    rw [show E = univ.biUnion row from rfl,card_biUnion distinct]
    apply sum_le_sum
    intro r _
    simpa [row,k] using counts r
  have bound := spaced_pair_erasure J E H (fun i => i.factorial % p) W
    (fun e he => (mem he).2.2) (fun e he => (mem he).1.2.1)
    (fun e he d hd ne le => separated_of_large prime size (mem he).1 (mem hd).1
      (mem he).2.1 (mem hd).2.1 le (by simpa using ne))
    (fun e he => (mem he).1.2.2.2) width
  exact (Nat.add_le_add_left card _).trans bound

#print axioms inside
#print axioms assemble_half
end
end Erdos478.RobustHalves
