import Green51CircuitTradeFamilies
import Green51DisjointCoordinatePairs
import Green51CircuitPresentationSeparation

/-! # Exponentially many shortest circuits near the two-coordinate bound -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51GirthFrame Green51RowPacking Green51CircuitMatching
open scoped BigOperators Classical
namespace Green51CircuitTrades

variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem presentation_count (D : Finset G) (g loss : ℕ) (pres : Presented D g loss) :
    2 ^ ((g - 1105 * loss - 7656) / 3) ≤ (shortestFamily D).card := by
  classical
  obtain ⟨C,Z,short,gl,zd,dim,⟨p,hp,H,bh,hd,ind,zeq⟩,S,A,sc,az,rep,⟨q⟩⟩ := pres
  obtain ⟨Y,yx,ybound,L,ls,pdis,coord,lc⟩ :=
    private_pairs A q.rows Z (fun i _ => az i) q.gain
  have cz : Disjoint C Z := by rw [zeq]; exact external_disjoint short hp bh ind
  let v : (↑D : Type _) ↪ G := Function.Embedding.subtype _
  have mark (i : D) (hi : i ∈ Y) : v i ∉ C ∪ Z := by
    obtain ⟨sub,sz⟩ := ls i hi
    have htwo := card_le_card sub
    rw [sz] at htwo
    have outside := row_marker short hp bh ind (S i) (A i) (sc i) (zeq ▸ az i) htwo
    rw [(rep i).2,←zeq] at outside
    exact outside
  have cap := trade_count D C Z q.removed v S A L Y short zd cz (fun i _ => sc i)
    (fun i _ => az i) (fun i _ => i.property) mark (fun i _ => (rep i).2)
    (fun _ hu _ hv ne => q.disjoint_rows (yx hu) (yx hv) ne)
    (fun i hi => q.triple_size i (yx hi)) pdis (fun i hi => (ls i hi).2) coord
  have subset : Y.biUnion L ⊆ Z := biUnion_subset.mpr (fun i hi => (ls i hi).1.trans (az i))
  have ent := card_sdiff_add_card_eq_card subset
  rw [lc] at ent
  have rem := q.removed_bound
  have cover := q.missing_positions
  have budget := q.label_budget
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans cap
  omega

theorem obstructed_count (D : Finset G) (g : ℕ) (positive : 0 < g)
    (girth : ∀ R ⊆ D, Odd R.card → (∑ r ∈ R,r) = 0 → g ≤ R.card)
    (no : ¬∃ f : G →ₗ[F] F × F, ∀ x ∈ D,f x ≠ 0) :
    2 ^ ((g - 1105 * (3 * Module.finrank F G + 6 - 5 * g) - 7656) / 3) ≤
      (shortestFamily D).card :=
  presentation_count D g _ (obstructed_presentation D g positive girth no)

theorem near_rank_count (D : Finset G) (g h e : ℕ) (positive : 0 < g)
    (girth : ∀ R ⊆ D, Odd R.card → (∑ r ∈ R,r) = 0 → g ≤ R.card)
    (no : ¬∃ f : G →ₗ[F] F × F, ∀ x ∈ D,f x ≠ 0)
    (near : 3 * Module.finrank F G + 6 ≤ 5 * g + h)
    (room : 5 * e + 1842 * h + 12760 ≤ Module.finrank F G) :
    2 ^ e ≤ (shortestFamily D).card := by
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans (obstructed_count D g positive girth no)
  have size : 3 * e + 1105 * h + 7656 ≤ g := by omega
  have budget : 3 * Module.finrank F G + 6 - 5 * g ≤ h := by omega
  have scaled := Nat.mul_le_mul_left 1105 budget
  omega

end Green51CircuitTrades

#print axioms Green51CircuitTrades.presentation_count
#print axioms Green51CircuitTrades.obstructed_count
#print axioms Green51CircuitTrades.near_rank_count
