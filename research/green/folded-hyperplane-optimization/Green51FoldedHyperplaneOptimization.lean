import Green51FoldedEdgeMinima
import Green51FoldedSectionWidths
import Green51BalancedFoldedObstructions

/-! # Realizing folded-cube edge minima up to the largest row discrepancy -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51GirthFrame Green53ParityThreshold Module
open scoped Classical
namespace Green51FoldedBalance

theorem sufficient {n t h K M L : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n) {C : Finset (Cube h)}
    (c : ShortestOddCircuit C C) (span : Submodule.span F (C : Set (Cube h))=⊤)
    (k : Cube t → ℕ) (cap : ∀ y,k y≤2^h) (mass : K≤∑ y,k y)
    (spread : ∀ y,min (k y) (2^h-k y)≤L)
    (budget : (∑ y,leastEdges C (k y))+(C.card-1)*L≤C.card*M) :
    obstructed n K M := by
  choose A size optimal using fun y => attain C (cap y)
  have width' (y : Cube t) (i j : C) :
      (representatives (A y) i.val).card≤(representatives (A y) j.val).card+L := by
    have step := width (A y) i.val j.val
    rw [size] at step
    exact step.trans (Nat.add_le_add_left (spread y) _)
  obtain ⟨X,volume,edge,close⟩ := balanced_sections e c span A width'
  refine ⟨X,?_,detects e c ?_⟩
  · simpa only [volume,size] using mass
  · intro v hv
    let i : C := ⟨v,hv⟩
    let r (i : C) := (representatives X (e (0,i.val))).card
    have step := rounded_columns r close i
    have eq : (∑ j : C,r j)=(∑ y,leastEdges C (k y)) := edge.trans (sum_congr rfl (fun y _ => optimal y))
    rw [eq,Fintype.card_coe] at step
    exact Nat.le_of_mul_le_mul_left (step.trans budget) (card_pos.mpr ⟨v,hv⟩)

theorem rounded_budget {n t h K M : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n) {C : Finset (Cube h)}
    (c : ShortestOddCircuit C C) (span : Submodule.span F (C : Set (Cube h))=⊤)
    (k : Cube t → ℕ) (cap : ∀ y,k y≤2^h) (mass : K≤∑ y,k y)
    (budget : (∑ y,leastEdges C (k y))≤C.card*M) : obstructed n K (M+2^h/2) := by
  apply sufficient e c span k cap mass (L:=2^h/2)
  · intro y
    have := cap y
    omega
  · rw [Nat.mul_add]
    exact Nat.add_le_add budget (Nat.mul_le_mul_right _ (Nat.sub_le ..))

end Green51FoldedBalance

#print axioms Green51FoldedBalance.sufficient
#print axioms Green51FoldedBalance.rounded_budget
