import Green51BalancedColumnTotals
import Green51FoldedCircuitRelabellings
import Green51FoldedSectionTransport
import Green51FoldedCircuitDetection

/-! # Realizing balanced folded-cube profiles in the original binary cube -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51GirthFrame Green53ParityThreshold Module
open scoped Classical
namespace Green51FoldedBalance

theorem balanced_sections {n t h : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n) {C : Finset (Cube h)}
    (c : ShortestOddCircuit C C) (span : Submodule.span F (C : Set (Cube h))=⊤)
    (A : Cube t → Finset (Cube h)) {S : ℕ}
    (range : ∀ y, ∀ i j : C, (representatives (A y) i.val).card≤(representatives (A y) j.val).card+S) :
    ∃ X : Finset (Cube n), X.card=∑ y,(A y).card ∧
      (∑ i : C,(representatives X (e (0,i.val))).card) = ∑ y,∑ i : C,(representatives (A y) i.val).card ∧
      ∀ i j : C,(representatives X (e (0,i.val))).card≤(representatives X (e (0,j.val))).card+S := by
  let a (y : Cube t) (i : C) := (representatives (A y) i.val).card
  obtain ⟨π,close⟩ := balanced_rows univ a (L:=S) (fun y _ => range y)
  choose B size law using fun y => permute c span (A y) (π y)
  refine ⟨assemble e B,by rw [assemble_volume];simp_rw [size],?_,?_⟩
  · simp_rw [assemble_direction,law]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    exact Equiv.sum_comp (π y) (fun i : C => (representatives (A y) i.val).card)
  · intro i j
    simpa only [assemble_direction,law,a] using close i j

theorem rounded_columns {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℕ) {S : ℕ}
    (close : ∀ i j, v i≤v j+S) (i : I) : Fintype.card I * v i ≤ (∑ j,v j)+(Fintype.card I-1)*S := by
  have step := sum_le_sum (s:=(univ : Finset I).erase i) (fun j _ => close i j)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,sum_add_distrib,
    sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul] at step
  have eq := sum_erase_add univ v (mem_univ i)
  have card : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have algebra : (Fintype.card I-1)*v i+v i=Fintype.card I*v i := by
    rw [←Nat.succ_mul,show (Fintype.card I-1).succ=Fintype.card I by omega]
  change (Fintype.card I-1)*v i ≤ (∑ j∈univ.erase i,v j)+(Fintype.card I-1)*S at step
  omega

end Green51FoldedBalance

#print axioms Green51FoldedBalance.balanced_sections
#print axioms Green51FoldedBalance.rounded_columns
