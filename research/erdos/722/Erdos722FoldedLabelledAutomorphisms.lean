import Erdos722FoldedSmallOrderSymmetry
import Erdos722FoldedPowerOfTwoCovers

/-! The exact unlabelled automorphism order with the host's point and block types. -/

namespace Erdos722.FoldedSystems
open OnePoint Finset
open scoped Classical

/-- On the one common set of $2^d$ labelled points, the full point group has
order $2^d(2^d-1)d$, except that order eight has 1344 automorphisms. -/
theorem labelled_folded_symmetry (d : ℕ) (hd : 0<d) :
    ∃ D : OnePoint (Fin (2^d)) → Finset (Finset (Fin (2^d))),
      (∀ t,(D t).IsBlockDesign 3 4) ∧
      (∀ B : Finset (Fin (2^d)),B.card=4 → ∃ t,B∈D t) ∧ (3≤d → Function.Injective D) ∧
      (4≤d → ∀ (t : OnePoint (Fin (2^d))) (x : Fin (2^d)),
        (∃ B, (B∈D t ∧ ∀ s,B∈D s → s=t) ∧ x∈B) ↔ (↑x : OnePoint (Fin (2^d)))≠t) ∧
      Nat.card {e : Equiv.Perm (Fin (2^d)) // ∀ t,∃ s,∀ B : Finset (Fin (2^d)),
        B.map e.toEmbedding∈D s ↔ B∈D t} = if d=3 then 1344 else 2^d*(2^d-1)*d := by
  classical
  let F := GaloisField 2 d
  let : Fintype F := Fintype.ofFinite F
  have size : Fintype.card F=2^d := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 d hd.ne')
  let e : Fin (2^d) ≃ F := Fintype.equivOfCardEq ((Fintype.card_fin _).trans size.symm)
  let : Field (Fin (2^d)) := e.field
  let : CharP (Fin (2^d)) 2 := (e.ringEquiv.toRingHom.charP_iff e.injective 2).mpr inferInstance
  have q := Fintype.card_fin (2^d)
  refine ⟨row,common_cover.1,common_cover.2,?_,?_,cover_group_order hd q⟩
  · intro h
    exact rows_injective (q.symm ▸ (Nat.pow_le_pow_right (by decide : 0<2) h))
  · intro h
    exact exclusive_support ((by decide : 11≤2^4).trans ((Nat.pow_le_pow_right (by decide) h).trans_eq q.symm))

#print axioms labelled_folded_symmetry
end Erdos722.FoldedSystems
