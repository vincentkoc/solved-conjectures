import Erdos722ReflectedSublineBlocks

/-! A single preserved full pencil forces equality of the two scalar
field orders. Finite-field uniqueness then needs no prescribed identification. -/
namespace Erdos722.SublineEmbeddings
open OnePoint Finset SublinePencils TwoPunctures
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

theorem pencil_nonempty (E : Subfield K) [Fintype E] (t : OnePoint K) :
    ∃ B∈design E,t∈B := by
  cases t with
  | infty =>
    obtain ⟨B,hB,hi,_⟩ := affine_block E (zero_ne_one : (0:K)≠1)
    exact ⟨B,hB,hi⟩
  | coe x =>
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨B,hB,_,mem⟩ := affine_block E hy.symm
    exact ⟨B,hB,(mem x).mpr ⟨0,by simp⟩⟩

theorem pencil_orders (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    {u : OnePoint K ↪ OnePoint L} {t : OnePoint K} (hu : mapsPencil E F u t) :
    Nat.card E=Nat.card F := by
  obtain ⟨B,hB,ht⟩ := pencil_nonempty E t
  have h := ((supports_of_order F.subtype _).mp (hu B hB ht)).2
  rw [card_map,((supports_of_order E.subtype B).mp hB).2] at h
  omega

#print axioms pencil_nonempty
#print axioms pencil_orders
end Erdos722.SublineEmbeddings
