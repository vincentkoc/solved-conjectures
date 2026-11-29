import Erdos722CyclicMatchingCounts

/-! Count the random labellings which send one prescribed free set to
another under a conjugate of a long-cycle permutation. -/
namespace Erdos722.CyclicPacking
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def translateMatch (A B : Finset X) (τ g : Perm X) : Prop :=
  (A.map g.toEmbedding).map τ.toEmbedding=B.map g.toEmbedding

def labelHits (A B : Finset X) (τ : Perm X) : Finset (Perm X) :=
  univ.filter fun g => translateMatch A B τ g

private def extend (A B : Finset X) (e : ↥A ≃ ↥B) (x : X) : X :=
  if hx : x∈A then e ⟨x,hx⟩ else x

omit [Fintype X] in
private theorem image_extend (A B : Finset X) (e : ↥A ≃ ↥B) : A.image (extend A B e)=B := by
  ext x
  constructor
  · rintro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa only [extend,dif_pos hy] using (e ⟨y,hy⟩).property
  · intro hx
    let y := e.symm ⟨x,hx⟩
    exact mem_image.mpr ⟨y,y.property,by simp [extend,y]⟩

omit [Fintype X] in
private theorem matched_equiv {A B : Finset X} {τ g : Perm X} (hit : translateMatch A B τ g) :
    ∃ e : ↥A ≃ ↥B,∀ x∈A,g (extend A B e x)=τ (g x) := by
  let ρ := (g.trans τ).trans g.symm
  have iff_mem (x : X) : x∈A ↔ ρ x∈B := by
    have a := congrArg (fun S : Finset X => τ (g x)∈S) hit
    simpa only [mem_map_equiv,symm_apply_apply,ρ,trans_apply] using Iff.of_eq a
  refine ⟨ρ.subtypeEquiv iff_mem,?_⟩
  intro x hx
  simp [extend,hx,ρ]

theorem translate_match_bound (A B : Finset X) (τ : Perm X) (long : LongCycles τ (A∩B).card)
    (size : A.card=B.card) :
    (labelHits A B τ).card≤A.card.factorial*(Fintype.card X)^(A\B).card*
      (Fintype.card X-(A∪B).card).factorial := by
  classical
  let V (e : ↥A ≃ ↥B) := (univ : Finset (Perm X)).filter
    fun g => ∀ x∈A,g (extend A B e x)=τ (g x)
  have cover : labelHits A B τ⊆univ.biUnion V := by
    intro g hg
    obtain ⟨e,matchg⟩ := matched_equiv (mem_filter.mp hg).2
    exact mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨mem_univ _,matchg⟩⟩
  have bound (e : ↥A ≃ ↥B) := fixed_matching_bound A B (extend A B e) (image_extend A B e)
    τ long (V e) (fun _ hg => (mem_filter.mp hg).2)
  have eqv : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using size)
  exact ((card_le_card cover).trans card_biUnion_le).trans
    ((sum_le_sum (fun e _ => bound e)).trans_eq (by simp [Fintype.card_equiv eqv,Nat.mul_assoc]))

#print axioms translate_match_bound
end
end Erdos722.CyclicPacking
