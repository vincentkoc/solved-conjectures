import Green51HammingLayerSums

/-! # Counting ordered representations of a cube vector by two fixed Hamming layers -/

open scoped Pointwise

namespace Green51PopularLayers

open Finset Green50Downsets Green50Sharp Green51SymmetricLayers
open scoped Classical Pointwise symmDiff

def representatives {n : ℕ} (A : Finset (Cube n)) (z : Cube n) : Finset (Cube n) :=
  A.filter fun x => z + x ∈ A

theorem split_support {n : ℕ} (z : Cube n) {A C : Finset (Fin n)}
    (within : A ⊆ supp z) (outside : C ⊆ (supp z)ᶜ) :
    supp (z + vectorOf (A ∪ C)) = (supp z \ A) ∪ C := by
  rw [support_sum,support_vector]
  ext j
  have h := fun (hj : j ∈ C) => mem_compl.mp (outside hj)
  have k := fun (hj : j ∈ A) => within hj
  simp only [mem_symmDiff,mem_union,mem_sdiff]
  tauto

theorem layer_count {n a b c : ℕ} {z : Cube n} (d : (supp z).card = a + b)
    {D : Finset (Cube n)} (left : ∀ x : Cube n, (supp x).card = a + c → x ∈ D)
    (right : ∀ x : Cube n, (supp x).card = b + c → x ∈ D) :
    (a + b).choose a * (n - (a + b)).choose c ≤ (representatives D z).card := by
  let T := supp z
  let P := T.powersetCard a ×ˢ Tᶜ.powersetCard c
  let f : Finset (Fin n) × Finset (Fin n) → Cube n := fun p => vectorOf (p.1 ∪ p.2)
  have recover {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ P) :
      (supp (f p) ∩ T, supp (f p) \ T) = p := by
    obtain ⟨A,C⟩ := p
    obtain ⟨hA,hC⟩ := mem_product.mp hp
    have atop := (mem_powersetCard.mp hA).1
    have cout := (mem_powersetCard.mp hC).1
    change (supp (vectorOf (A ∪ C)) ∩ T, supp (vectorOf (A ∪ C)) \ T) = (A,C)
    rw [support_vector]
    apply Prod.ext <;> dsimp <;> ext j <;> have X := fun (h : j ∈ A) => atop h <;>
      have Y := fun (h : j ∈ C) => mem_compl.mp (cout h) <;>
      simp only [mem_inter,mem_sdiff,mem_union] <;> tauto
  have h := card_le_card_of_injOn (s:=P) (t:=representatives D z) f (by
    rintro ⟨A,C⟩ h
    obtain ⟨hA,hC⟩ := mem_product.mp h
    obtain ⟨atop,ac⟩ := mem_powersetCard.mp hA
    obtain ⟨cout,cc⟩ := mem_powersetCard.mp hC
    change A.card = a at ac
    change C.card = c at cc
    have aC : Disjoint A C := disjoint_left.mpr fun _ ha hc => (mem_compl.mp (cout hc)) (atop ha)
    have bC : Disjoint (T \ A) C := disjoint_left.mpr fun _ hb hc => (mem_compl.mp (cout hc)) (mem_sdiff.mp hb).1
    have bc := card_sdiff_add_card_eq_card atop
    change (T \ A).card + A.card = (supp z).card at bc
    have sz : (T \ A).card = b := by omega
    change vectorOf (A ∪ C) ∈ D.filter _
    refine mem_filter.mpr ⟨left _ ?_, right _ ?_⟩
    · rw [support_vector,card_union_of_disjoint aC,ac,cc]
    · rw [split_support z atop cout,card_union_of_disjoint bC,sz,cc]) (by
      intro p hp q hq eq
      exact (recover hp).symm.trans ((congrArg (fun v => (supp v ∩ T,supp v \ T)) eq).trans (recover hq)))
  simpa only [P,card_product,card_powersetCard,card_compl,Fintype.card_fin,T,d] using h

end Green51PopularLayers

#print axioms Green51PopularLayers.representatives
#print axioms Green51PopularLayers.split_support
#print axioms Green51PopularLayers.layer_count
